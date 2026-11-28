//! Differential fuzzer comparing pure-Rust `craft-authz` against the compiled Lean 4
//! reference evaluator (`dads-access-oracle` from `dads-framework/formal/access-proofs`).
//!
//! Zero external crate dependencies: serializes oracle requests and parses boolean/string-array
//! responses using pure `std`.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::too_many_lines
)]

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use craft_authz::{
    AccessModel, Actor, ArrowTarget, Authorizer, Expr, InMemoryStore, PermissionDef, RelTarget,
    RelationDef, Subject, Tuple,
};

/// Deterministic xorshift64 PRNG so every fuzz campaign is 100% reproducible.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn usize(&mut self, bound: usize) -> usize {
        (self.next() as usize) % bound
    }

    fn bool(&mut self, num: usize, den: usize) -> bool {
        self.usize(den) < num
    }
}

fn oracle_path() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("DADS_ACCESS_ORACLE") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    let default = PathBuf::from(
        "/Users/brytoncooper/Documents/CooperTechnology/dads-framework/formal/access-proofs/.lake/build/bin/dads-access-oracle",
    );
    if default.is_file() {
        Some(default)
    } else {
        None
    }
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn serialize_rel_target(t: &RelTarget) -> String {
    match t {
        RelTarget::Entity(e) => format!(r#"{{"kind":"entity","entity":{}}}"#, json_str(e)),
        RelTarget::Wildcard(e) => format!(r#"{{"kind":"wildcard","entity":{}}}"#, json_str(e)),
        RelTarget::SubjectSet { entity, relation } => {
            format!(
                r#"{{"kind":"subject-set","entity":{},"relation":{}}}"#,
                json_str(entity),
                json_str(relation)
            )
        }
    }
}

fn serialize_expr(e: &Expr) -> String {
    match e {
        Expr::Rel(r) => format!(r#"{{"kind":"relation","relation":{}}}"#, json_str(r)),
        Expr::AnyOf(cs) => {
            let items: Vec<String> = cs.iter().map(serialize_expr).collect();
            format!(r#"{{"kind":"any-of","expressions":[{}]}}"#, items.join(","))
        }
        Expr::AllOf(cs) => {
            let items: Vec<String> = cs.iter().map(serialize_expr).collect();
            format!(r#"{{"kind":"all-of","expressions":[{}]}}"#, items.join(","))
        }
        Expr::Exclude { include, exclude } => {
            format!(
                r#"{{"kind":"exclude","include":{},"exclude":{}}}"#,
                serialize_expr(include),
                serialize_expr(exclude)
            )
        }
        Expr::Through { relation, targets } => {
            let ts: Vec<String> = targets
                .iter()
                .map(|t| {
                    format!(
                        r#"{{"entity":{},"permission":{}}}"#,
                        json_str(&t.entity),
                        json_str(&t.permission)
                    )
                })
                .collect();
            format!(
                r#"{{"kind":"through","relation":{},"targets":[{}]}}"#,
                json_str(relation),
                ts.join(",")
            )
        }
        Expr::ThroughAll { relation, targets } => {
            let ts: Vec<String> = targets
                .iter()
                .map(|t| {
                    format!(
                        r#"{{"entity":{},"permission":{}}}"#,
                        json_str(&t.entity),
                        json_str(&t.permission)
                    )
                })
                .collect();
            format!(
                r#"{{"kind":"through-all","relation":{},"targets":[{}]}}"#,
                json_str(relation),
                ts.join(",")
            )
        }
    }
}

fn serialize_tuple(t: &Tuple) -> String {
    let (sk, sid, srel, wild) = match &t.subject {
        Subject::Direct { kind, id } => (kind.as_str(), id.as_str(), "", false),
        Subject::Wildcard { kind } => (kind.as_str(), "*", "", true),
        Subject::SubjectSet { kind, id, relation } => {
            (kind.as_str(), id.as_str(), relation.as_str(), false)
        }
    };
    let exp = match t.expires_at {
        None => "null".to_string(),
        Some(ts) => ts.to_string(),
    };
    format!(
        r#"{{"resourceKind":{},"resourceId":{},"relation":{},"subjectKind":{},"subjectId":{},"subjectRelation":{},"subjectIsWildcard":{},"expiresAt":{}}}"#,
        json_str(&t.resource_kind),
        json_str(&t.resource_id),
        json_str(&t.relation),
        json_str(sk),
        json_str(sid),
        json_str(srel),
        wild,
        exp,
    )
}

fn serialize_oracle_input(
    model: &AccessModel,
    tuples: &[Tuple],
    now: u64,
    checks: &[(Actor, String, String, String)],
    lookups: &[(Actor, String, String, Vec<String>)],
) -> String {
    let rels: Vec<String> = model
        .relations
        .iter()
        .map(|r| {
            let ts: Vec<String> = r.targets.iter().map(serialize_rel_target).collect();
            format!(
                r#"{{"entity":{},"wireName":{},"targets":[{}]}}"#,
                json_str(&r.entity),
                json_str(&r.name),
                ts.join(",")
            )
        })
        .collect();
    let perms: Vec<String> = model
        .permissions
        .iter()
        .map(|p| {
            format!(
                r#"{{"entity":{},"wireName":{},"expression":{}}}"#,
                json_str(&p.entity),
                json_str(&p.name),
                serialize_expr(&p.expr)
            )
        })
        .collect();
    let tups: Vec<String> = tuples.iter().map(serialize_tuple).collect();
    let chks: Vec<String> = checks
        .iter()
        .map(|(a, rk, rid, perm)| {
            format!(
                r#"{{"subjectKind":{},"subjectId":{},"resourceKind":{},"resourceId":{},"permission":{}}}"#,
                json_str(&a.kind),
                json_str(&a.id),
                json_str(rk),
                json_str(rid),
                json_str(perm),
            )
        })
        .collect();
    let lkps: Vec<String> = lookups
        .iter()
        .map(|(a, rk, perm, univ)| {
            let us: Vec<String> = univ.iter().map(|u| json_str(u)).collect();
            format!(
                r#"{{"subjectKind":{},"subjectId":{},"resourceKind":{},"permission":{},"universe":[{}]}}"#,
                json_str(&a.kind),
                json_str(&a.id),
                json_str(rk),
                json_str(perm),
                us.join(","),
            )
        })
        .collect();
    format!(
        r#"{{"model":{{"relations":[{}],"permissions":[{}]}},"tuples":[{}],"now":{},"checks":[{}],"lookups":[{}]}}"#,
        rels.join(","),
        perms.join(","),
        tups.join(","),
        now,
        chks.join(","),
        lkps.join(","),
    )
}

/// Minimal parser for `{"checks":[true,false,...],"lookups":[["a","b"],...]}` emitted by Lean 4 oracle.
fn parse_oracle_output(s: &str) -> (Vec<bool>, Vec<Vec<String>>) {
    let c_idx = s.find(r#""checks":["#).expect("checks key") + r#""checks":["#.len();
    let c_end = c_idx + s[c_idx..].find(']').expect("checks end");
    let checks: Vec<bool> = s[c_idx..c_end]
        .split(',')
        .filter(|tok| !tok.is_empty())
        .map(|tok| match tok.trim() {
            "true" => true,
            "false" => false,
            other => panic!("unexpected bool token: {other}"),
        })
        .collect();

    let l_idx = s.find(r#""lookups":["#).expect("lookups key") + r#""lookups":["#.len();
    let rest = &s[l_idx..];
    let mut lookups = Vec::new();
    let mut chars = rest.chars().peekable();
    loop {
        while matches!(chars.peek(), Some(' ' | ',' | '\n' | '\r')) {
            chars.next();
        }
        match chars.peek() {
            Some(']') | None => break,
            Some('[') => {
                chars.next();
                let mut inner = Vec::new();
                loop {
                    while matches!(chars.peek(), Some(' ' | ',')) {
                        chars.next();
                    }
                    match chars.peek() {
                        Some(']') => {
                            chars.next();
                            break;
                        }
                        Some('"') => {
                            chars.next();
                            let mut val = String::new();
                            for c in chars.by_ref() {
                                if c == '"' {
                                    break;
                                }
                                val.push(c);
                            }
                            inner.push(val);
                        }
                        other => panic!("unexpected char inside lookup list: {other:?}"),
                    }
                }
                lookups.push(inner);
            }
            other => panic!("unexpected char in lookups: {other:?}"),
        }
    }
    (checks, lookups)
}

fn run_lean_oracle(bin: &PathBuf, payload: &str) -> (Vec<bool>, Vec<Vec<String>>) {
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn dads-access-oracle");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(payload.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "oracle failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    parse_oracle_output(&String::from_utf8_lossy(&out.stdout))
}

/// Generate a rich randomized schema exercising:
/// - recursive folders (with potential cycles!)
/// - mutually nested groups (`group#member -> group#member`)
/// - wildcards (`user:*`)
/// - `.unless(banned)` exclusions
/// - `through` and `throughAll` (including 0-parent fail-closed cases)
/// - exact expiration cutoffs (`expiresAt = now - 1, now, now + 1`)
fn random_case(rng: &mut Rng) -> (AccessModel, Vec<Tuple>, u64) {
    let use_all = rng.bool(1, 2);
    let use_cycle = rng.bool(2, 3);
    let relations = vec![
        RelationDef::new(
            "group",
            "member",
            vec![
                RelTarget::entity("user"),
                RelTarget::subject_set("group", "member"),
            ],
        ),
        RelationDef::new("folder", "parent", vec![RelTarget::entity("folder")]),
        RelationDef::new(
            "folder",
            "viewer",
            vec![
                RelTarget::entity("user"),
                RelTarget::wildcard("user"),
                RelTarget::subject_set("group", "member"),
            ],
        ),
        RelationDef::new("folder", "banned", vec![RelTarget::entity("user")]),
        RelationDef::new("doc", "parent", vec![RelTarget::entity("folder")]),
        RelationDef::new(
            "doc",
            "viewer",
            vec![
                RelTarget::entity("user"),
                RelTarget::wildcard("user"),
                RelTarget::subject_set("group", "member"),
            ],
        ),
        RelationDef::new("doc", "banned", vec![RelTarget::entity("user")]),
    ];

    let folder_view_core = if use_cycle {
        Expr::any_of(vec![
            Expr::rel("viewer"),
            Expr::through("parent", vec![ArrowTarget::new("folder", "view")]),
        ])
    } else {
        Expr::rel("viewer")
    };
    let folder_view = if rng.bool(1, 2) {
        folder_view_core.unless(Expr::rel("banned"))
    } else {
        folder_view_core
    };

    let doc_parent_expr = if use_all {
        Expr::through_all("parent", vec![ArrowTarget::new("folder", "view")])
    } else {
        Expr::through("parent", vec![ArrowTarget::new("folder", "view")])
    };
    let doc_view =
        Expr::any_of(vec![Expr::rel("viewer"), doc_parent_expr]).unless(Expr::rel("banned"));

    let permissions = vec![
        PermissionDef::new("folder", "view", folder_view),
        PermissionDef::new("doc", "view", doc_view),
    ];

    let model = AccessModel::compile(relations, permissions);
    let now = 100u64;
    let users = ["u0", "u1", "u2", "u3"];
    let groups = ["g0", "g1", "g2"];
    let folders = ["f0", "f1", "f2", "f3"];
    let docs = ["d0", "d1", "d2", "d3"];

    let mut tuples = Vec::new();
    let rand_exp = |rng: &mut Rng| -> Option<u64> {
        match rng.usize(5) {
            0 => Some(99),  // expired
            1 => Some(100), // exact cutoff (expired!)
            2 => Some(101), // active
            _ => None,
        }
    };

    let n_tuples = 8 + rng.usize(16);
    for _ in 0..n_tuples {
        let mut t = match rng.usize(7) {
            0 => Tuple::new(
                "ns",
                "group",
                groups[rng.usize(groups.len())],
                "member",
                Subject::direct("user", users[rng.usize(users.len())]),
            ),
            1 => Tuple::new(
                "ns",
                "group",
                groups[rng.usize(groups.len())],
                "member",
                Subject::subject_set("group", groups[rng.usize(groups.len())], "member"),
            ),
            2 => Tuple::new(
                "ns",
                "folder",
                folders[rng.usize(folders.len())],
                "parent",
                Subject::direct("folder", folders[rng.usize(folders.len())]),
            ),
            3 => {
                let subj = match rng.usize(3) {
                    0 => Subject::direct("user", users[rng.usize(users.len())]),
                    1 => Subject::wildcard("user"),
                    _ => Subject::subject_set("group", groups[rng.usize(groups.len())], "member"),
                };
                Tuple::new(
                    "ns",
                    "folder",
                    folders[rng.usize(folders.len())],
                    "viewer",
                    subj,
                )
            }
            4 => Tuple::new(
                "ns",
                "folder",
                folders[rng.usize(folders.len())],
                "banned",
                Subject::direct("user", users[rng.usize(users.len())]),
            ),
            5 => Tuple::new(
                "ns",
                "doc",
                docs[rng.usize(docs.len())],
                "parent",
                Subject::direct("folder", folders[rng.usize(folders.len())]),
            ),
            _ => {
                let (rel, subj) = if rng.bool(1, 3) {
                    (
                        "banned",
                        Subject::direct("user", users[rng.usize(users.len())]),
                    )
                } else {
                    let s = match rng.usize(3) {
                        0 => Subject::direct("user", users[rng.usize(users.len())]),
                        1 => Subject::wildcard("user"),
                        _ => {
                            Subject::subject_set("group", groups[rng.usize(groups.len())], "member")
                        }
                    };
                    ("viewer", s)
                };
                Tuple::new("ns", "doc", docs[rng.usize(docs.len())], rel, subj)
            }
        };
        t.expires_at = rand_exp(rng);
        tuples.push(t);
    }
    (model, tuples, now)
}

#[test]
fn differential_fuzz_against_lean4_oracle_zero_mismatches() {
    let Some(bin) = oracle_path() else {
        eprintln!(
            "skipping Lean 4 differential oracle test: dads-access-oracle binary not found (set DADS_ACCESS_ORACLE)"
        );
        return;
    };

    let cases: usize = std::env::var("CRAFT_AUTHZ_FUZZ_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(200);
    let mut rng = Rng(0x00C0_FFEE_CAFE_2026);
    let mut total_checks = 0usize;
    let mut total_lookups = 0usize;

    let users = ["u0", "u1", "u2", "u3", "u_outsider"];
    let folders: Vec<String> = ["f0", "f1", "f2", "f3", "f_missing"]
        .iter()
        .map(|s| (*s).into())
        .collect();
    let docs: Vec<String> = ["d0", "d1", "d2", "d3", "d_orphan"]
        .iter()
        .map(|s| (*s).into())
        .collect();

    for case_idx in 0..cases {
        let (model, tuples, now) = random_case(&mut rng);
        let mut store = InMemoryStore::new();
        for t in &tuples {
            store.insert_unchecked(t.clone());
        }
        let auth = Authorizer::new(&model, &store);

        let mut checks = Vec::new();
        for u in users {
            let actor = Actor::new("user", u);
            for f in &folders {
                checks.push((
                    actor.clone(),
                    "folder".to_string(),
                    f.clone(),
                    "view".to_string(),
                ));
            }
            for d in &docs {
                checks.push((
                    actor.clone(),
                    "doc".to_string(),
                    d.clone(),
                    "view".to_string(),
                ));
                checks.push((
                    actor.clone(),
                    "doc".to_string(),
                    d.clone(),
                    "unknown_perm".to_string(),
                ));
            }
        }
        let mut lookups = Vec::new();
        for u in users {
            let actor = Actor::new("user", u);
            lookups.push((
                actor.clone(),
                "folder".to_string(),
                "view".to_string(),
                folders.clone(),
            ));
            lookups.push((actor, "doc".to_string(), "view".to_string(), docs.clone()));
        }

        let payload = serialize_oracle_input(&model, &tuples, now, &checks, &lookups);
        let (oracle_checks, oracle_lookups) = run_lean_oracle(&bin, &payload);

        assert_eq!(oracle_checks.len(), checks.len());
        for (i, ((actor, rk, rid, perm), &expected)) in
            checks.iter().zip(&oracle_checks).enumerate()
        {
            let got = auth.check("ns", actor, rk, rid, perm, now);
            assert_eq!(
                got, expected,
                "case {case_idx} check #{i} mismatch for {actor:?} {rk}:{rid}#{perm} (got={got}, lean4={expected})"
            );
            total_checks += 1;
        }

        assert_eq!(oracle_lookups.len(), lookups.len());
        for (i, ((actor, rk, perm, univ), expected)) in
            lookups.iter().zip(&oracle_lookups).enumerate()
        {
            let got = auth.lookup_resources("ns", actor, rk, perm, univ, now);
            assert_eq!(
                &got, expected,
                "case {case_idx} lookup #{i} mismatch for {actor:?} {rk}#{perm} (got={got:?}, lean4={expected:?})"
            );
            total_lookups += 1;
        }
    }

    println!(
        "Lean 4 differential oracle verified {cases} randomized graphs: {total_checks} point checks + {total_lookups} lookups, 0 mismatches."
    );
}
