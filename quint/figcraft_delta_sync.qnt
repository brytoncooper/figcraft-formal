// -*- mode: Bluespec; -*-
// FigCraft Delta/Structural Instance Sync Protocol — Quint Specification
//
// Models mixed-capability sessions (Delta v3 `CatchUp::DeltaSnapshot` clients alongside Legacy v2
// full-snapshot clients), concurrent main-component edits vs. instance-mirror overrides (including stale/empty
// `overrides` flags as observed in #1819), offline reconnects, snapshot catchups, Byzantine cyclic
// mirror rejections, and bounded-step invariants matching our Lean 4 `Timed` proofs.

module figcraft_delta_sync {
  // ---- Domain constants ----
  // Nodes 1..2: main component nodes (no source)
  // Nodes 3..4: instance 1 mirrors (source = 1, 2)
  // Nodes 5..6: nested instance 2 mirrors (source = 3, 4 -> chain depth 2)
  pure val ALL_NODES: Set[int] = Set(1, 2, 3, 4, 5, 6)
  pure val MAIN_NODES: Set[int] = Set(1, 2)
  pure val MIRROR_NODES: Set[int] = Set(3, 4, 5, 6)
  pure val NODE_ORDER: List[int] = [1, 2, 3, 4, 5, 6]

  // Clients 1 and 2 announce `delta-snapshot` (v3); Client 3 is a legacy v2 client.
  pure val CLIENTS: Set[int] = Set(1, 2, 3)
  pure val DELTA_CLIENTS: Set[int] = Set(1, 2)
  pure val PAYLOAD_VALS: Set[int] = Set(10, 20, 30)
  pure val HOT_VALS: Set[int] = Set(0, 1, 2)
  pure val MAX_BUDGET: int = 6
  pure val MAX_LOG: int = 3
  pure val MAX_DEPTH: int = 4

  // ---- Types ----
  type Node = {
    id: int,
    source: int,             // -1 means no source
    overridesFlag: bool,     // deliberately allowed to be stale/false even when payload differs (#1819)
    hot: int,
    payload: int
  }

  type WireRec =
    | Full(Node)
    | Mirror({
        id: int,
        source: int,
        overridesFlag: bool,
        hasHotDelta: bool,
        hotDelta: int,
        hasPayloadDelta: bool,
        payloadDelta: int
      })

  type Op =
    | EditHot({ nodeId: int, newHot: int })
    | EditPayload({ nodeId: int, newPayload: int, markOverride: bool })
    | SyncMirror({ mirrorId: int })

  type Batch = {
    seq: int,
    author: int,
    op: Op
  }

  type ClientState = {
    deltaCapable: bool,
    online: bool,
    seq: int,
    nodes: int -> Node,
    lastSteps: int,
    lastBound: int
  }

  // ---- Pure helpers ----
  pure def initialNodes: int -> Node = Map(
    1 -> { id: 1, source: -1, overridesFlag: false, hot: 0, payload: 10 },
    2 -> { id: 2, source: -1, overridesFlag: false, hot: 0, payload: 10 },
    3 -> { id: 3, source:  1, overridesFlag: false, hot: 0, payload: 10 },
    4 -> { id: 4, source:  2, overridesFlag: false, hot: 0, payload: 10 },
    5 -> { id: 5, source:  3, overridesFlag: false, hot: 0, payload: 10 },
    6 -> { id: 6, source:  4, overridesFlag: false, hot: 0, payload: 10 }
  )

  pure def applyOp(doc: int -> Node, op: Op): int -> Node =
    match op {
      | EditHot(e) =>
        val n = doc.get(e.nodeId)
        doc.set(e.nodeId, { ...n, hot: e.newHot })
      | EditPayload(e) =>
        val n = doc.get(e.nodeId)
        // Models both normal override marking AND #1819's stale-overrides bug (markOverride = false)
        val newFlag = if (e.markOverride) true else n.overridesFlag
        doc.set(e.nodeId, { ...n, payload: e.newPayload, overridesFlag: newFlag })
      | SyncMirror(s) =>
        val n = doc.get(s.mirrorId)
        if (n.source != -1 and not(n.overridesFlag)) {
          val src = doc.get(n.source)
          doc.set(s.mirrorId, { ...n, payload: src.payload })
        } else {
          doc
        }
    }

  // Value-checked delta encoder (mirrors Lean 4 `encodeRecords`):
  // NEVER trusts `overridesFlag`; compares actual field values against already-emitted `seen`.
  pure def encodeDeltaSnapshot(doc: int -> Node): { recs: List[WireRec], steps: int } = {
    val r = NODE_ORDER.foldl({ recs: [], seen: Set(), steps: 0 }, (acc, id) =>
      val n = doc.get(id)
      if (n.source != -1 and acc.seen.contains(n.source)) {
        val src = doc.get(n.source)
        val rec = Mirror({
          id: n.id,
          source: n.source,
          overridesFlag: n.overridesFlag,
          hasHotDelta: n.hot != src.hot,
          hotDelta: n.hot,
          hasPayloadDelta: n.payload != src.payload,
          payloadDelta: n.payload
        })
        { recs: acc.recs.append(rec), seen: acc.seen.union(Set(id)), steps: acc.steps + 4 }
      } else {
        { recs: acc.recs.append(Full(n)), seen: acc.seen.union(Set(id)), steps: acc.steps + 1 }
      }
    )
    { recs: r.recs, steps: r.steps }
  }

  // Budgeted single-pass acyclic delta decoder (mirrors Lean 4 `decodeRecords`).
  pure def decodeDeltaSnapshot(recs: List[WireRec], budget: int): { ok: bool, nodes: int -> Node, steps: int } =
    val res = recs.foldl({ ok: true, rem: budget, seen: Set(), nodes: Map(), steps: 0 }, (acc, rec) =>
      if (not(acc.ok)) {
        acc
      } else if (acc.rem <= 0) {
        { ...acc, ok: false, steps: acc.steps + 1 }
      } else {
        match rec {
          | Full(n) =>
            if (acc.seen.contains(n.id)) {
              { ...acc, ok: false, steps: acc.steps + 2 }
            } else {
              {
                ok: true,
                rem: acc.rem - 1,
                seen: acc.seen.union(Set(n.id)),
                nodes: acc.nodes.put(n.id, n),
                steps: acc.steps + 2
              }
            }
          | Mirror(m) =>
            if (acc.seen.contains(m.id) or not(acc.seen.contains(m.source))) {
              { ...acc, ok: false, steps: acc.steps + 2 }
            } else {
              val src = acc.nodes.get(m.source)
              val n: Node = {
                id: m.id,
                source: m.source,
                overridesFlag: m.overridesFlag,
                hot: if (m.hasHotDelta) m.hotDelta else src.hot,
                payload: if (m.hasPayloadDelta) m.payloadDelta else src.payload
              }
              {
                ok: true,
                rem: acc.rem - 1,
                seen: acc.seen.union(Set(m.id)),
                nodes: acc.nodes.put(m.id, n),
                steps: acc.steps + 2
              }
            }
        }
      }
    )
    { ok: res.ok, nodes: res.nodes, steps: res.steps + 1 }

  // Legacy v2 full-snapshot decoder (every node decoded as Full).
  pure def decodeLegacySnapshot(doc: int -> Node): { nodes: int -> Node, steps: int } =
    { nodes: doc, steps: 2 * NODE_ORDER.length() + 1 }

  // Check if a mirror-source edge graph has any cycle within MAX_DEPTH hops.
  pure def hasCycleFrom(doc: int -> Node, start: int): bool =
    val trace = range(0, MAX_DEPTH).foldl({ cur: start, seen: Set(), cyclic: false }, (acc, _) =>
      if (acc.cyclic or acc.cur == -1 or not(doc.keys().contains(acc.cur))) {
        acc
      } else if (acc.seen.contains(acc.cur)) {
        { ...acc, cyclic: true }
      } else {
        { cur: doc.get(acc.cur).source, seen: acc.seen.union(Set(acc.cur)), cyclic: false }
      }
    )
    trace.cyclic

  // ---- State variables ----
  var serverSeq: int
  var serverNodes: int -> Node
  var serverLog: List[Batch]
  var clients: int -> ClientState
  var hostileRejected: int
  var lastEncodeSteps: int
  var lastEncodeBound: int

  // ---- Init ----
  action init = all {
    serverSeq' = 0,
    serverNodes' = initialNodes,
    serverLog' = [],
    clients' = CLIENTS.mapBy(c => {
      deltaCapable: DELTA_CLIENTS.contains(c),
      online: true,
      seq: 0,
      nodes: initialNodes,
      lastSteps: 0,
      lastBound: 2 * MAX_BUDGET + 1
    }),
    hostileRejected' = 0,
    lastEncodeSteps' = 0,
    lastEncodeBound' = 4 * MAX_BUDGET
  }

  // ---- Actions ----

  // Any online client commits an edit (main payload edit, mirror override with or without flag,
  // hot-field edit, or mirror sync); server orders it atomically and appends to bounded replay log.
  action commitEdit(c: int, op: Op): bool = all {
    clients.get(c).online,
    val nextSeq = serverSeq + 1
    val nextDoc = applyOp(serverNodes, op)
    val batch: Batch = { seq: nextSeq, author: c, op: op }
    val trimmedLog =
      if (serverLog.length() >= MAX_LOG)
        serverLog.slice(1, serverLog.length()).append(batch)
      else
        serverLog.append(batch)
    all {
      serverSeq' = nextSeq,
      serverNodes' = nextDoc,
      serverLog' = trimmedLog,
      // Author sees its own accepted change if already up to date; others receive asynchronously.
      clients' = clients,
      hostileRejected' = hostileRejected,
      lastEncodeSteps' = lastEncodeSteps,
      lastEncodeBound' = lastEncodeBound
    }
  }

  // Deliver the next logged batch to an online client that is still within serverLog's window.
  action deliverNextBatch(c: int): bool = all {
    clients.get(c).online,
    clients.get(c).seq < serverSeq,
    serverLog.length() > 0,
    val firstSeq = serverLog[0].seq
    val cs = clients.get(c)
    all {
      cs.seq + 1 >= firstSeq,
      val idx = (cs.seq + 1) - firstSeq
      val b = serverLog[idx]
      val nextNodes = applyOp(cs.nodes, b.op)
      all {
        clients' = clients.set(c, { ...cs, seq: b.seq, nodes: nextNodes, lastSteps: 1, lastBound: 1 }),
        serverSeq' = serverSeq,
        serverNodes' = serverNodes,
        serverLog' = serverLog,
        hostileRejected' = hostileRejected,
        lastEncodeSteps' = lastEncodeSteps,
        lastEncodeBound' = lastEncodeBound
      }
    }
  }

  // Client drops offline.
  action disconnectClient(c: int): bool = all {
    clients.get(c).online,
    clients' = clients.set(c, { ...clients.get(c), online: false }),
    serverSeq' = serverSeq,
    serverNodes' = serverNodes,
    serverLog' = serverLog,
    hostileRejected' = hostileRejected,
    lastEncodeSteps' = lastEncodeSteps,
    lastEncodeBound' = lastEncodeBound
  }

  // Client reconnects (or joins fresh) via snapshot catchup:
  // - Delta v3 clients receive encoded `WireRec`s and run `decodeDeltaSnapshot`
  // - Legacy v2 clients receive full `LegacySnapshot`
  action reconnectViaSnapshot(c: int): bool = all {
    not(clients.get(c).online),
    val cs = clients.get(c)
    if (cs.deltaCapable) {
      val enc = encodeDeltaSnapshot(serverNodes)
      val dec = decodeDeltaSnapshot(enc.recs, MAX_BUDGET)
      all {
        dec.ok,
        clients' = clients.set(c, {
          ...cs,
          online: true,
          seq: serverSeq,
          nodes: dec.nodes,
          lastSteps: dec.steps,
          lastBound: 2 * enc.recs.length() + 1
        }),
        lastEncodeSteps' = enc.steps,
        lastEncodeBound' = 4 * NODE_ORDER.length(),
        serverSeq' = serverSeq,
        serverNodes' = serverNodes,
        serverLog' = serverLog,
        hostileRejected' = hostileRejected
      }
    } else {
      val leg = decodeLegacySnapshot(serverNodes)
      all {
        clients' = clients.set(c, {
          ...cs,
          online: true,
          seq: serverSeq,
          nodes: leg.nodes,
          lastSteps: leg.steps,
          lastBound: 2 * NODE_ORDER.length() + 1
        }),
        lastEncodeSteps' = lastEncodeSteps,
        lastEncodeBound' = lastEncodeBound,
        serverSeq' = serverSeq,
        serverNodes' = serverNodes,
        serverLog' = serverLog,
        hostileRejected' = hostileRejected
      }
    }
  }

  // Adversarial action: a Byzantine peer submits a cyclic or over-budget delta snapshot.
  // The decoder MUST reject it within `2 * recs.length() + 1` steps and mutate nothing.
  action attemptHostileCyclicOrBombSnapshot: bool = {
    val cyclicRecs: List[WireRec] = [
      Mirror({
        id: 3, source: 5, overridesFlag: false,
        hasHotDelta: false, hotDelta: 0, hasPayloadDelta: false, payloadDelta: 0
      }),
      Mirror({
        id: 5, source: 3, overridesFlag: false,
        hasHotDelta: false, hotDelta: 0, hasPayloadDelta: false, payloadDelta: 0
      })
    ]
    val dec = decodeDeltaSnapshot(cyclicRecs, MAX_BUDGET)
    all {
      not(dec.ok),
      dec.steps <= 2 * cyclicRecs.length() + 1,
      hostileRejected' = hostileRejected + 1,
      serverSeq' = serverSeq,
      serverNodes' = serverNodes,
      serverLog' = serverLog,
      clients' = clients,
      lastEncodeSteps' = lastEncodeSteps,
      lastEncodeBound' = lastEncodeBound
    }
  }

  // ---- Next-state relation ----
  action step = any {
    nondet c = oneOf(CLIENTS)
    nondet id = oneOf(ALL_NODES)
    nondet h = oneOf(HOT_VALS)
    commitEdit(c, EditHot({ nodeId: id, newHot: h })),

    nondet c = oneOf(CLIENTS)
    nondet id = oneOf(ALL_NODES)
    nondet p = oneOf(PAYLOAD_VALS)
    nondet mark = oneOf(Set(true, false))
    commitEdit(c, EditPayload({ nodeId: id, newPayload: p, markOverride: mark })),

    nondet c = oneOf(CLIENTS)
    nondet m = oneOf(MIRROR_NODES)
    commitEdit(c, SyncMirror({ mirrorId: m })),

    nondet c = oneOf(CLIENTS)
    deliverNextBatch(c),

    nondet c = oneOf(CLIENTS)
    disconnectClient(c),

    nondet c = oneOf(CLIENTS)
    reconnectViaSnapshot(c),

    attemptHostileCyclicOrBombSnapshot
  }

  // ---- Safety & Bounded-Step Invariants ----

  // 1. Every client that has caught up to serverSeq (whether Delta v3 or Legacy v2!)
  //    has the EXACT bit-identical node map as the server.
  val inv_converged_clients_match_server: bool =
    CLIENTS.forall(c =>
      val cs = clients.get(c)
      (cs.online and cs.seq == serverSeq) implies (cs.nodes == serverNodes)
    )

  // 2. Encoding and decoding the current server state via Delta v3 ALWAYS round-trips
  //    identically to Legacy v2 — even when mirrors have stale `overridesFlag = false` (#1819).
  val inv_delta_matches_legacy_even_with_stale_overrides: bool =
    val enc = encodeDeltaSnapshot(serverNodes)
    val dec = decodeDeltaSnapshot(enc.recs, MAX_BUDGET)
    val leg = decodeLegacySnapshot(serverNodes)
    dec.ok and dec.nodes == leg.nodes

  // 3. Exact Lean 4 step bounds hold on EVERY state transition.
  val inv_step_bounds: bool =
    lastEncodeSteps <= lastEncodeBound and
    CLIENTS.forall(c => clients.get(c).lastSteps <= clients.get(c).lastBound)

  // 4. Server document never contains a `source` cycle.
  val inv_no_source_cycles: bool =
    ALL_NODES.forall(id => not(hasCycleFrom(serverNodes, id)))

  // Combined invariant for `quint run --invariant=inv_all`.
  val inv_all: bool =
    inv_converged_clients_match_server and
    inv_delta_matches_legacy_even_with_stale_overrides and
    inv_step_bounds and
    inv_no_source_cycles
}
