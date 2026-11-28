// FigCraft Beta Blocker #2 (Gaps #1 & #3): `.fig` import resolution state machine.
//
// Models incremental `.fig` decoding & resolution of:
// - Table grid containers (`TABLE` + `TABLE_CELL` positioned by positive row/column tracks),
// - Connector label snapshots vs. fallback pill containers when snapshots are missing,
// - Vector-region style/variable paint links with fail-closed local fallback,
// - Strict value/node budget ceilings under partial or hostile inputs.
//
// Invariants checked across bounded random traces:
// - `invBudgetBounded`: imported node count never exceeds `MAX_NODES`.
// - `invNoDanglingParents`: every imported non-root node has a valid existing parent.
// - `invNoDanglingStyleRefs`: every linked region style resolves to a declared style or falls back to local paint.
// - `invTableCellsDisjoint`: cells within an imported table never overlap and stay within table bounds.
// - `invConnectorPillContainsLabel`: every fallback connector label pill strictly contains its text box.

module figcraft_fig_import_fidelity {
  pure val MAX_NODES: int = 12
  pure val KNOWN_STYLES: Set[int] = Set(1, 2, 3)

  type Cell = { row: int, col: int, x: int, y: int, w: int, h: int }
  type Pill = { lx: int, lw: int, px: int, pillX: int, pillW: int }
  type RegionLink = { linkedStyle: int, hasValidStyle: bool, fallbackLocal: bool }

  var nodeCount: int
  var nodes: Set[int]
  var parentOf: int -> int
  var tableWidth: int
  var tableHeight: int
  var tableCells: Set[Cell]
  var connectorPills: Set[Pill]
  var regionLinks: Set[RegionLink]
  var warnings: int
  var rejectedBudget: bool

  pure def colX(c: int): int =
    if (c == 0) 0 else if (c == 1) 100 else 240

  pure def colW(c: int): int =
    if (c == 0) 100 else if (c == 1) 140 else 120

  pure def rowY(r: int): int =
    if (r == 0) 0 else if (r == 1) 40 else 90

  pure def rowH(r: int): int =
    if (r == 0) 40 else if (r == 1) 50 else 60

  action init = all {
    nodeCount' = 1,
    nodes' = Set(0),
    parentOf' = Map(0 -> 0),
    tableWidth' = 360,
    tableHeight' = 150,
    tableCells' = Set(),
    connectorPills' = Set(),
    regionLinks' = Set(),
    warnings' = 0,
    rejectedBudget' = false,
  }

  // Import a table cell at `(r, c)` attached to an existing parent node.
  action importTableCell = {
    nondet r = oneOf(Set(0, 1, 2))
    nondet c = oneOf(Set(0, 1, 2))
    nondet parent = oneOf(nodes)
    val cell = { row: r, col: c, x: colX(c), y: rowY(r), w: colW(c), h: rowH(r) }
    val alreadyPlaced = tableCells.exists(existing => existing.row == r and existing.col == c)
    if (nodeCount < MAX_NODES and not(alreadyPlaced)) all {
      nodeCount' = nodeCount + 1,
      nodes' = nodes.union(Set(nodeCount)),
      parentOf' = parentOf.put(nodeCount, parent),
      tableWidth' = tableWidth,
      tableHeight' = tableHeight,
      tableCells' = tableCells.union(Set(cell)),
      connectorPills' = connectorPills,
      regionLinks' = regionLinks,
      warnings' = warnings,
      rejectedBudget' = rejectedBudget,
    } else all {
      nodeCount' = nodeCount,
      nodes' = nodes,
      parentOf' = parentOf,
      tableWidth' = tableWidth,
      tableHeight' = tableHeight,
      tableCells' = tableCells,
      connectorPills' = connectorPills,
      regionLinks' = regionLinks,
      warnings' = warnings + 1,
      rejectedBudget' = if (nodeCount >= MAX_NODES) true else rejectedBudget,
    }
  }

  // Import a connector label without a saved snapshot -> synthesize centered fallback pill.
  action importConnectorFallbackLabel = {
    nondet lx = oneOf(Set(20, 60, 120))
    nondet lw = oneOf(Set(40, 80))
    nondet pad = oneOf(Set(4, 8))
    nondet parent = oneOf(nodes)
    val pill = { lx: lx, lw: lw, px: pad, pillX: lx - pad, pillW: lw + 2 * pad }
    if (nodeCount + 2 <= MAX_NODES) all {
      nodeCount' = nodeCount + 2,
      nodes' = nodes.union(Set(nodeCount, nodeCount + 1)),
      parentOf' = parentOf.put(nodeCount, parent).put(nodeCount + 1, nodeCount),
      tableWidth' = tableWidth,
      tableHeight' = tableHeight,
      tableCells' = tableCells,
      connectorPills' = connectorPills.union(Set(pill)),
      regionLinks' = regionLinks,
      warnings' = warnings,
      rejectedBudget' = rejectedBudget,
    } else all {
      nodeCount' = nodeCount,
      nodes' = nodes,
      parentOf' = parentOf,
      tableWidth' = tableWidth,
      tableHeight' = tableHeight,
      tableCells' = tableCells,
      connectorPills' = connectorPills,
      regionLinks' = regionLinks,
      warnings' = warnings + 1,
      rejectedBudget' = true,
    }
  }

  // Resolve a vector-region paint style reference (known style -> link, unknown -> fail-closed local paint).
  action resolveRegionStyle = {
    nondet sid = oneOf(Set(1, 2, 3, 99))
    val known = KNOWN_STYLES.contains(sid)
    val link = {
      linkedStyle: if (known) sid else 0,
      hasValidStyle: known,
      fallbackLocal: not(known),
    }
    all {
      nodeCount' = nodeCount,
      nodes' = nodes,
      parentOf' = parentOf,
      tableWidth' = tableWidth,
      tableHeight' = tableHeight,
      tableCells' = tableCells,
      connectorPills' = connectorPills,
      regionLinks' = regionLinks.union(Set(link)),
      warnings' = if (known) warnings else warnings + 1,
      rejectedBudget' = rejectedBudget,
    }
  }

  action step = any {
    importTableCell,
    importConnectorFallbackLabel,
    resolveRegionStyle,
  }

  val invBudgetBounded: bool =
    nodeCount <= MAX_NODES and nodes.size() == nodeCount

  val invNoDanglingParents: bool =
    nodes.forall(id => nodes.contains(parentOf.get(id)))

  val invTableCellsDisjoint: bool =
    tableCells.forall(a =>
      a.x + a.w <= tableWidth and a.y + a.h <= tableHeight and
      tableCells.forall(b =>
        (a.row == b.row and a.col == b.col) or
        (a.x + a.w <= b.x or b.x + b.w <= a.x or a.y + a.h <= b.y or b.y + b.h <= a.y)
      )
    )

  val invConnectorPillContainsLabel: bool =
    connectorPills.forall(p =>
      p.pillX <= p.lx and
      p.lx + p.lw <= p.pillX + p.pillW and
      2 * p.pillX + p.pillW == 2 * p.lx + p.lw
    )

  val invNoDanglingStyleRefs: bool =
    regionLinks.forall(l =>
      (l.hasValidStyle and KNOWN_STYLES.contains(l.linkedStyle) and not(l.fallbackLocal)) or
      (not(l.hasValidStyle) and l.linkedStyle == 0 and l.fallbackLocal)
    )

  val allInvariants: bool = all {
    invBudgetBounded,
    invNoDanglingParents,
    invTableCellsDisjoint,
    invConnectorPillContainsLabel,
    invNoDanglingStyleRefs,
  }
}
