// FigCraft #1250 / #501: Retained canvas sensitivity cache and page-scoped invalidation.
//
// Models a multi-page document where users edit layers (changing noise/blur/pattern-source
// flags on any page), switch pages, zoom, and pan, while `Retained` caches the active
// page's `Sensitive` summary keyed by `(docRev, pageId)`.
//
// Verifies that the cached `Sensitive` summary used on every render frame ALWAYS matches
// the exact ground-truth summary recomputed from the current document for the active page.

module figcraft_retained_render {
  pure val PAGES: Set[int] = Set(1, 2, 3)
  pure val LAYERS: Set[int] = Set(10, 11, 20, 21, 30, 31)

  pure def layerPage(id: int): int =
    if (id < 20) 1 else if (id < 30) 2 else 3

  // Document state: revision counter + per-layer blur radius & noisy flag
  var docRev: int
  var layerBlur: int -> int
  var layerNoisy: int -> bool

  // Active viewport state
  var activePage: int
  var zoomLevel: int
  var panX: int

  // Retained renderer's cached Sensitive summary
  var cacheValid: bool
  var cacheDocRev: int
  var cachePage: int
  var cacheMaxBlur: int
  var cacheNoisyCount: int

  // Last rendered frame's observed Sensitive values
  var lastRenderedMaxBlur: int
  var lastRenderedNoisyCount: int

  pure def groundMaxBlur(pg: int, blurs: int -> int): int =
    LAYERS.filter(id => layerPage(id) == pg)
      .fold(0, (acc, id) => if (blurs.get(id) > acc) blurs.get(id) else acc)

  pure def groundNoisyCount(pg: int, noisy: int -> bool): int =
    LAYERS.filter(id => layerPage(id) == pg and noisy.get(id)).size()

  action init = all {
    docRev' = 1,
    layerBlur' = LAYERS.mapBy(_ => 0),
    layerNoisy' = LAYERS.mapBy(_ => false),
    activePage' = 1,
    zoomLevel' = 100,
    panX' = 0,
    cacheValid' = true,
    cacheDocRev' = 1,
    cachePage' = 1,
    cacheMaxBlur' = 0,
    cacheNoisyCount' = 0,
    lastRenderedMaxBlur' = 0,
    lastRenderedNoisyCount' = 0,
  }

  // Edit a layer on any page (increments docRev).
  action editLayer = {
    nondet lid = oneOf(LAYERS)
    nondet newBlur = oneOf(Set(0, 8, 24))
    nondet newNoisy = oneOf(Set(false, true))
    val nextBlur = layerBlur.set(lid, newBlur)
    val nextNoisy = layerNoisy.set(lid, newNoisy)
    val nextRev = docRev + 1
    // Render frame immediately after edit: cache misses because docRev changed.
    val mb = groundMaxBlur(activePage, nextBlur)
    val nc = groundNoisyCount(activePage, nextNoisy)
    all {
      docRev < 40,
      docRev' = nextRev,
      layerBlur' = nextBlur,
      layerNoisy' = nextNoisy,
      activePage' = activePage,
      zoomLevel' = zoomLevel,
      panX' = panX,
      cacheValid' = true,
      cacheDocRev' = nextRev,
      cachePage' = activePage,
      cacheMaxBlur' = mb,
      cacheNoisyCount' = nc,
      lastRenderedMaxBlur' = mb,
      lastRenderedNoisyCount' = nc,
    }
  }

  // Zoom or pan on the current page: cache HIT reuses cached Sensitive summary.
  action zoomOrPan = {
    nondet nextZoom = oneOf(Set(25, 50, 100, 200, 400))
    nondet nextPan = oneOf(Set(-200, 0, 200, 600))
    val hit = cacheValid and cacheDocRev == docRev and cachePage == activePage
    val mb = if (hit) cacheMaxBlur else groundMaxBlur(activePage, layerBlur)
    val nc = if (hit) cacheNoisyCount else groundNoisyCount(activePage, layerNoisy)
    all {
      docRev' = docRev,
      layerBlur' = layerBlur,
      layerNoisy' = layerNoisy,
      activePage' = activePage,
      zoomLevel' = nextZoom,
      panX' = nextPan,
      cacheValid' = true,
      cacheDocRev' = docRev,
      cachePage' = activePage,
      cacheMaxBlur' = mb,
      cacheNoisyCount' = nc,
      lastRenderedMaxBlur' = mb,
      lastRenderedNoisyCount' = nc,
    }
  }

  // Switch active page: cache misses on pageId change and recomputes for new page.
  action switchPage = {
    nondet nextPage = oneOf(PAGES)
    val hit = cacheValid and cacheDocRev == docRev and cachePage == nextPage
    val mb = if (hit) cacheMaxBlur else groundMaxBlur(nextPage, layerBlur)
    val nc = if (hit) cacheNoisyCount else groundNoisyCount(nextPage, layerNoisy)
    all {
      docRev' = docRev,
      layerBlur' = layerBlur,
      layerNoisy' = layerNoisy,
      activePage' = nextPage,
      zoomLevel' = zoomLevel,
      panX' = panX,
      cacheValid' = true,
      cacheDocRev' = docRev,
      cachePage' = nextPage,
      cacheMaxBlur' = mb,
      cacheNoisyCount' = nc,
      lastRenderedMaxBlur' = mb,
      lastRenderedNoisyCount' = nc,
    }
  }

  action step = any {
    editLayer,
    zoomOrPan,
    switchPage,
  }

  // Invariant: Cached and rendered Sensitive summary ALWAYS equals ground truth
  // for `(docRev, activePage)`.
  val invExactMatch = and {
    lastRenderedMaxBlur == groundMaxBlur(activePage, layerBlur),
    lastRenderedNoisyCount == groundNoisyCount(activePage, layerNoisy),
    cacheValid implies (
      cacheDocRev == docRev and
      cachePage == activePage and
      cacheMaxBlur == groundMaxBlur(activePage, layerBlur) and
      cacheNoisyCount == groundNoisyCount(activePage, layerNoisy)
    ),
  }
}
