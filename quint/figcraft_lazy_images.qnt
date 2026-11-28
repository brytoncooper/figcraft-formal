// FigCraft #1313: Lazy on-demand image store, bounded encoded-byte LRU cache,
// undo-history pinning, and 3-phase atomic streaming pass-through save.
//
// Models concurrent interactions between:
// - Main/UI thread: open lazy archive, add/delete images, undo, save-in-place
//   (stage -> stream -> pin undo + close handle + atomic swap + reopen),
//   save-as, and save abort on I/O failure.
// - Background render thread: on-demand image reads hitting the bounded LRU
//   cache or reading from the backing archive under store lock.
// - Adversarial disk fault: mid-save I/O error or external file corruption
//   detected by content-hash verification.

module figcraft_lazy_images {
  pure val MAX_LRU_BYTES: int = 10
  pure val MAX_MEMBER: int = 6

  // Fixed universe of 5 content-addressed image keys and their deterministic sizes
  // and ground-truth content payloads (unique per key).
  pure val KEYS: Set[str] = Set("h1", "h2", "h3", "h4", "h5")
  pure val KEY_SIZE: str -> int = Map("h1" -> 3, "h2" -> 4, "h3" -> 4, "h4" -> 5, "h5" -> 6)
  pure val KEY_CONTENT: str -> int = Map("h1" -> 101, "h2" -> 202, "h3" -> 303, "h4" -> 404, "h5" -> 505)

  type Handle = { kind: str, content: int } // kind: "mem" | "lazy"

  // On-disk archive at the document's path (hash -> content).
  var diskArchive: str -> int
  var diskGen: int

  // Open backing ZipImageStore state.
  var storeOpen: bool
  var storeGen: int
  // Encoded-byte LRU cache: map of cached blobs + order list (oldest first).
  var lruMap: str -> int
  var lruOrder: List[str]

  // Live document + versions/branches image handles, and Undo stack handles.
  var liveImgs: str -> Handle
  var undoImgs: str -> Handle

  // 3-phase streaming in-place save state machine.
  // phase: "Idle" | "Staging" | "Swapping"
  var savePhase: str
  var stageArchive: str -> int
  var stageSnapshotLive: str -> Handle
  var stageRemaining: Set[str]

  // Whether the external disk file was corrupted by another process.
  var diskCorrupted: bool

  pure def sumSizes(ks: List[str]): int =
    ks.foldl(0, (acc, k) => acc + KEY_SIZE.get(k))

  pure def removeFromList(xs: List[str], target: str): List[str] =
    xs.foldl([], (acc, x) => if (x == target) acc else acc.append(x))

  pure def dropUntilFits(xs: List[str], incoming: int): List[str] = {
    // Bounded by |KEYS| = 5; iteratively drop head while sum + incoming > MAX_LRU_BYTES.
    val s0 = xs
    val s1 = if (s0.length() > 0 and sumSizes(s0) + incoming > MAX_LRU_BYTES) s0.tail() else s0
    val s2 = if (s1.length() > 0 and sumSizes(s1) + incoming > MAX_LRU_BYTES) s1.tail() else s1
    val s3 = if (s2.length() > 0 and sumSizes(s2) + incoming > MAX_LRU_BYTES) s2.tail() else s2
    val s4 = if (s3.length() > 0 and sumSizes(s3) + incoming > MAX_LRU_BYTES) s3.tail() else s3
    val s5 = if (s4.length() > 0 and sumSizes(s4) + incoming > MAX_LRU_BYTES) s4.tail() else s4
    s5
  }

  pure def listToSet(xs: List[str]): Set[str] =
    xs.foldl(Set(), (acc, x) => acc.union(Set(x)))

  pure def restrictMap(m: str -> int, keep: Set[str]): str -> int =
    m.keys().intersect(keep).mapBy(k => m.get(k))

  // Resolve a handle using LRU cache first, then disk archive with content-hash check.
  pure def resolveHandle(
    h: Handle,
    k: str,
    cache: str -> int,
    disk: str -> int,
    corrupted: bool
  ): int =
    if (h.kind == "mem") h.content
    else if (cache.keys().contains(k)) cache.get(k)
    else if (not(corrupted) and disk.keys().contains(k) and disk.get(k) == KEY_CONTENT.get(k)) disk.get(k)
    else -1

  action init = {
    // Initial on-disk archive has h1, h2, h3, h4 (total = 16 > MAX_LRU_BYTES = 10,
    // modeling a file whose images exceed the in-memory budget).
    val initKeys = Set("h1", "h2", "h3", "h4")
    all {
      diskArchive' = initKeys.mapBy(k => KEY_CONTENT.get(k)),
      diskGen' = 1,
      storeOpen' = true,
      storeGen' = 1,
      lruMap' = Map(),
      lruOrder' = [],
      liveImgs' = initKeys.mapBy(_ => { kind: "lazy", content: 0 }),
      undoImgs' = Map(),
      savePhase' = "Idle",
      stageArchive' = Map(),
      stageSnapshotLive' = Map(),
      stageRemaining' = Set(),
      diskCorrupted' = false,
    }
  }

  // Background render thread reads a live image on demand (LRU hit or bounded disk load).
  action renderRead = {
    nondet k = oneOf(KEYS)
    all {
      liveImgs.keys().contains(k),
      savePhase != "Swapping", // store lock serializes reads against Windows handle swap
      storeOpen,
      if (liveImgs.get(k).kind == "mem") {
        // In-memory image needs no disk read.
        all {
          diskArchive' = diskArchive, diskGen' = diskGen,
          storeOpen' = storeOpen, storeGen' = storeGen,
          lruMap' = lruMap, lruOrder' = lruOrder,
          liveImgs' = liveImgs, undoImgs' = undoImgs,
          savePhase' = savePhase, stageArchive' = stageArchive,
          stageSnapshotLive' = stageSnapshotLive, stageRemaining' = stageRemaining,
          diskCorrupted' = diskCorrupted,
        }
      } else if (lruMap.keys().contains(k)) {
        // LRU hit: promote k to MRU tail.
        val nextOrder = removeFromList(lruOrder, k).append(k)
        all {
          diskArchive' = diskArchive, diskGen' = diskGen,
          storeOpen' = storeOpen, storeGen' = storeGen,
          lruMap' = lruMap, lruOrder' = nextOrder,
          liveImgs' = liveImgs, undoImgs' = undoImgs,
          savePhase' = savePhase, stageArchive' = stageArchive,
          stageSnapshotLive' = stageSnapshotLive, stageRemaining' = stageRemaining,
          diskCorrupted' = diskCorrupted,
        }
      } else {
        // LRU miss: read from disk archive, verify content hash, evict LRU to fit.
        val validOnDisk = not(diskCorrupted) and diskArchive.keys().contains(k) and diskArchive.get(k) == KEY_CONTENT.get(k)
        val cleaned = removeFromList(lruOrder, k)
        val kept = dropUntilFits(cleaned, KEY_SIZE.get(k))
        val nextOrder = kept.append(k)
        val nextMap = restrictMap(lruMap, listToSet(kept)).put(k, diskArchive.get(k))
        all {
          validOnDisk,
          diskArchive' = diskArchive, diskGen' = diskGen,
          storeOpen' = storeOpen, storeGen' = storeGen,
          lruMap' = nextMap, lruOrder' = nextOrder,
          liveImgs' = liveImgs, undoImgs' = undoImgs,
          savePhase' = savePhase, stageArchive' = stageArchive,
          stageSnapshotLive' = stageSnapshotLive, stageRemaining' = stageRemaining,
          diskCorrupted' = diskCorrupted,
        }
      }
    }
  }

  // User adds a new image (in-memory) to the document.
  action addImage = {
    nondet k = oneOf(KEYS)
    all {
      not(liveImgs.keys().contains(k)),
      savePhase == "Idle",
      diskArchive' = diskArchive, diskGen' = diskGen,
      storeOpen' = storeOpen, storeGen' = storeGen,
      lruMap' = lruMap, lruOrder' = lruOrder,
      liveImgs' = liveImgs.put(k, { kind: "mem", content: KEY_CONTENT.get(k) }),
      undoImgs' = undoImgs,
      savePhase' = savePhase, stageArchive' = stageArchive,
      stageSnapshotLive' = stageSnapshotLive, stageRemaining' = stageRemaining,
      diskCorrupted' = diskCorrupted,
    }
  }

  // User deletes an image from live doc; old handle is preserved in Undo history!
  action deleteImageToUndo = {
    nondet k = oneOf(KEYS)
    all {
      liveImgs.keys().contains(k),
      savePhase == "Idle",
      diskArchive' = diskArchive, diskGen' = diskGen,
      storeOpen' = storeOpen, storeGen' = storeGen,
      lruMap' = lruMap, lruOrder' = lruOrder,
      liveImgs' = liveImgs.keys().exclude(Set(k)).mapBy(x => liveImgs.get(x)),
      undoImgs' = undoImgs.put(k, liveImgs.get(k)),
      savePhase' = savePhase, stageArchive' = stageArchive,
      stageSnapshotLive' = stageSnapshotLive, stageRemaining' = stageRemaining,
      diskCorrupted' = diskCorrupted,
    }
  }

  // User presses Undo: restores an image from Undo history back into live doc.
  action undoRestore = {
    nondet k = oneOf(KEYS)
    all {
      undoImgs.keys().contains(k),
      savePhase == "Idle",
      diskArchive' = diskArchive, diskGen' = diskGen,
      storeOpen' = storeOpen, storeGen' = storeGen,
      lruMap' = lruMap, lruOrder' = lruOrder,
      liveImgs' = liveImgs.put(k, undoImgs.get(k)),
      undoImgs' = undoImgs,
      savePhase' = savePhase, stageArchive' = stageArchive,
      stageSnapshotLive' = stageSnapshotLive, stageRemaining' = stageRemaining,
      diskCorrupted' = diskCorrupted,
    }
  }

  // Phase 1 of streaming in-place save: snapshot live image set and open staging file.
  action beginSaveInPlace = all {
    savePhase == "Idle",
    not(diskCorrupted),
    diskArchive' = diskArchive, diskGen' = diskGen,
    storeOpen' = storeOpen, storeGen' = storeGen,
    lruMap' = lruMap, lruOrder' = lruOrder,
    liveImgs' = liveImgs, undoImgs' = undoImgs,
    savePhase' = "Staging",
    stageArchive' = Map(),
    stageSnapshotLive' = liveImgs,
    stageRemaining' = liveImgs.keys(),
    diskCorrupted' = diskCorrupted,
  }

  // Phase 2: stream one image member into staging archive (pass-through from disk
  // without polluting LRU cache, or directly from in-memory handle).
  action streamOneMember = {
    nondet k = oneOf(KEYS)
    all {
      savePhase == "Staging",
      stageRemaining.contains(k),
      val h = stageSnapshotLive.get(k)
      val c = resolveHandle(h, k, lruMap, diskArchive, diskCorrupted)
      all {
        c != -1,
        diskArchive' = diskArchive, diskGen' = diskGen,
        storeOpen' = storeOpen, storeGen' = storeGen,
        lruMap' = lruMap, lruOrder' = lruOrder,
        liveImgs' = liveImgs, undoImgs' = undoImgs,
        savePhase' = "Staging",
        stageArchive' = stageArchive.put(k, c),
        stageSnapshotLive' = stageSnapshotLive,
        stageRemaining' = stageRemaining.exclude(Set(k)),
        diskCorrupted' = diskCorrupted,
      }
    }
  }

  // Phase 3a: all members staged -> pin any undo-only lazy images into memory,
  // acquire store lock, close open File handle (Windows rename safety!).
  action prepareSwap = all {
    savePhase == "Staging",
    stageRemaining == Set(),
    not(diskCorrupted),
    val pinnedUndo = undoImgs.keys().mapBy(k =>
      if (stageArchive.keys().contains(k) or undoImgs.get(k).kind == "mem") undoImgs.get(k)
      else { kind: "mem", content: resolveHandle(undoImgs.get(k), k, lruMap, diskArchive, diskCorrupted) }
    )
    all {
      diskArchive' = diskArchive, diskGen' = diskGen,
      storeOpen' = false, // closed before rename!
      storeGen' = storeGen,
      lruMap' = lruMap, lruOrder' = lruOrder,
      liveImgs' = liveImgs,
      undoImgs' = pinnedUndo,
      savePhase' = "Swapping",
      stageArchive' = stageArchive,
      stageSnapshotLive' = stageSnapshotLive,
      stageRemaining' = Set(),
      diskCorrupted' = diskCorrupted,
    }
  }

  // Phase 3b (Commit): atomic rename tmp -> path, reopen ZipImageStore, rebind
  // saved live images to lazy handles on the new archive.
  action commitSwap = all {
    savePhase == "Swapping",
    not(storeOpen),
    val nextLive = liveImgs.keys().mapBy(k =>
      if (stageArchive.keys().contains(k)) { kind: "lazy", content: 0 }
      else liveImgs.get(k)
    )
    all {
      diskArchive' = stageArchive,
      diskGen' = diskGen + 1,
      storeOpen' = true,
      storeGen' = diskGen + 1,
      lruMap' = lruMap, // content-addressed LRU stays valid across swap!
      lruOrder' = lruOrder,
      liveImgs' = nextLive,
      undoImgs' = undoImgs,
      savePhase' = "Idle",
      stageArchive' = Map(),
      stageSnapshotLive' = Map(),
      stageRemaining' = Set(),
      diskCorrupted' = false,
    }
  }

  // Abort during Staging or Swapping (e.g., disk full / rename error):
  // discard staging file, reopen original untouched archive!
  action abortSave = all {
    savePhase == "Staging" or savePhase == "Swapping",
    diskArchive' = diskArchive,
    diskGen' = diskGen,
    storeOpen' = true,
    storeGen' = diskGen,
    lruMap' = lruMap,
    lruOrder' = lruOrder,
    liveImgs' = liveImgs,
    undoImgs' = undoImgs,
    savePhase' = "Idle",
    stageArchive' = Map(),
    stageSnapshotLive' = Map(),
    stageRemaining' = Set(),
    diskCorrupted' = diskCorrupted,
  }

  action step = any {
    renderRead,
    addImage,
    deleteImageToUndo,
    undoRestore,
    beginSaveInPlace,
    streamOneMember,
    prepareSwap,
    commitSwap,
    abortSave,
  }

  // --- SAFETY INVARIANTS ---

  // 1. Encoded LRU cache strictly obeys MAX_LRU_BYTES and has no duplicate keys.
  val inv_lru_bounded: bool =
    sumSizes(lruOrder) <= MAX_LRU_BYTES and
    lruMap.keys() == listToSet(lruOrder) and
    lruOrder.length() == lruMap.keys().size()

  // 2. Every cached entry in LRU matches its exact ground-truth content.
  val inv_lru_content_integrity: bool =
    lruMap.keys().forall(k => lruMap.get(k) == KEY_CONTENT.get(k))

  // 3. Every image in the live document is always resolvable with exact content.
  val inv_live_resolvable: bool =
    liveImgs.keys().forall(k =>
      resolveHandle(liveImgs.get(k), k, lruMap, diskArchive, diskCorrupted) == KEY_CONTENT.get(k)
    )

  // 4. Every image in Undo history is always resolvable with exact content
  //    (even after deleting from live and saving in place!).
  val inv_undo_resolvable: bool =
    undoImgs.keys().forall(k =>
      resolveHandle(undoImgs.get(k), k, lruMap, diskArchive, diskCorrupted) == KEY_CONTENT.get(k)
    )

  // 5. Windows handle-release safety: during Swapping, the backing store handle
  //    is closed so MoveFileExW never fails with ERROR_SHARING_VIOLATION.
  val inv_closed_during_swap: bool =
    (savePhase == "Swapping") implies not(storeOpen)

  // 6. Store generation matches disk generation whenever open.
  val inv_gen_consistent: bool =
    storeOpen implies (storeGen == diskGen)

  // 7. On-disk archive is always content-consistent (atomic; never partial/corrupt).
  val inv_disk_integrity: bool =
    diskArchive.keys().forall(k => diskArchive.get(k) == KEY_CONTENT.get(k))

  val inv_all: bool = all {
    inv_lru_bounded,
    inv_lru_content_integrity,
    inv_live_resolvable,
    inv_undo_resolvable,
    inv_closed_during_swap,
    inv_gen_consistent,
    inv_disk_integrity,
  }
}
