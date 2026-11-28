// FigCraft #2366: Web host mode confirmed saves state machine.
//
// Models interleaved user edits, document saves (Save and Save As),
// non-document exports, out-of-order / duplicate / stale host acks
// (`saved {id}` and `failed {id, error}`), save timeouts, and `figcraft:open`
// switching documents mid-save.

module figcraft_confirmed_save {
  pure val TIMEOUT: int = 3

  // Monotonic clock & IDs
  var clock: int
  var nextId: int

  // Active document state
  var docUid: int
  var rev: int
  var savedRev: int
  var hostFile: str // "" means untitled

  // Pending managed save (-1 means none)
  var pendingId: int
  var pendingDocUid: int
  var pendingRev: int
  var pendingName: str
  var pendingSaveAs: bool
  var pendingStartedAt: int

  // Last error shown to the user ("" means none)
  var lastError: str

  // Network bag of in-flight save IDs the host has received (may ack out of order,
  // duplicate, reject, or drop).
  var hostSeenIds: Set[int]

  // Ground-truth set of (docUid, rev) pairs the host actually durably persisted.
  var hostCommitted: Set[(int, int)]

  // Track which (docUid, rev) each save ID carried, so invariants can cross-check.
  var idToDocRev: int -> (int, int)
  var idToName: int -> str
  var idToSaveAs: int -> bool

  pure def isDirty(r: int, sr: int): bool = r != sr

  action init = all {
    clock' = 0,
    nextId' = 1,
    docUid' = 1,
    rev' = 0,
    savedRev' = 0,
    hostFile' = "doc.figcraft",
    pendingId' = -1,
    pendingDocUid' = -1,
    pendingRev' = 0,
    pendingName' = "",
    pendingSaveAs' = false,
    pendingStartedAt' = 0,
    lastError' = "",
    hostSeenIds' = Set(),
    hostCommitted' = Set((1, 0)),
    idToDocRev' = Map(),
    idToName' = Map(),
    idToSaveAs' = Map(),
  }

  // User edits the active document.
  action userEdit = all {
    rev < 12,
    rev' = rev + 1,
    clock' = clock,
    nextId' = nextId,
    docUid' = docUid,
    savedRev' = savedRev,
    hostFile' = hostFile,
    pendingId' = pendingId,
    pendingDocUid' = pendingDocUid,
    pendingRev' = pendingRev,
    pendingName' = pendingName,
    pendingSaveAs' = pendingSaveAs,
    pendingStartedAt' = pendingStartedAt,
    lastError' = lastError,
    hostSeenIds' = hostSeenIds,
    hostCommitted' = hostCommitted,
    idToDocRev' = idToDocRev,
    idToName' = idToName,
    idToSaveAs' = idToSaveAs,
  }

  // User triggers Save or Save As in managed host mode.
  action userBeginSave = {
    nondet saveAs = oneOf(Set(false, true))
    nondet targetName = oneOf(Set("doc.figcraft", "copy.figcraft"))
    val actualSaveAs = saveAs or (hostFile == "") or (targetName != hostFile)
    val id = nextId
    all {
      nextId < 15,
      pendingId' = id,
      pendingDocUid' = docUid,
      pendingRev' = rev,
      pendingName' = targetName,
      pendingSaveAs' = actualSaveAs,
      pendingStartedAt' = clock,
      nextId' = nextId + 1,
      lastError' = "",
      hostSeenIds' = hostSeenIds.union(Set(id)),
      idToDocRev' = idToDocRev.put(id, (docUid, rev)),
      idToName' = idToName.put(id, targetName),
      idToSaveAs' = idToSaveAs.put(id, actualSaveAs),
      // Dirty and hostFile MUST NOT change when posting save!
      clock' = clock,
      docUid' = docUid,
      rev' = rev,
      savedRev' = savedRev,
      hostFile' = hostFile,
      hostCommitted' = hostCommitted,
    }
  }

  // Host persists any seen save ID and replies with `saved {id}` (can be out of order or duplicate).
  action hostConfirm = {
    nondet id = oneOf(hostSeenIds)
    val dr = idToDocRev.get(id)
    val matches = (pendingId == id) and (pendingDocUid == docUid)
    all {
      hostCommitted' = hostCommitted.union(Set(dr)),
      if (matches) all {
        pendingId' = -1,
        pendingDocUid' = -1,
        pendingRev' = 0,
        pendingName' = "",
        pendingSaveAs' = false,
        pendingStartedAt' = 0,
        hostFile' = if (pendingSaveAs) pendingName else hostFile,
        savedRev' = if (pendingRev == rev) rev else savedRev,
        lastError' = "",
      } else all {
        pendingId' = pendingId,
        pendingDocUid' = pendingDocUid,
        pendingRev' = pendingRev,
        pendingName' = pendingName,
        pendingSaveAs' = pendingSaveAs,
        pendingStartedAt' = pendingStartedAt,
        hostFile' = hostFile,
        savedRev' = savedRev,
        lastError' = lastError,
      },
      clock' = clock,
      nextId' = nextId,
      docUid' = docUid,
      rev' = rev,
      hostSeenIds' = hostSeenIds,
      idToDocRev' = idToDocRev,
      idToName' = idToName,
      idToSaveAs' = idToSaveAs,
    }
  }

  // Host rejects any seen save ID with `failed {id, error}` (e.g. conflict or read-only).
  action hostReject = {
    nondet id = oneOf(hostSeenIds)
    val matches = (pendingId == id) and (pendingDocUid == docUid)
    all {
      if (matches) all {
        pendingId' = -1,
        pendingDocUid' = -1,
        pendingRev' = 0,
        pendingName' = "",
        pendingSaveAs' = false,
        pendingStartedAt' = 0,
        lastError' = "conflict",
      } else all {
        pendingId' = pendingId,
        pendingDocUid' = pendingDocUid,
        pendingRev' = pendingRev,
        pendingName' = pendingName,
        pendingSaveAs' = pendingSaveAs,
        pendingStartedAt' = pendingStartedAt,
        lastError' = lastError,
      },
      clock' = clock,
      nextId' = nextId,
      docUid' = docUid,
      rev' = rev,
      savedRev' = savedRev,
      hostFile' = hostFile,
      hostSeenIds' = hostSeenIds,
      hostCommitted' = hostCommitted,
      idToDocRev' = idToDocRev,
      idToName' = idToName,
      idToSaveAs' = idToSaveAs,
    }
  }

  // Clock advances and times out any expired pending save.
  action tickClock = {
    val nextClock = clock + 1
    val expired = (pendingId != -1) and (pendingStartedAt + TIMEOUT <= nextClock)
    all {
      clock < 30,
      clock' = nextClock,
      if (expired) all {
        pendingId' = -1,
        pendingDocUid' = -1,
        pendingRev' = 0,
        pendingName' = "",
        pendingSaveAs' = false,
        pendingStartedAt' = 0,
        lastError' = "timeout",
      } else all {
        pendingId' = pendingId,
        pendingDocUid' = pendingDocUid,
        pendingRev' = pendingRev,
        pendingName' = pendingName,
        pendingSaveAs' = pendingSaveAs,
        pendingStartedAt' = pendingStartedAt,
        lastError' = lastError,
      },
      nextId' = nextId,
      docUid' = docUid,
      rev' = rev,
      savedRev' = savedRev,
      hostFile' = hostFile,
      hostSeenIds' = hostSeenIds,
      hostCommitted' = hostCommitted,
      idToDocRev' = idToDocRev,
      idToName' = idToName,
      idToSaveAs' = idToSaveAs,
    }
  }

  // Host opens a new document via `figcraft:open`.
  action hostOpenNew = {
    nondet newName = oneOf(Set("other.figcraft", "doc.figcraft"))
    val newUid = docUid + 1
    all {
      docUid < 5,
      docUid' = newUid,
      rev' = 0,
      savedRev' = 0,
      hostFile' = newName,
      pendingId' = -1,
      pendingDocUid' = -1,
      pendingRev' = 0,
      pendingName' = "",
      pendingSaveAs' = false,
      pendingStartedAt' = 0,
      lastError' = "",
      hostCommitted' = hostCommitted.union(Set((newUid, 0))),
      clock' = clock,
      nextId' = nextId,
      hostSeenIds' = hostSeenIds,
      idToDocRev' = idToDocRev,
      idToName' = idToName,
      idToSaveAs' = idToSaveAs,
    }
  }

  action step = any {
    userEdit,
    userBeginSave,
    hostConfirm,
    hostReject,
    tickClock,
    hostOpenNew,
  }

  // Invariant 1 (No False Clean): If the app reports clean (`not isDirty`),
  // the host MUST have durably committed `(docUid, rev)`.
  val invNoFalseClean =
    not(isDirty(rev, savedRev)) implies hostCommitted.contains((docUid, rev))

  // Invariant 2 (Monotonicity): `savedRev <= rev` always.
  val invSavedRevBound =
    savedRev <= rev

  // Invariant 3 (Pending Consistency): Any active pending save belongs to the
  // current document, has `pendingId < nextId`, and `pendingRev <= rev`.
  val invPendingValid =
    (pendingId != -1) implies (
      pendingId < nextId and
      pendingDocUid == docUid and
      pendingRev <= rev and
      lastError == ""
    )

  // Invariant 4 (Pending Bound): No active pending save has exceeded `TIMEOUT`.
  val invNoUnexpiredTimeout =
    (pendingId != -1) implies (clock < pendingStartedAt + TIMEOUT)

  val allInvariants = and {
    invNoFalseClean,
    invSavedRevBound,
    invPendingValid,
    invNoUnexpiredTimeout,
  }
}
