// FigCraft Collab DST: Multi-client partition, offline edit queues, log eviction,
// server compaction, and crash-restart durability model.
//
// Verifies:
// - `invDurableCommittedSeq`: every sequence number acknowledged to clients is durable on disk
//   (snapshotSeq + flushed log entries cover `serverSeq`), surviving crashes and compactions.
// - `invClientNeverAheadOfServer`: no client's confirmed sequence exceeds `serverSeq`.
// - `invSyncedClientsMatchServer`: every online synced client has exact state equality with server.

module figcraft_collab_dst {
  pure val CLIENTS: Set[int] = Set(1, 2, 3)
  pure val LOG_CAP: int = 3

  // Server authoritative state + durable disk state (snapshot + WAL)
  var serverSeq: int
  var serverVal: int
  var diskSnapSeq: int
  var diskSnapVal: int
  var diskLogTailSeq: int
  var diskLogTailVal: int
  var logBaseSeq: int

  // Per-client state
  var online: int -> bool
  var clientSeq: int -> int
  var clientVal: int -> int
  var offlinePending: int -> int

  action init = all {
    serverSeq' = 0,
    serverVal' = 0,
    diskSnapSeq' = 0,
    diskSnapVal' = 0,
    diskLogTailSeq' = 0,
    diskLogTailVal' = 0,
    logBaseSeq' = 0,
    online' = CLIENTS.mapBy(_ => true),
    clientSeq' = CLIENTS.mapBy(_ => 0),
    clientVal' = CLIENTS.mapBy(_ => 0),
    offlinePending' = CLIENTS.mapBy(_ => 0),
  }

  // Online client submits an edit; server flushes WAL to disk BEFORE acknowledging.
  action onlineEdit = {
    nondet cid = oneOf(CLIENTS)
    nondet delta = oneOf(Set(1, 2, 3))
    val nextSeq = serverSeq + 1
    val nextVal = serverVal + delta
    val nextBase = if (nextSeq - logBaseSeq > LOG_CAP) nextSeq - LOG_CAP else logBaseSeq
    all {
      online.get(cid),
      serverSeq < 25,
      serverSeq' = nextSeq,
      serverVal' = nextVal,
      diskSnapSeq' = diskSnapSeq,
      diskSnapVal' = diskSnapVal,
      diskLogTailSeq' = nextSeq,
      diskLogTailVal' = nextVal,
      logBaseSeq' = nextBase,
      online' = online,
      clientSeq' = clientSeq.set(cid, nextSeq),
      clientVal' = clientVal.set(cid, nextVal),
      offlinePending' = offlinePending,
    }
  }

  // Online client catches up (either incrementally from log or via snapshot after eviction).
  action syncOnlineClient = {
    nondet cid = oneOf(CLIENTS)
    all {
      online.get(cid),
      clientSeq.get(cid) < serverSeq,
      serverSeq' = serverSeq,
      serverVal' = serverVal,
      diskSnapSeq' = diskSnapSeq,
      diskSnapVal' = diskSnapVal,
      diskLogTailSeq' = diskLogTailSeq,
      diskLogTailVal' = diskLogTailVal,
      logBaseSeq' = logBaseSeq,
      online' = online,
      clientSeq' = clientSeq.set(cid, serverSeq),
      clientVal' = clientVal.set(cid, serverVal),
      offlinePending' = offlinePending,
    }
  }

  // Partition a client and queue an offline edit locally.
  action partitionClient = {
    nondet cid = oneOf(CLIENTS)
    all {
      online.get(cid),
      serverSeq' = serverSeq,
      serverVal' = serverVal,
      diskSnapSeq' = diskSnapSeq,
      diskSnapVal' = diskSnapVal,
      diskLogTailSeq' = diskLogTailSeq,
      diskLogTailVal' = diskLogTailVal,
      logBaseSeq' = logBaseSeq,
      online' = online.set(cid, false),
      clientSeq' = clientSeq,
      clientVal' = clientVal,
      offlinePending' = offlinePending,
    }
  }

  action queueOfflineEdit = {
    nondet cid = oneOf(CLIENTS)
    nondet delta = oneOf(Set(1, 2))
    all {
      not(online.get(cid)),
      offlinePending.get(cid) < 6,
      serverSeq' = serverSeq,
      serverVal' = serverVal,
      diskSnapSeq' = diskSnapSeq,
      diskSnapVal' = diskSnapVal,
      diskLogTailSeq' = diskLogTailSeq,
      diskLogTailVal' = diskLogTailVal,
      logBaseSeq' = logBaseSeq,
      online' = online,
      clientSeq' = clientSeq,
      clientVal' = clientVal,
      offlinePending' = offlinePending.set(cid, offlinePending.get(cid) + delta),
    }
  }

  // Reconnect partitioned client: catch up (log or snapshot) + flush offline queue atomically.
  action reconnectClient = {
    nondet cid = oneOf(CLIENTS)
    val pending = offlinePending.get(cid)
    val nextSeq = if (pending > 0) serverSeq + 1 else serverSeq
    val nextVal = serverVal + pending
    val nextBase = if (nextSeq - logBaseSeq > LOG_CAP) nextSeq - LOG_CAP else logBaseSeq
    all {
      not(online.get(cid)),
      serverSeq < 25,
      serverSeq' = nextSeq,
      serverVal' = nextVal,
      diskSnapSeq' = diskSnapSeq,
      diskSnapVal' = diskSnapVal,
      diskLogTailSeq' = nextSeq,
      diskLogTailVal' = nextVal,
      logBaseSeq' = nextBase,
      online' = online.set(cid, true),
      clientSeq' = clientSeq.set(cid, nextSeq),
      clientVal' = clientVal.set(cid, nextVal),
      offlinePending' = offlinePending.set(cid, 0),
    }
  }

  // Server compacts WAL into durable snapshot atomically.
  action compactServer = all {
    diskSnapSeq < diskLogTailSeq,
    serverSeq' = serverSeq,
    serverVal' = serverVal,
    diskSnapSeq' = diskLogTailSeq,
    diskSnapVal' = diskLogTailVal,
    diskLogTailSeq' = diskLogTailSeq,
    diskLogTailVal' = diskLogTailVal,
    logBaseSeq' = diskLogTailSeq,
    online' = online,
    clientSeq' = clientSeq,
    clientVal' = clientVal,
    offlinePending' = offlinePending,
  }

  // Server crashes and reloads from durable disk snapshot + WAL; all clients disconnect cleanly.
  action crashAndRestart = {
    val recoveredSeq = if (diskLogTailSeq >= diskSnapSeq) diskLogTailSeq else diskSnapSeq
    val recoveredVal = if (diskLogTailSeq >= diskSnapSeq) diskLogTailVal else diskSnapVal
    all {
      serverSeq' = recoveredSeq,
      serverVal' = recoveredVal,
      diskSnapSeq' = diskSnapSeq,
      diskSnapVal' = diskSnapVal,
      diskLogTailSeq' = diskLogTailSeq,
      diskLogTailVal' = diskLogTailVal,
      logBaseSeq' = recoveredSeq,
      online' = CLIENTS.mapBy(_ => false),
      clientSeq' = clientSeq,
      clientVal' = clientVal,
      offlinePending' = offlinePending,
    }
  }

  action step = any {
    onlineEdit,
    syncOnlineClient,
    partitionClient,
    queueOfflineEdit,
    reconnectClient,
    compactServer,
    crashAndRestart,
  }

  val invDurableCommittedSeq: bool =
    diskLogTailSeq == serverSeq and diskLogTailVal == serverVal and diskSnapSeq <= diskLogTailSeq

  val invClientNeverAheadOfServer: bool =
    CLIENTS.forall(c => clientSeq.get(c) <= serverSeq)

  val invSyncedClientsMatchServer: bool =
    CLIENTS.forall(c =>
      (clientSeq.get(c) != serverSeq) or (clientVal.get(c) == serverVal)
    )

  val allInvariants: bool = all {
    invDurableCommittedSeq,
    invClientNeverAheadOfServer,
    invSyncedClientsMatchServer,
  }
}
