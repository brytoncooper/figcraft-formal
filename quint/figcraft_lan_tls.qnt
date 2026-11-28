// FigCraft #1131: Encrypted LAN collaboration with ephemeral pinned TLS certificates.
//
// Models a LAN host holding an ephemeral self-signed Ed25519 certificate (fingerprint `hostCert`),
// a legitimate guest holding an invite with pinned `expectedCert == hostCert` and `sessionToken`,
// and an active LAN attacker (ARP-spoof / passive sniffer / MITM with forged cert `attackerCert`).
//
// Verifies that under pinned TLS:
// - The session token is NEVER sent before TLS cert-pin verification succeeds.
// - A MITM presenting any certificate other than `hostCert` is ALWAYS rejected before `Hello`.
// - The attacker NEVER learns the session token or joins the host session.

module figcraft_lan_tls {
  pure val HOST_CERT: int = 1
  pure val ATTACKER_CERT: int = 2
  pure val VALID_TOKEN: int = 42

  // Connection phase of the legitimate guest:
  // 0 = idle, 1 = tcp_connected, 2 = tls_verified, 3 = joined, 4 = rejected
  var guestPhase: int
  var guestPeerCert: int
  var guestPinnedCert: int
  var guestConnectedToAttacker: bool

  // Attacker knowledge & host state
  var attackerKnowsToken: bool
  var attackerJoined: bool
  var hostAdmittedGuests: int

  action init = all {
    guestPhase' = 0,
    guestPeerCert' = 0,
    guestPinnedCert' = HOST_CERT,
    guestConnectedToAttacker' = false,
    attackerKnowsToken' = false,
    attackerJoined' = false,
    hostAdmittedGuests' = 0,
  }

  // Guest opens TCP connection either directly to the real host or intercepted by MITM.
  action connectDirect = all {
    guestPhase == 0,
    guestPhase' = 1,
    guestPeerCert' = HOST_CERT,
    guestPinnedCert' = guestPinnedCert,
    guestConnectedToAttacker' = false,
    attackerKnowsToken' = attackerKnowsToken,
    attackerJoined' = attackerJoined,
    hostAdmittedGuests' = hostAdmittedGuests,
  }

  action connectMitm = all {
    guestPhase == 0,
    guestPhase' = 1,
    guestPeerCert' = ATTACKER_CERT,
    guestPinnedCert' = guestPinnedCert,
    guestConnectedToAttacker' = true,
    attackerKnowsToken' = attackerKnowsToken,
    attackerJoined' = attackerJoined,
    hostAdmittedGuests' = hostAdmittedGuests,
  }

  // TLS handshake verifies SHA-256 fingerprint pin BEFORE sending Hello/token.
  action verifyTlsPin = all {
    guestPhase == 1,
    if (guestPeerCert == guestPinnedCert) all {
      guestPhase' = 2,
      guestPeerCert' = guestPeerCert,
      guestPinnedCert' = guestPinnedCert,
      guestConnectedToAttacker' = guestConnectedToAttacker,
      attackerKnowsToken' = attackerKnowsToken,
      attackerJoined' = attackerJoined,
      hostAdmittedGuests' = hostAdmittedGuests,
    } else all {
      guestPhase' = 4,
      guestPeerCert' = guestPeerCert,
      guestPinnedCert' = guestPinnedCert,
      guestConnectedToAttacker' = guestConnectedToAttacker,
      attackerKnowsToken' = attackerKnowsToken,
      attackerJoined' = attackerJoined,
      hostAdmittedGuests' = hostAdmittedGuests,
    }
  }

  // Only after TLS pin verification succeeds does guest transmit Hello(VALID_TOKEN).
  action sendHelloAndJoin = all {
    guestPhase == 2,
    guestPhase' = 3,
    guestPeerCert' = guestPeerCert,
    guestPinnedCert' = guestPinnedCert,
    guestConnectedToAttacker' = guestConnectedToAttacker,
    // Passive sniffer sees only TLS ciphertext; only an unverified MITM could read plaintext.
    attackerKnowsToken' = if (guestConnectedToAttacker) true else attackerKnowsToken,
    attackerJoined' = attackerJoined,
    hostAdmittedGuests' = if (not(guestConnectedToAttacker)) hostAdmittedGuests + 1 else hostAdmittedGuests,
  }

  // Attacker tries to join the real host with a guessed token (or stolen token if it learned it).
  action attackerTryJoin = {
    nondet guess = oneOf(Set(0, 7, 99))
    val presented = if (attackerKnowsToken) VALID_TOKEN else guess
    all {
      guestPhase' = guestPhase,
      guestPeerCert' = guestPeerCert,
      guestPinnedCert' = guestPinnedCert,
      guestConnectedToAttacker' = guestConnectedToAttacker,
      attackerKnowsToken' = attackerKnowsToken,
      attackerJoined' = if (presented == VALID_TOKEN) true else attackerJoined,
      hostAdmittedGuests' = hostAdmittedGuests,
    }
  }

  // Guest retries after a rejected MITM attempt.
  action guestRetry = all {
    guestPhase == 4,
    guestPhase' = 0,
    guestPeerCert' = 0,
    guestPinnedCert' = guestPinnedCert,
    guestConnectedToAttacker' = false,
    attackerKnowsToken' = attackerKnowsToken,
    attackerJoined' = attackerJoined,
    hostAdmittedGuests' = hostAdmittedGuests,
  }

  action step = any {
    connectDirect,
    connectMitm,
    verifyTlsPin,
    sendHelloAndJoin,
    attackerTryJoin,
    guestRetry,
  }

  val invTokenNeverLeaked: bool = not(attackerKnowsToken)
  val invAttackerNeverAdmitted: bool = not(attackerJoined)
  val invMitmNeverVerified: bool = not(guestConnectedToAttacker and (guestPhase == 2 or guestPhase == 3))

  val allInvariants: bool = all {
    invTokenNeverLeaked,
    invAttackerNeverAdmitted,
    invMitmNeverVerified,
  }
}
