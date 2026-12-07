import Zkc.Tests.CoreExec.LineHelpers

/-!
Native rows of the schedule of a draw where the coins are derived: a decoder that gives nothing
on some draws, the bound on the draws of one value and how each role stops at it, a coin of a
composite type and a coin that is units as they are drawn, and a suite whose unit is a natural.
Each row says by the schedule written out (`schnorrDrawsAt`, `scheduleDraws`) which units the
suite squeezes and what the decoders make of them.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-- The proof of a scheme of the fixtures under its lines, with the nonce `5`, and whether the
verifier under its lines accepts it. -/
private def provedAndAccepted (L : Lines deployVocab) (witness statement : Nat) :
    Option (List Nat × Bool) :=
  (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L witness statement).map
    fun proof =>
      (proof, linedVerify deployModel 512 schnorrInputs (fixedNonceSource 0) L statement proof)

/-- How the prover under its lines ends, with the nonce `5`: its proof, or its stop. -/
private def proverEnd (L : Lines deployVocab) (witness statement : Nat) :
    Option (List Nat ⊕ Stop) :=
  (schnorrInputs L.entry.ins witness statement).bind fun ins =>
    match (runProcess deployModel (fixedNonceSource 5) L.prover
        (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512).1 with
    | .ended (.returned out) => (unitsOf deployModel L out.2).map .inl
    | .ended (.stopped why) => some (.inr why)
    | _ => none

/-- **The units that the composite scheme draws**, by the schedule written out: after the
statement, the commitment at the site `12` and the label of the coin `13`, the two bytes of the
pair's reach (one for a scalar, one for an index below two); after the label of the coin `14`,
the two bytes of that coin. -/
private def compositeDraws (session : List Nat) (statement commitment : Nat) :
    List Nat × List Nat :=
  let pair := scheduleDraws (· % 256)
    (scheduleCoin labelBytes
      (scheduleMessage labelBytes (scheduleStart labelBytes session [[statement]]) ⟨[], ⟨12⟩⟩
        [commitment]) ⟨[], ⟨13⟩⟩) 2
  (pair.1, (scheduleDraws (· % 256) (scheduleCoin labelBytes pair.2 ⟨[], ⟨14⟩⟩) 2).1)

/-- The composite scheme's proof from those units: the exponent is the pair's scalar and the two
bytes, each modulo `11`; the proof is the commitment, the response and the pair's Boolean. -/
private def compositeProof (nonce witness : Nat) (draws : List Nat × List Nat) : List Nat :=
  let scalar := draws.1.getD 0 0 % 11
  let flag := draws.1.getD 1 0 % 2
  let exponent := (scalar + draws.2.getD 0 0 % 11 + draws.2.getD 1 0 % 11) % 11
  [powMod 2 nonce 23, (nonce + exponent * witness) % 11, flag]

/-- **The units that the Schnorr scheme draws over the suite whose unit is a natural**, by the
schedule written out: the length of a label is one natural, each byte and the point one; a draw
is the state after `255` is mixed in. -/
private def naturalDraws (session : List Nat) (statement commitment : Nat) : List Nat :=
  (scheduleDraws id
    (scheduleCoin labelNaturals
      (scheduleMessage labelNaturals (scheduleStart labelNaturals session [[statement]])
        ⟨[], ⟨12⟩⟩ [commitment]) ⟨[], ⟨13⟩⟩) 1).1

def runLineDrawsSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  -- A coin whose first unit the decoder rejects and whose second it takes: over the decoder
  -- that rejects a byte from `88` on, with the bound `4`, at the witness `2` and its statement
  -- `4` the suite's squeeze for the coin begins `137`, rejected, then `37`, the challenge
  -- `37 mod 11 = 4`; the prover gives `[9, 5 + 4 · 2]` and the verifier, which reads the same
  -- units, accepts it
  match env.linesOf rejectingBoundDecl with
  | some L =>
      expectEq "draws_first_rejected_second_taken"
        ((sessionOf L).map fun session => schnorrDraws session 4 9 2, provedAndAccepted L 2 4)
        (some [137, 37], some ([9, 2], true))
      expect "draws_first_rejected_row" <| toyRowAt env.admittedSuite rejectingBoundDecl 2 4
  | none => expect "rejecting_bound_resolves" false "rejectingBoundDecl failed to resolve"

  -- The bound: with no declared bound the decoder has one draw. At the witness `5` and its
  -- statement `9` the suite squeezes `93`, which it rejects (a second draw would be `24`, which
  -- it would take): the prover stops `exhausted` at the coin's occurrence under the telling
  -- line's key, and so does the verifier, on any proof, where it draws the coin, after it has
  -- read the commitment.
  match env.linesOf rejectingDecl with
  | some L =>
      expectEq "draws_bound_exhausted_prover"
        ((sessionOf L).map fun session => schnorrDraws session 9 9 2, proverEnd L 5 9)
        (some [93, 24], some (.inr (.declared .exhausted ⟨[.line Lines.tells], ⟨13⟩⟩)))
      expectEq "draws_bound_exhausted_verifier"
        (linedStop L 9 [9, 6], linedStop L 9 [9, 0])
        (some (.declared .exhausted ⟨[.line Lines.tells], ⟨13⟩⟩),
          some (.declared .exhausted ⟨[.line Lines.tells], ⟨13⟩⟩))
  | none => expect "rejecting_resolves" false "rejectingDecl failed to resolve"
  -- The same decoder with the bound `4` declared: the coin's reach is four units, squeezed by
  -- one request. At the witness `10` and its statement `12` they are `95`, `186` and `222`,
  -- rejected, and `2`, taken at the last unit that the bound allows: the challenge `2`, the
  -- response `5 + 2 · 10`
  match env.linesOf rejectingBoundDecl with
  | some L =>
      expectEq "draws_bound_larger_found"
        ((sessionOf L).map fun session => schnorrDraws session 12 9 4, provedAndAccepted L 10 12)
        (some [95, 186, 222, 2], some ([9, 3], true))
  | none => expect "rejecting_bound_resolves" false "rejectingBoundDecl failed to resolve"

  -- A coin of a composite type and a coin of units, end to end: the pair is read as a scalar
  -- and an index below two, one byte each, and the other coin is two bytes; each coin's reach
  -- is two, given by one request to the suite's `squeeze` at `2`; the verifier reads the same
  -- and accepts
  match env.linesOf compositeDecl with
  | some L =>
      expectEq "draws_composite_proof"
        (provedAndAccepted L 7 13,
          (sessionOf L).map fun session => compositeProof 5 7 (compositeDraws session 13 9))
        (some ([9, 1, 0], true), some [9, 1, 0])
      expect "draws_composite_row" <| toyRowAt env.admittedSuite compositeDecl 7 13
      -- The Boolean is the pair's: a proof with the other flag is refused by the verifier's
      -- check of it
      expectEq "draws_composite_other_flag"
        (linedStop L 13 [9, 1, 1]) (some (.declared .reject ⟨[], ⟨34⟩⟩))
  | none => expect "composite_resolves" false "compositeDecl failed to resolve"

  -- A suite whose unit is a natural: its state takes naturals, its unit layout writes a label's
  -- length and each byte as one natural, and its draw is one natural, the scalar modulo `11`
  match env.linesOf naturalSuiteDecl with
  | some L =>
      expectEq "draws_natural_unit"
        (L.derived.map fun d => decide (d.unitTy = .nat), L.unitTy == .fin 256)
        (some true, true)
      expectEq "draws_natural_proof"
        (provedAndAccepted L 7 13,
          (sessionOf L).bind fun session =>
            (naturalDraws session 13 9).head?.map fun unit => schnorrProof 5 7 (unit % 11))
        (some ([9, 5], true), some [9, 5])
      expect "draws_natural_row" <| toyRowAt env.admittedSuite naturalSuiteDecl 7 13
  | none => expect "natural_suite_resolves" false "naturalSuiteDecl failed to resolve"

end Zkc.Core.Tests.CoreExec
