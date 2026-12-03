import Zkc.Tests.CoreExec.LineHelpers

/-!
Native rows of the leaves of a layout: a scheme whose message is composed of more than one
leaf, and three controls.

The scheme whose response is a pair (`pairDecl`) holds a message of the type `(scalar, bool)`,
whose format is the scalar's leaf followed by the leaf of the index `fin 2`: its resolution
holds a leaf for every leaf type of what the proof holds, its prover writes the units of the
pair, and its verifier reads them back and accepts; a flag that is not a bit is units that are
no value, which the verifier refuses at the pair's occurrence. The kernel's witnesses of the
same scheme are in `Zkc/Tests/Core/Deployment/LineLeaves.lean`.

The controls: a natural that does not cross stops the prover where the transport writes it
(`refused` at its occurrence), while the largest one that crosses is written and read back;
and a layout whose reader of a scalar says that it took no unit, which is no inverse of its
writer, makes the verifier refuse an honest proof as a whole, for the unit that is left. The
control of a layout that lacks the leaf `fin 2` is a row of `Declaration.resolve`'s refusals
(`LineResolution.lean`).
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

/-- Numbers as the units of a proof, where the layout's unit is a natural. -/
def asNaturals (L : Lines deployVocab) (proof : List Nat) :
    Option (List (deployModel.Val L.unitTy)) :=
  if natural : L.unitTy = .nat then some (cast (by rw [natural]) proof) else none

/-- The units of a proof as numbers, where the layout's unit is a natural. -/
def naturalsOf (L : Lines deployVocab) (proof : List (deployModel.Val L.unitTy)) :
    Option (List Nat) :=
  if natural : L.unitTy = .nat then some (cast (by rw [natural]) proof) else none

/-- How the prover under its lines ends, in the world in which the scheme derives its coins:
the units of its proof, where they are naturals, or its stop. -/
def naturalProverEnd (L : Lines deployVocab) (witness statement : Nat) :
    Option (Except Stop (List Nat)) :=
  (schnorrInputs L.entry.ins witness statement).bind fun ins =>
    match (runProcess deployModel (fixedNonceSource 5) L.prover
        (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512).1 with
    | .ended (.returned out) => (naturalsOf L out.2).map .ok
    | .ended (.stopped why) => some (.error why)
    | _ => none

/-- How the verifier under its lines ends on a proof of naturals: `none` where it returns, its
stop where it stops. -/
def naturalVerifierEnd (L : Lines deployVocab) (statement : Nat) (proof : List Nat) :
    Option (Option Stop) :=
  match schnorrInputs L.entry.ins 0 statement, asNaturals L proof with
  | some ins, some units =>
      match (runProcess deployModel (fixedNonceSource 0) L.verifier
          (L.verifies deployModel .derived (hideAll deployModel L.verifier ins) units) 512).1 with
      | .ended (.returned _) => some none
      | .ended (.stopped why) => some (some why)
      | _ => none
  | _, _ => none

/-- Whether the prover under its lines stops with a stop. -/
def proverStopsWith (L : Lines deployVocab) (why : Stop) : Bool :=
  match naturalProverEnd L 7 13 with
  | some (.error stop) => stop == why
  | _ => false

/-- Whether the prover under its lines gives a proof of naturals that the verifier under its
lines accepts, and which proof. -/
def naturalRoundTrip (L : Lines deployVocab) : Option (List Nat) :=
  match naturalProverEnd L 7 13 with
  | some (.ok proof) => if naturalVerifierEnd L 13 proof == some none then some proof else none
  | _ => none

def runLineLeavesSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  match env.linesOf pairDecl with
  | some L =>
      -- What the proof holds, and a leaf for every leaf type of it: the point, the scalar, and
      -- the index `fin 2` of the pair's flag.
      expect "pair_holds_a_leaf_for_each_leaf_type" <|
        decide ((L.written.map (·.2) : List (Ty DeployType)) = [dPoint, dPair]) &&
        decide (dPair.leafTypes = [dScalar, .fin 2]) &&
        decide ((L.leaves.map (·.1) : List (Ty DeployType)) = [dPoint, dScalar, .fin 2]) &&
        L.written.all fun held => held.2.leafTypes.all fun leaf => (L.leaves.find leaf).isSome
      -- The prover writes the commitment, the response and the flag; the verifier reads them
      -- back and accepts. By the schedule written out the challenge is `3`, the response
      -- `5 + 3 · 7 = 4` and the flag `3 = 4`, false.
      expectEq "pair_proof_of_the_run"
        (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13,
          (scheduledChallenge L ⟨[], ⟨12⟩⟩ ⟨[], ⟨13⟩⟩ 13 9).map fun c =>
            let z := (5 + c * 7) % 11
            [9, z, if c = z then 1 else 0])
        (some [9, 4, 0], some [9, 4, 0])
      expect "pair_verifier_accepts" <|
        linedVerify deployModel 512 schnorrInputs (fixedNonceSource 0) L 13 [9, 4, 0]
      -- The other flag is a value, which the verifier's check refuses; a flag that is not a bit
      -- and a proof without the flag are no value, which the transport refuses at the pair.
      expectEq "pair_other_flag_refused_by_the_check"
        (linedStop L 13 [9, 4, 1]) (some (.declared .reject ⟨[], ⟨28⟩⟩))
      expectEq "pair_flag_not_a_bit_refused_at_the_pair"
        (linedStop L 13 [9, 4, 2]) (some (Lines.rejectAt ⟨[], ⟨18⟩⟩))
      expectEq "pair_without_flag_refused_at_the_pair"
        (linedStop L 13 [9, 4]) (some (Lines.rejectAt ⟨[], ⟨18⟩⟩))
  | none =>
      expect "pair_resolves" false "pairDecl failed to resolve"

  -- A natural that does not cross stops the prover where the transport writes it.
  match env.linesOf unfitNaturalDecl with
  | some L =>
      expect "natural_not_crossing_stops_the_prover" <|
        proverStopsWith L (Lines.unfitAt ⟨[], ⟨15⟩⟩)
  | none =>
      expect "unfit_natural_resolves" false "unfitNaturalDecl failed to resolve"

  -- The largest natural that crosses is written as one unit and read back.
  match env.linesOf fitNaturalDecl with
  | some L =>
      expectEq "natural_crossing_round_trip" (naturalRoundTrip L) (some [2 ^ 64 - 1])
  | none =>
      expect "fit_natural_resolves" false "fitNaturalDecl failed to resolve"

  -- A reader that takes no unit leaves the response's unit after the last read: the verifier
  -- refuses the honest proof as a whole.
  match env.linesOf miscountDecl with
  | some L =>
      match linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13 with
      | some proof =>
          expectEq "miscounting_reader_refuses_an_honest_proof"
            (linedStop L 13 proof) (some Lines.rejectWhole)
      | none =>
          expect "miscount_proves" false "the prover under the miscounting layout gave no proof"
  | none =>
      expect "miscount_resolves" false "miscountDecl failed to resolve"

end Zkc.Core.Tests.CoreExec
