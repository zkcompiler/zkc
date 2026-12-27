module

import Demonstrandum.Source.Round.Prover
import QuodSchemes.RepeatedRound.Speaks

/-!
# A round repeated: the prover of its round

The speaking role of a round says the value that it knows and is given a challenge; then everyone
computes the check and the output. It is the prover of a plain round (`round_isSpoken`), and it
samples nothing (`round_unsampled`).

**The author's part**, at every top value: at a true claim, whatever the challenge, the check
gives a true output claim (`round_completes`). It is the meaning of the check at a true claim
(`passes_true`), and it names no program, node, view, environment or tape.

**What follows from it by the library**: the bound on a round's prover that the loop of the
protocol's prover takes, as the scheme states it (`round_speaks`, the statement of
`QuodSchemes.RepeatedRound.Speaks.round_speaks`). That the speaking roles of a plain round of the
class are its prover (`Demonstrandum.Source.Round.Prover.OfSpoken`) is a premise here.
-/

namespace QuodSchemesTests.RepeatedRound.Prover

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol

variable {I : Interpretation vocabulary}

/-- The speaking role says and is given, and computes with everyone. -/
theorem round_isSpoken : Round.isSpoken Round.linked = true := by decide +kernel

/-- The speaking role samples nothing. -/
theorem round_unsampled : Round.samples Round.linked = false := by decide +kernel

/-! ## The author's part -/

/-- **The round completes** at a true claim and every value known: whatever the challenge, the
check gives a true output claim. -/
theorem round_completes (top : Nat) (known : El I.carrier (.bounded (challengeSize top))) :
    Round.Completes I roundExport [top] true (known, ()) fun output _ => output = true := by
  refine .of_steps (by cbv) ?_
  intro drawn
  exact Exists.intro (.bool true) (And.intro (Round.valueOf_of_pure (passes_true top _ _))
    (Exists.intro true (Exists.intro ((), ()) ⟨rfl, rfl, rfl⟩)))

/-! ## What follows by the library -/

variable [∀ type, SampleableType (CoinOf I type)]

/-- **A round's prover passes the round at a true claim**, as the scheme states it, from the
author's part. -/
theorem round_speaks (owed : Round.Prover.OfSpoken vocabulary)
    (answer : QueryImpl (signature I) (OptionT ProbComp)) (answers : QueryImpl (Asks I) Id)
    (top : Nat) (known : El I.carrier (.bounded (challengeSize top))) :
    type_of% (QuodSchemes.RepeatedRound.Speaks.round_speaks (I := I) answer answers top known) := by
  refine ((owed I roundExport [top] rfl round_isPlain round_isSpoken).called rfl round_isPlain
    round_unsampled answers (round_completes top known) [0, 1] rfl answer).mono ?_ le_rfl
  rintro path packet mine reached ⟨output, results, rfl, rfl, out, accepted⟩
  exact ⟨rfl, out, accepted⟩

end QuodSchemesTests.RepeatedRound.Prover
