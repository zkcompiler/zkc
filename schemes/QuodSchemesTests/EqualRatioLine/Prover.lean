module

import Demonstrandum.Source.Round.Prover
import QuodSchemes.EqualRatioLine.Completeness

/-!
# Equal ratio over the line: the prover of its round

The speaking role of the stage samples a nonce, computes a commitment and says it, is given a
challenge of the field, computes a response and says it. It is the prover of a plain round, at
every width (`exchange_isSpoken`).

**The author's part** over a presented field, at every width: at every nonce and every challenge
the told check holds of the commitment and the response that the description computes
(`exchange_completes`). It is the two equations of the response, and it names no program, node,
view, environment or tape.

**What follows from it by the library**: the bound on the prover that the completeness of the
scheme over the line asks, as the scheme states it (`speaker_passes`, the statement of
`QuodSchemes.EqualRatioLine.speaker_passes`). That the speaking roles of a plain round of the
class are its prover (`Demonstrandum.Source.Round.Prover.OfSpoken`) is a premise here.
-/

namespace QuodSchemesTests.EqualRatioLine.Prover

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.EqualRatioLine
open QuodLibrary.Arithmetic (carrier Presented)

/-! ## The stage as an export -/

/-- The stage is typed jointly at every width: the kernel types its description, and the rest
holds of every vocabulary of the scheme. -/
theorem exchange_typed (width : Nat) : typedTree (vocabulary width) Exchange.linked = true := by
  change ((vocabulary width).holds equal_ratio_line.vocabulary &&
    passed Exchange.description.typed &&
    Exchange.description.fits (vocabulary width) 0 [] [] [(check.linked, [])] [] [] &&
    checkedAll (vocabulary width) false [(check.linked, [])] && true &&
    fillersMakeNoHandle [(check.linked, [])] && true && true) = true
  rw [show passed Exchange.description.typed = true by decide +kernel]
  rfl

/-- The stage as an export, at every width: it is typed, and its verifiers only hear. -/
def exchange (width : Nat) : Exported (vocabulary width) :=
  ⟨Exchange.linked, exchange_typed width, by decide +kernel⟩

theorem exchange_isPlain : Round.isPlain Exchange.linked = true := by decide +kernel

/-- The speaking role says, is given, computes and samples, and nothing else. -/
theorem exchange_isSpoken : Round.isSpoken Exchange.linked = true := by decide +kernel

variable {width : Nat} (checked : (vocabulary width).check = .ok ())
  (F : Type) [Field F] [DecidableEq F] (presented : Presented F)

/-- **What the check means.** -/
theorem check_meaning (g h u v a b c z : F) :
    meaning (interpretation width checked F presented) check.linked []
        [ofClaim g h u v, ofCommit a b, ofField c, ofField z] =
      pure (.bool (decide (z * g = a + c * u) && decide (z * h = b + c * v))) := rfl

/-! ## The author's part -/

/-- **The round completes** at a claim of the ratio `x` and the witness `x`: at every nonce `r`
and every challenge `c`, the told check holds of the commitment `(r * g, r * h)` and the response
`r + c * x` that the description computes. -/
theorem exchange_completes (g h x : F) :
    Round.Completes (interpretation width checked F presented) (exchange width) []
      (claimAt g h (x * g) (x * h)) ((x, ()) : F × Unit) fun _ _ => True := by
  refine .of_steps (by cbv) ?_
  intro (r : F) (c : F)
  exact And.intro (Round.valueOf_of_holds
      (check_meaning checked F presented g h (x * g) (x * h) (r * g) (r * h) c (r + c * x))
      (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by ring), decide_eq_true (by ring)⟩))
    (Exists.intro () (Exists.intro ((), ()) ⟨rfl, rfl, trivial⟩))

/-! ## What follows by the library -/

variable [∀ type, SampleableType (CoinOf (interpretation width checked F presented) type)]

/-- **The prover passes**, as the scheme states it, from the author's part. -/
theorem speaker_passes (owed : Round.Prover.OfSpoken (vocabulary width))
    (answer : QueryImpl (signature (interpretation width checked F presented)) (OptionT ProbComp))
    (g h x : F) (tape : Tape (interpretation width checked F presented)) :
    type_of% (QuodSchemes.EqualRatioLine.speaker_passes checked F presented answer g h x tape) :=
  (owed _ (exchange width) [] rfl exchange_isPlain exchange_isSpoken).accepts rfl exchange_isPlain
    (stagePrograms width).heard (stagePrograms width).decided
    (fun values => decision_keys ▸ ResolvedDescription.roleProgram_only _
      (stagePrograms width).decided [] values)
    (stagePrograms width).spoke ⟨fun _ => ()⟩ (exchange_completes checked F presented g h x)
    answer tape

end QuodSchemesTests.EqualRatioLine.Prover
