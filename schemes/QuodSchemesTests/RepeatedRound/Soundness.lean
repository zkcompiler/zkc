module

import QuodSchemes.RepeatedRound.Soundness
import Demonstrandum.Bridge.Assembly
import Demonstrandum.Bridge.Goal
import Demonstrandum.Bridge.Coins
import Demonstrandum.Semantics.Signature
import VCVio.OracleComp.Constructions.SampleableType.Measure
import Demonstrandum.Semantics.Steps
import DemonstrandumTests.Support.KernelRfl

/-! The controls of the repeated round. The statement of its goal of soundness at its assembly,
at every count of rounds, is the scheme's (`QuodSchemes.RepeatedRound.Soundness.sound_holds`),
and the admission and the coverage at every count are its installation's
(`QuodSchemes.RepeatedRound.Installation`); here the kernel decides them at a count that is a
number, as the installation's proofs at a variable count say.

The bound is not slack: at one round, a player that says the bit `true` has the false claim
accepted exactly where the coin is `true`, which is one half, and the stated error at one round
and no query is one half. At no round the loop decides the claim as it is: it accepts the true
claim and no other.

The law that code the check of totality admits never stops is used at the scheme's hearer and
decision; its control is checked code with a natural subtraction, which the check refuses and
which stops at zero.
-/

namespace QuodSchemesTests.RepeatedRound.Soundness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol
open QuodSchemes.RepeatedRound.Generated (hearer hearer_checked hearer_stopFree hearer_shape
  hearer_reads)

/- What projection gives is read through its equations and decided by the kernel, as in the
scheme's modules; the elaborator does not compute it. -/
attribute [local irreducible] QuodSchemes.RepeatedRound.Generated.hearerCode
  QuodSchemes.RepeatedRound.Generated.decisionCode

/-- The interpretation of the scheme's assembly. -/
abbrev L := model.interpretation

/-- The coins are drawn by the uniform sampler of every coin type. -/
instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  sampling.uniform type

-- The statement at every count, and the kernel's decision of admission and coverage at two
-- rounds.
example (count : Nat) : statement request count ⟨0, Nat.zero_lt_two⟩ :=
  Soundness.sound_holds count
example : (scheme 2).admitted vocabulary assembly.deployments = true ∧
    model.covers assembly.deployments (scheme 2) ⟨0, Nat.zero_lt_two⟩ = true := by
  decide +kernel
-- The registry is read off the library: the statement layer's readers and the line's.
example : assembly.deployments = lineDeployments 1 1 := rfl

/-! ## Controls of the record -/

/-- A false claim is made true by a round exactly where the bit said is the coin drawn. -/
theorem false_accepted (said drawn : Bool) :
    answeredBy L noAnswers (linkedDecision L roundLinked [] (.bool false)
      (.tuple [.bool said, .bool drawn])) = some (.bool (said == drawn)) := by
  rw [round_decides, answeredBy_pure, Bool.false_or]

/-- At the bit `true` said, the false claim is made true where the coin is `true`. -/
theorem accepted_iff (drawn : CoinOf L boolCoin) :
    answeredBy L noAnswers (linkedDecision L roundLinked [] (.bool false)
      (.tuple [.bool true, .bool drawn])) = some (.bool true) ↔ drawn = true := by
  refine (iff_of_eq (congrArg (· = some (Val.bool true)) (false_accepted true drawn))).trans ?_
  cases drawn
  · simp
  · exact iff_of_true rfl rfl

/-- A player that says `true` has the false claim accepted by one round with one half: the
error of the round's record is attained. -/
example : Pr{let drawn ← $ᵗ (CoinOf L boolCoin)}[
      answeredBy L noAnswers (linkedDecision L roundLinked [] (.bool false)
        (.tuple [.bool true, .bool drawn])) = some (.bool true)] = 1 / 2 := by
  simp only [accepted_iff]
  exact (SampleableType.prEvent_uniformSample_eq_singleton_natCard
    (α := CoinOf L boolCoin) true).trans
    (by show ((Nat.card Bool : Nat) : ENNReal)⁻¹ = 1 / 2; simp)

/-- At one round, the loop accepts the false claim at the transcript of the bit `true` said
and the coin `true` drawn. -/
example : answeredBy L noAnswers (linkedDecision L repeatedLinked [1] (.bool false)
    (bound 1 (.tuple [.bool true, .bool true], ()))) = some (.tuple []) :=
  (repeated_decides noAnswers 1 _ _).trans rfl

-- The stated error at one round and no query is one half, what the player above wins with.
example : errorAt [1] (fun _ => 0) [] goal.error = some (1 / 2) := by
  simp [goal, errorAt, ratioTerms, NatExpr.eval?]

/-- At no round, the loop decides the claim as it is: the told check of the claim. -/
theorem none_decides (claim : Val L.carrier) :
    answeredBy L noAnswers (linkedDecision L repeatedLinked [0] claim (bound 0 ())) =
      lastChecked claim :=
  (repeated_decides noAnswers 0 claim ()).trans rfl

example : answeredBy L noAnswers (linkedDecision L repeatedLinked [0] (.bool true)
    (bound 0 ())) = some (.tuple []) := none_decides _

example : answeredBy L noAnswers (linkedDecision L repeatedLinked [0] (.bool false)
    (bound 0 ())) = none := none_decides _

/-! ## Code that cannot stop -/

/-- The law of code that cannot stop, at the scheme's hearer at every count. -/
example (count : Nat) (stated : Bool) :
    NeverStops (meaning L hearer [count] [encode L.carrier .bool stated]) :=
  meaning_neverStops L false hearer hearer_checked hearer_stopFree [count] _ hearer_shape.1.symm
    (hearer_reads count stated)

/-- The predecessor of a natural: a subtraction, which has no strict value at zero. -/
def predecessor : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [], .nat, ⟨[], []⟩⟩
  body := .mk [.compute .nat (.natural (.sub (.parameter 0) (.literal 1)))] 0

def predecessorR : Resolved := .mk predecessor 0 [] [] [] []

-- The control: the predecessor is checked, the check of totality refuses it, and at zero it
-- stops.
example : predecessorR.checked vocabulary false = true := by decide +kernel
example : predecessorR.stopFree = false := by decide +kernel

theorem predecessor_stops : meaning L predecessorR [0] [] = exit .stop :=
  exit_bind .stop _

example : ¬ NeverStops (meaning L predecessorR [0] []) := by
  rw [predecessor_stops]
  exact fun never => never rfl

/-! ## Completeness

The line's reader gives the scheme a prover at every count: the sender at the root of its
verifier, around the speaking group's program, checked code that takes a tag, the claim and
the prover's witness, a bit. The scheme's relation takes a witness of the empty tuple, not the
speaking group's bit, so the calling convention of the prover (`CheckedScheme.proverInputs`)
does not hold; the reader of the transcript, which needs no coin source, admits no hearer that
draws a coin. The template of completeness (`Demonstrandum.completeness`) then gives no game,
and a goal of completeness, which asks for a game at every budget, does not hold of the scheme
as it is. -/

-- The sender is generated and checked at two rounds, and takes the claim and a bit.
example : ((scheme 2).prover vocabulary assembly.deployments).any
    (·.checked vocabulary false) = true := by decide +kernel
example : ((scheme 2).prover vocabulary assembly.deployments).map (parametersAt · [2]) =
    some [.bytes, .bool, .bool] := by decide +kernel

/-- The calling convention of the prover does not hold at any count: the relation's witness is
the empty tuple and the speaking group's a bit. -/
theorem unconvened (count : Nat) :
    (scheme count).proverInputs vocabulary assembly.deployments = none := by
  kernel_rfl

-- Nor does the deployment with no coin serve: the reader of the transcript admits no hearer that
-- draws a coin, and the round draws one, so the scheme deployed with no coin generates no
-- verifier at any count.
example (count : Nat) :
    ({ scheme count with deployment := Deployment.direct } : CheckedScheme).verifier vocabulary
      .transcriptAndChannel = none := by
  kernel_rfl

/-- The scheme with its goal of completeness alone. -/
def withCompleteness (count : Nat) : CheckedScheme :=
  { scheme count with goals := [complete] }

-- The control: at the scheme, the template of completeness gives no game at any budget, so the
-- goal of completeness does not hold.
theorem noGame (count : Nat) (budget : Budget) :
    completeness assembly.deployments model (withCompleteness count) none budget = none :=
  completeness_of_refused model (withCompleteness count) (unconvened count)
    (by kernel_rfl) none budget

example (count : Nat) :
    ¬ GoalStatement assembly.deployments model (withCompleteness count) ⟨0, Nat.zero_lt_one⟩ := by
  rintro ⟨template, found, games⟩
  have same : template = completeness := by
    simpa [withCompleteness, complete, property] using found.symm
  obtain ⟨game, made, -⟩ := games fun _ => 0
  subst same
  nomatch (noGame count fun _ => 0).symm.trans made

end QuodSchemesTests.RepeatedRound.Soundness
