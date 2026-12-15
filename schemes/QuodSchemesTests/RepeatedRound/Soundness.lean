module

import QuodSchemes.RepeatedRound.Soundness
import QuodLibraryTests.Transport.Spec
import Demonstrandum.Bridge.Assembly
import Demonstrandum.Bridge.Coins
import Demonstrandum.Semantics.Signature
import VCVio.OracleComp.Constructions.SampleableType.Measure
import DemonstrandumTests.Support.KernelRfl
import Demonstrandum.Semantics.Steps

/-! The goal of soundness of the repeated round at a table of the line, and the statement over
the registry of the table's model, which admits the scheme and covers its goal, at every count of
rounds; and the controls of the record. The table is the one of the library's test of the line (the
transport unit alone, one slot of one byte), built here again from the same parts, since that
test publishes none of its declarations.

The bound is not slack: at one round, a player that says the bit `true` has the false claim
accepted exactly where the coin is `true`, which is one half, and the stated error at one round
and no query is one half. At no round the loop decides the claim as it is: it accepts the true
claim and no other.

The law that code the check of totality admits never stops is used at the scheme's hearer and
decision; its control is checked code with a natural subtraction, which the check refuses and
which stops at zero.

The scheme has a goal of soundness and none of completeness, and could not state one: the line
has no prover (the package of the sender is owed), so the scheme generates none, and the
template of completeness gives no game; a goal of completeness, which asks for a game at every
budget, does not hold of it.
-/

namespace QuodSchemesTests.RepeatedRound.Soundness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol
open QuodSchemes.RepeatedRound.Soundness (scheme goal queries goalHolds hearer hearer_checked
  hearer_stopFree hearer_shape hearer_reads)

/- What projection gives is read through its equations and decided by the kernel, as in the
scheme's module; the elaborator does not compute it. -/
attribute [local irreducible] QuodSchemes.RepeatedRound.Soundness.hearerCode
  QuodSchemes.RepeatedRound.Soundness.decisionCode

/-! ## The table of the line -/

abbrev L := QuodLibraryTests.Transport.Spec.wide.interpretation

/-- The vocabulary declares no primitive type, so no primitive coin type. -/
theorem plain (key : Key) : vocabulary.coinType key = false := by
  simp [Vocabulary.coinType, Vocabulary.type?, QuodSchemes.RepeatedRound.vocabulary,
    QuodLibrary.Transport.vocabulary]

def sampling : Sampling L := ⟨fun key declared => absurd declared (by simp [plain])⟩

/-- The coins are drawn by the uniform sampler of every coin type. -/
instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  sampling.uniform type

/-- The table of the line, as the library's test of the line builds it: the hash, one slot of
one byte, is the one random function, and its queries are charged to the class of the scheme's
goal. -/
def table : OracleTable vocabulary ByteArray (Seed 1 1) :=
  lineTable QuodLibraryTests.Transport.Spec.wide sampling (key% "line") queries
    QuodLibraryTests.Transport.Spec.found

theorem installed : table.assembly.valid = true := by decide +kernel

/-- The bias of a slot of one byte is within the ratio one. -/
theorem each : SlotWithin (Fin 1 → Fin 256) (slotCoin L 1) 1 := slotCoin_within L 1 plain

/-- A Boolean claim is written injectively: one byte, zero or one. -/
theorem written : Function.Injective (writeValue L.formats 0 .bool) := by
  intro first second same
  cases first <;> cases second <;> first | rfl | simp [writeValue] at same

/-! ## The goal at the table of the line -/

/-- The goal of soundness of the repeated round, at every count of rounds, at the table whose
hash is one slot of one byte. -/
theorem goalAtTable (count : Nat) :
    GoalStatement table.model (scheme count) ⟨0, Nat.zero_lt_one⟩ := by
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := coins
  exact goalHolds table QuodLibraryTests.Transport.Spec.found rfl installed
    (List.mem_singleton_self _) each written rfl count

/-- The statement over the registry of the table's one model, at a count of rounds where the
scheme is admitted and the model covers its goal. -/
theorem registered (count : Nat) (admitted : (scheme count).admitted vocabulary = true)
    (covered : table.model.covers (scheme count) ⟨0, Nat.zero_lt_one⟩ = true) :
    table.assembly.statement table.assembly.names (scheme count) ⟨0, Nat.zero_lt_one⟩ :=
  (Assembly.statement_iff (show table.assembly.names.units.Nodup from List.nodup_singleton _)).mpr
    ⟨rfl, installed, admitted, covered, goalAtTable count⟩

/-! ## Admission and coverage at every count

The scheme's naturals enter its admission only through the demand of coins of its hearer, which
folds the round's demand over the rounds; the round's demand is defined at every demand before
it, so the loop's is defined at every count, and the line decodes every coin type. Every other
part of the admission, and the coverage of the goal, reads the naturals only through their
number and through the value of the error at them, which the kernel computes at a count that is
a variable. -/

/-- The demand of coins of the round is defined at every naturals and every demand before it. -/
theorem round_demand (given : List Nat) (demand : Demand) :
    (linkedDemand roundLinked given demand).isSome = true := by kernel_rfl

/-- The demand of coins of the protocol is defined at every count: the round's demand, folded
over the rounds. -/
theorem repeated_demand (count : Nat) : (repeatedLinked.demand [count]).isSome = true := by
  have hearer : repeated.hearer =
      .ok [.loop (.parameter 0) [.call 0 [] [0, 1] none roundTranscript]] := rfl
  simp only [ResolvedDescription.demand, repeatedLinked, linkedDemand, hearer, Option.isSome_map,
    Hears.demands, Hears.demandOne, List.drop_zero, List.take_zero]
  have counted : Size.at? [count] [] (Size.parameter 0) = some count := by
    simp [Size.at?, Size.wellScoped_parameter, Size.eval_parameter]
  have child : (linkedDemands [] [(roundLinked, [])])[0]? =
      some fun given demand => linkedDemand roundLinked given demand := by kernel_rfl
  simp only [counted, child, Option.bind_eq_bind, Option.bind, List.mapM_nil]
  have always : ∀ {step : Demand → Nat → Option Demand}, (∀ before round,
      (step before round).isSome = true) → ∀ (rounds : List Nat) (start : Demand),
      (rounds.foldlM step start).isSome = true := by
    intro step each rounds
    induction rounds with
    | nil => intro; rfl
    | cons round rest ih =>
      intro start
      rw [List.foldlM_cons]
      obtain ⟨after, found⟩ := Option.isSome_iff_exists.mp (each start round)
      rw [found]
      exact ih after
  split
  · rename_i none
    revert none
    generalize List.range count = rounds
    intro none
    refine absurd (none ▸ always ?_ rounds { }) (by simp)
    intro before round
    show (((linkedDemand roundLinked [] before).bind some).isSome = true)
    cases found : linkedDemand roundLinked [] before
    · have := round_demand [] before
      rw [found] at this
      cases this
    · rfl
  · rfl

/-- The scheme is admitted at every count. -/
theorem admitted (count : Nat) : (scheme count).admitted vocabulary = true := by
  have staged : ((scheme count).stages.length == 1 || (scheme count).stages.length == 2) =
    true := by kernel_rfl
  have stages : (scheme count).stages.all (CheckedScheme.stageAdmitted vocabulary) = true := by
    kernel_rfl
  have kinds : (scheme count).kindsProvided = true := by kernel_rfl
  have claimed : (scheme count).claimShaped = true := by kernel_rfl
  have setup : (scheme count).setupShaped = true := by kernel_rfl
  have related : (scheme count).relationShaped vocabulary = true := by kernel_rfl
  have checked : ((scheme count).verifier vocabulary).any (·.checked vocabulary) = true := by
    kernel_rfl
  have decoded : (scheme count).coinsDecoded = true := by
    have stage : (scheme count).claimStage = some repeatedLinked := rfl
    obtain ⟨demand, found⟩ := Option.isSome_iff_exists.mp (repeated_demand count)
    simp only [CheckedScheme.coinsDecoded, stage, Option.bind_some]
    rw [show (scheme count).naturals = [count] from rfl, found]
    exact List.all_eq_true.mpr fun _ _ => rfl
  simp only [CheckedScheme.admitted, staged, stages, kinds, decoded, claimed, setup, related,
    checked, Bool.and_self]

/-- The table's model covers the goal at every count. -/
theorem covered (count : Nat) : table.model.covers (scheme count) ⟨0, Nat.zero_lt_one⟩ = true := by
  kernel_rfl

/-- **The statement over the registry** of the table's one model, at every count of rounds. -/
theorem statement (count : Nat) :
    table.assembly.statement table.assembly.names (scheme count) ⟨0, Nat.zero_lt_one⟩ :=
  registered count (admitted count) (covered count)

-- The kernel decides admission and coverage alike at a count: at two rounds.
example : (scheme 2).admitted vocabulary = true ∧
    table.model.covers (scheme 2) ⟨0, Nat.zero_lt_one⟩ = true := by decide +kernel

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

The line has no prover (its deployment's sender is owed), so the scheme generates none; the
direct deployment, which has a prover, admits no verifier whose hearer draws a coin. The
template of completeness (`Demonstrandum.completeness`) runs the generated prover, so at the
scheme it gives no game; a goal of completeness (`GoalStatement` at a goal whose property is
completeness) asks for a game at every budget, so it does not hold of the scheme, and the
scheme states none. -/

/-- The scheme generates no prover. -/
theorem no_prover (count : Nat) : (scheme count).prover vocabulary = none := by
  simp [CheckedScheme.prover, scheme, lineDeployment]

-- Nor does the direct deployment, the one deployment of the tree with a prover, serve: its
-- verifier hears no coin, and the round draws one, so the scheme deployed directly generates no
-- verifier at any count.
example (count : Nat) :
    ({ scheme count with deployment := Deployment.direct } : CheckedScheme).verifier vocabulary =
      none := by
  kernel_rfl

/-- The scheme with a goal of completeness in place of its goal of soundness. -/
def withCompleteness (count : Nat) : CheckedScheme :=
  { scheme count with goals := [{ goal with property := Property.completeness }] }

-- The control: at the scheme, the template of completeness gives no game at any budget, so the
-- goal of completeness does not hold.
example (count : Nat) (budget : Budget) :
    completeness table.model (withCompleteness count) none budget = none := by
  unfold completeness
  rw [show (withCompleteness count).prover vocabulary = none from no_prover count]
  split <;> simp_all

example (count : Nat) :
    ¬ GoalStatement table.model (withCompleteness count) ⟨0, Nat.zero_lt_one⟩ := by
  rintro ⟨template, found, games⟩
  have same : template = completeness := by
    simpa [withCompleteness, property] using found.symm
  obtain ⟨game, made, -⟩ := games fun _ => 0
  subst same
  unfold completeness at made
  rw [show (withCompleteness count).prover vocabulary = none from no_prover count] at made
  split at made <;> simp_all

end QuodSchemesTests.RepeatedRound.Soundness
