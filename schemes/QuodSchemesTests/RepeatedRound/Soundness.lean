module

import QuodSchemes.RepeatedRound.Soundness
import QuodLibraryTests.Transport.Table
import Demonstrandum.Bridge.Assembly
import Demonstrandum.Bridge.Goal
import Demonstrandum.Bridge.Coins
import Demonstrandum.Semantics.Signature
import VCVio.OracleComp.Constructions.SampleableType.Measure
import DemonstrandumTests.Support.KernelRfl
import Demonstrandum.Semantics.Steps

/-! The goal of soundness of the repeated round at a table of the line, and the statement over
the registry of the table's model, which admits the scheme at the registry of deployments of the
table's assembly and covers its goal, at every count of rounds; and the controls of the record.
The table is the one of the tests of schemes deployed over the line
(`QuodLibraryTests.Transport.Table`: the transport unit alone, one slot of one byte). The
admission asks that the widest block of coins of the hearer fits the line's capacity of one coin,
at every count: a round hears before it draws, so each block holds the one coin of a round.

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

open QuodLibraryTests.Transport.Table (L table installed each written)

/-- The queries of the table's hash are charged to the class of the scheme's goal. -/
theorem charged : table.charge = queries := rfl

/-- The registry of deployments of the table's assembly is the line's. -/
example : table.assembly.deployments = lineDeployments := rfl

/-! ## The goal at the table of the line -/

/-- The goal of soundness of the repeated round, at every count of rounds, at the table whose
hash is one slot of one byte. -/
theorem goalAtTable (count : Nat) :
    GoalStatement table.assembly.deployments table.model (scheme count) ⟨0, Nat.zero_lt_one⟩ := by
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) :=
    QuodLibraryTests.Transport.Table.coins
  exact goalHolds table QuodLibraryTests.Transport.Spec.found rfl installed
    (List.mem_singleton_self _) each written charged count

/-- The statement over the registry of the table's one model, at a count of rounds where the
scheme is admitted and the model covers its goal. -/
theorem registered (count : Nat)
    (admitted : (scheme count).admitted vocabulary table.assembly.deployments = true)
    (covered : table.model.covers table.assembly.deployments (scheme count) ⟨0, Nat.zero_lt_one⟩ =
      true) :
    table.assembly.statement table.assembly.names (scheme count) ⟨0, Nat.zero_lt_one⟩ :=
  (Assembly.statement_iff (show table.assembly.names.units.Nodup from List.nodup_singleton _)).mpr
    ⟨rfl, installed, admitted, covered, goalAtTable count⟩

/-! ## Admission and coverage at every count

The scheme's naturals enter its admission only through the demand of coins of its hearer, which
folds the round's demand over the rounds. A round hears before it draws, so at every demand
before it, it closes the open block and then draws one Boolean coin; at every count, each block
holds one Boolean coin, which the line's capacity of one coin admits and its slot of one byte
decodes. Every other part of the admission, and the coverage of the goal, reads the naturals only
through their number and through the value of the error at them, which the kernel computes at a
count that is a variable. -/

/-- A round closes the open block and draws one Boolean coin, at every naturals and every demand
before it. -/
theorem round_demand (given : List Nat) (demand : Demand) :
    linkedDemand roundLinked given demand = some (demand.close.draw .bool) := by kernel_rfl

/-- The demand of the protocol at a count is the round's, folded over the rounds. -/
theorem repeated_demand (count : Nat) (start : Demand) :
    linkedDemand repeatedLinked [count] start =
      ((List.range count).foldlM (fun before (_ : Nat) => some (before.close.draw .bool))
        start).bind some := by
  have hearer : repeated.hearer =
      .ok [.loop (.parameter 0) [.call 0 [] [0, 1] none roundTranscript]] := rfl
  have counted : Size.at? [count] [] (Size.parameter 0) = some count := by
    simp [Size.at?, Size.wellScoped_parameter, Size.eval_parameter]
  have child : (linkedDemands [] [(roundLinked, [])])[0]? =
      some fun given demand => linkedDemand roundLinked given demand := by kernel_rfl
  simp only [repeatedLinked, linkedDemand, hearer, Hears.demands, Hears.demandOne, List.drop_zero,
    List.take_zero, counted, child, Option.bind_eq_bind, List.mapM_nil, Option.pure_def,
    Option.bind_some, round_demand]

/-- What the demand of the rounds keeps: at most one coin in a closed block, Boolean coins only,
and at most one Boolean coin open. -/
def Kept (demand : Demand) : Prop :=
  demand.widest ≤ 1 ∧ (demand.each = [] ∨ demand.each = [(.bool, 1)]) ∧
    (demand.current = [] ∨ demand.current = [(.bool, 1)])

/-- A closed demand has no coin open. -/
theorem close_current (demand : Demand) : demand.close.current = [] := by
  unfold Demand.close
  split
  · assumption
  · rfl

theorem kept_close : ∀ {demand : Demand}, Kept demand → Kept demand.close
  | ⟨current, each, widest, runs⟩, ⟨within, closed, opened⟩ => by
    dsimp only at within closed opened
    rcases opened with rfl | rfl
    · exact ⟨within, closed, .inl rfl⟩
    · refine ⟨Nat.max_le.mpr ⟨within, Nat.le_refl 1⟩, ?_, .inl rfl⟩
      rcases closed with rfl | rfl
      · exact .inr rfl
      · exact .inr rfl

theorem kept_step {demand : Demand} (kept : Kept demand) : Kept (demand.close.draw .bool) := by
  obtain ⟨within, closed, -⟩ := kept_close kept
  refine ⟨within, closed, .inr ?_⟩
  show demand.close.current.add .bool = _
  rw [close_current]
  rfl

theorem kept_rounds (rounds : List Nat) {start : Demand} (kept : Kept start) :
    ∃ last, rounds.foldlM (fun before (_ : Nat) => some (before.close.draw .bool)) start =
      some last ∧ Kept last := by
  induction rounds generalizing start with
  | nil => exact ⟨start, rfl, kept⟩
  | cons _ rest ih => exact ih (kept_step kept)

/-- The demand of coins of the protocol at every count: each block holds at most one coin, a
Boolean. -/
theorem repeated_kept (count : Nat) :
    ∃ demand, repeatedLinked.demand [count] = some demand ∧ Kept demand := by
  obtain ⟨last, folded, kept⟩ := kept_rounds (List.range count) (start := ⟨[], [], 0, 0⟩)
    ⟨Nat.zero_le _, .inl rfl, .inl rfl⟩
  refine ⟨last.close, ?_, kept_close kept⟩
  rw [ResolvedDescription.demand, repeated_demand, folded]
  rfl

/-- The line permits the coins of the scheme's hearer at every count: its widest block fits the
capacity of one coin, and its one coin type, the Boolean, fits a slot of one byte. -/
theorem permitted (count : Nat) : (scheme count).coinsPermitted lineDeployments = true := by
  obtain ⟨demand, found, within, closed, -⟩ := repeated_kept count
  have needs : (scheme count).needs = some (demand.widest, demand.each.map (·.1)) := by
    simp only [CheckedScheme.needs, show (scheme count).claimStage = some repeatedLinked from rfl,
      show (scheme count).naturals = [count] from rfl, Option.bind_some, found, Option.map_some]
  have capacity : (scheme count).deployment.coins.capacity = some 1 := rfl
  have decodes : lineDeployments.decodes (scheme count).deployment .bool = true := by kernel_rfl
  rw [CheckedScheme.coinsPermitted, needs]
  dsimp only
  rw [capacity]
  rcases closed with closed | closed <;> simp [closed, decodes, within]

/-- The scheme is admitted at the registry of the line's deployments at every count. -/
theorem admitted (count : Nat) : (scheme count).admitted vocabulary lineDeployments = true := by
  have staged : ((scheme count).stages.length == 1 || (scheme count).stages.length == 2) =
    true := by kernel_rfl
  have stages : (scheme count).stages.all (CheckedScheme.stageAdmitted vocabulary) = true := by
    kernel_rfl
  have kinds : (scheme count).kindsProvided = true := by kernel_rfl
  have claimed : (scheme count).claimShaped = true := by kernel_rfl
  have setup : (scheme count).setupShaped = true := by kernel_rfl
  have related : (scheme count).relationShaped vocabulary = true := by kernel_rfl
  have checked :
      ((scheme count).verifier vocabulary lineDeployments).any (·.checked vocabulary) = true := by
    kernel_rfl
  simp only [CheckedScheme.admitted, staged, stages, kinds, permitted count, claimed, setup,
    related, checked, Bool.and_self]

/-- The table's model covers the goal at every count. -/
theorem covered (count : Nat) :
    table.model.covers lineDeployments (scheme count) ⟨0, Nat.zero_lt_one⟩ = true := by
  kernel_rfl

/-- **The statement over the registry** of the table's one model, at every count of rounds. -/
theorem statement (count : Nat) :
    table.assembly.statement table.assembly.names (scheme count) ⟨0, Nat.zero_lt_one⟩ :=
  registered count (admitted count) (covered count)

-- The kernel decides admission and coverage alike at a count: at two rounds.
example : (scheme 2).admitted vocabulary lineDeployments = true ∧
    table.model.covers lineDeployments (scheme 2) ⟨0, Nat.zero_lt_one⟩ = true := by
  decide +kernel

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
reader of the transcript, which has a prover, admits no hearer that draws a coin. The
template of completeness (`Demonstrandum.completeness`) runs the generated prover, so at the
scheme it gives no game; a goal of completeness (`GoalStatement` at a goal whose property is
completeness) asks for a game at every budget, so it does not hold of the scheme, and the
scheme states none. -/

/-- The scheme generates no prover. -/
theorem no_prover (count : Nat) : (scheme count).prover vocabulary lineDeployments = none := by
  kernel_rfl

-- Nor does the deployment with no coin serve: the reader of the transcript admits no hearer that
-- draws a coin, and the round draws one, so the scheme deployed with no coin generates no
-- verifier at any count.
example (count : Nat) :
    ({ scheme count with deployment := Deployment.direct } : CheckedScheme).verifier vocabulary
      .transcriptAndChannel = none := by
  kernel_rfl

/-- The scheme with a goal of completeness in place of its goal of soundness. -/
def withCompleteness (count : Nat) : CheckedScheme :=
  { scheme count with goals := [{ goal with property := Property.completeness }] }

-- The control: at the scheme, the template of completeness gives no game at any budget, so the
-- goal of completeness does not hold.
theorem noGame (count : Nat) (budget : Budget) :
    completeness lineDeployments table.model (withCompleteness count) none budget = none := by
  have unproved : (withCompleteness count).prover vocabulary lineDeployments = none :=
    no_prover count
  exact completeness_of_refused table.model (withCompleteness count)
    (by simp [CheckedScheme.proverInputs, unproved])
    (by simp [CheckedScheme.channelInputs, unproved]) none budget

example (count : Nat) :
    ¬ GoalStatement lineDeployments table.model (withCompleteness count) ⟨0, Nat.zero_lt_one⟩ := by
  rintro ⟨template, found, games⟩
  have same : template = completeness := by
    simpa [withCompleteness, property] using found.symm
  obtain ⟨game, made, -⟩ := games fun _ => 0
  subst same
  nomatch (noGame count fun _ => 0).symm.trans made

end QuodSchemesTests.RepeatedRound.Soundness
