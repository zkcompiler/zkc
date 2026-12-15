module

public import QuodSchemes.RepeatedRound.Generated
public import QuodLibrary.Transport.Line
public import Demonstrandum.Bridge.Assembly

/-!
# A round repeated: the registry at every count

The installation of the assembly, the admission of the scheme and the coverage of its goals,
checked at every count of rounds independently of the proof of either goal.

The scheme's naturals enter its admission only through the demand of coins of its hearer, which
folds the round's demand over the rounds. A round hears before it draws, so at every demand
before it, it closes the open block and then draws one Boolean coin; at every count, each block
holds one Boolean coin, which the line's capacity of one coin admits and its slot of one byte
decodes. Every other part of the admission, and the coverage of a goal, reads the naturals only
through their number and through the value of the error at them: each is decided at no round and
holds at every count because it is the same term there.

The table of the assembly is the line's table at the library (`table`), whose assembly is the
scheme's: the proofs of the goals are stated at it.
-/

namespace QuodSchemes.RepeatedRound

open Demonstrandum Quod.Datum QuodLibrary.Transport
open QuodSchemes.RepeatedRound.Generated

public section

/-! ## The assembly -/

theorem names : assembly.names = request := rfl

theorem assembly_valid : assembly.valid = true := by decide +kernel

/-- The assembly's names name no unit twice. -/
theorem distinct : assembly.names.units.Nodup := by
  rw [names]
  decide

/-- The registry of deployments of the assembly reads the scheme's deployment with the reader of
the line that the transport unit supplies. -/
theorem read : assembly.deployments.reader? (lineDeployment purpose 0 1 1) =
    some (lineReader 1 1) := rfl

/-- The table of the line at the library, the hash of the line its one random function. -/
@[expose] def table : OracleTable vocabulary ByteArray (Seed 1 1) :=
  lineTable library sampling lineService queries found

/-- The table's assembly is the scheme's. -/
theorem table_assembly : table.assembly = assembly := rfl

/-! ## Admission at every count -/

/-- A round closes the open block and draws one Boolean coin, at every naturals and every demand
before it. -/
theorem round_demand (given : List Nat) (demand : Demand) :
    linkedDemand roundLinked given demand = some (demand.close.draw .bool) := rfl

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
      some fun given demand => linkedDemand roundLinked given demand := rfl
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
theorem permitted (count : Nat) : (scheme count).coinsPermitted assembly.deployments = true := by
  obtain ⟨demand, found, within, closed, -⟩ := repeated_kept count
  have needs : (scheme count).needs = some (demand.widest, demand.each.map (·.1)) := by
    simp only [CheckedScheme.needs, show (scheme count).claimStage = some repeatedLinked from rfl,
      show (scheme count).naturals = [count] from rfl, Option.bind_some, found, Option.map_some]
  have capacity : (scheme count).deployment.coins.capacity = some 1 := rfl
  have decodes : assembly.deployments.decodes (scheme count).deployment .bool = true := rfl
  rw [CheckedScheme.coinsPermitted, needs]
  dsimp only
  rw [capacity]
  rcases closed with closed | closed <;> simp [closed, decodes, within]

/-- The scheme is admitted at the registry of the assembly's deployments at every count. Each
part but the coins reads the naturals only through their number, and is decided at no round. -/
theorem admitted (count : Nat) : (scheme count).admitted vocabulary assembly.deployments = true := by
  have staged : ((scheme count).stages.length == 1 || (scheme count).stages.length == 2) =
      true := rfl
  have stages : (scheme count).stages.all (CheckedScheme.stageAdmitted vocabulary) = true :=
    (by decide +kernel : (scheme 0).stages.all (CheckedScheme.stageAdmitted vocabulary) = true)
  have kinds : (scheme count).kindsProvided = true :=
    (by decide +kernel : (scheme 0).kindsProvided = true)
  have claimed : (scheme count).claimShaped = true :=
    (by decide +kernel : (scheme 0).claimShaped = true)
  have setup : (scheme count).setupShaped = true := rfl
  have related : (scheme count).relationShaped vocabulary = true :=
    (by decide +kernel : (scheme 0).relationShaped vocabulary = true)
  have checked :
      ((scheme count).verifier vocabulary assembly.deployments).any (·.checked vocabulary) =
        true := by
    rw [generated count read]
    decide +kernel
  simp only [CheckedScheme.admitted, staged, stages, kinds, permitted count, claimed, setup,
    related, checked, Bool.and_self]

/-! ## Coverage at every count -/

/-- The generated verifier, which is the same at every count. -/
@[expose] def verifierCode : Resolved :=
  lineEntry purpose 0 1 1 hearer decision 1
    [repeated.signature.claim, repeated.signature.transcript, repeated.signature.output] []

/-- The model runs the generated verifier at every count. -/
theorem verifier_runs (count : Nat) : model.runsCode false [count] verifierCode = true :=
  (by decide +kernel : model.runsCode false [0] verifierCode = true)

/-- The model runs the relation at every count. -/
theorem relation_runs (count : Nat) : model.runsCode true [count] relationR = true :=
  (by decide +kernel : model.runsCode true [0] relationR = true)

/-- The error of the goal of soundness has a value at every count, counting the model's class
of the queries of the hash. -/
theorem error_covered (count : Nat) :
    Model.coversError [count] (model.classes.map (·.1) ++ ownClasses Property.soundness) 0
      goal.error = true := by
  simp only [goal, Model.coversError, Bool.and_eq_true]
  exact ⟨⟨by decide +kernel, by simp [ratioTerms, NatExpr.eval?]⟩,
    by simp [ratioTerms, NatExpr.eval?]⟩

/-- The model covers the goal of soundness at every count. -/
theorem covered_sound (count : Nat) :
    model.covers assembly.deployments (scheme count) ⟨0, Nat.zero_lt_two⟩ = true := by
  unfold Model.covers
  rw [generated count read, inputs count read,
    show (scheme count).goals[(⟨0, Nat.zero_lt_two⟩ : Fin (scheme count).goals.length)] = goal
      from rfl,
    show (scheme count).keys vocabulary = none from rfl,
    show (scheme count).naturals = [count] from rfl,
    show (scheme count).relation = relationR from rfl,
    show lineEntry purpose 0 1 1 hearer decision 1 [repeated.signature.claim,
      repeated.signature.transcript, repeated.signature.output] [] = verifierCode from rfl]
  have unforged : (goal.property != Property.unforgeability) = true := by decide
  have uncompleted : (goal.property != Property.completeness) = true := by decide
  have unknown : (goal.property != Property.knowledge) = true := by decide
  have templated : templated.contains goal.property = true := by decide
  simp only [unforged, uncompleted, unknown, templated, Bool.true_or, Bool.true_and,
    Option.any_some, verifier_runs, relation_runs, Option.all_none, Option.isSome_some,
    show goal.reductions = [] from rfl, show goal.construction = none from rfl,
    List.all_nil, List.length_nil, Bool.and_true]
  exact error_covered count

/-- The generated prover, which is the same at every count. -/
@[expose] def proverCode : Resolved :=
  senderInstance root 0 1 1 speaker 1 2 [.bool, .bool, speaker.signature.result] []

/-- The model runs the generated prover at every count. -/
theorem prover_runs (count : Nat) : model.runsCode false [count] proverCode = true :=
  (by decide +kernel : model.runsCode false [0] proverCode = true)

/-- The model covers the goal of completeness at every count: the calling convention of the
prover holds, and the model runs the prover. -/
theorem covered_complete (count : Nat) :
    model.covers assembly.deployments (scheme count) ⟨1, Nat.one_lt_two⟩ = true := by
  unfold Model.covers
  rw [generated count read, inputs count read, proverInputs count read, proved count read,
    show (scheme count).goals[(⟨1, Nat.one_lt_two⟩ : Fin (scheme count).goals.length)] =
      complete from rfl,
    show (scheme count).keys vocabulary = none from rfl,
    show (scheme count).naturals = [count] from rfl,
    show (scheme count).relation = relationR from rfl,
    show lineEntry purpose 0 1 1 hearer decision 1 [repeated.signature.claim,
      repeated.signature.transcript, repeated.signature.output] [] = verifierCode from rfl,
    show senderInstance root 0 1 1 speaker 1 2 [.bool, .bool, speaker.signature.result] [] =
      proverCode from rfl]
  have unforged : (complete.property != Property.unforgeability) = true := by decide
  have unknown : (complete.property != Property.knowledge) = true := by decide
  have templated : templated.contains complete.property = true := by decide
  simp only [unforged, unknown, templated, Bool.true_or, Bool.true_and, Option.any_some,
    verifier_runs, relation_runs, prover_runs, Option.all_none, Option.isSome_some,
    show complete.reductions = [] from rfl, show complete.construction = none from rfl,
    List.all_nil, List.length_nil, Bool.and_true, Bool.or_true]
  simp [complete, Model.coversError, ratioTerms, NatExpr.eval?]

/-! ## The statement -/

theorem statement_iff (candidate : ModelRequest) (count : Nat)
    (position : Fin (scheme count).goals.length) :
    statement candidate count position ↔
      candidate = request ∧
        model.covers assembly.deployments (scheme count) position = true ∧
        GoalStatement assembly.deployments model (scheme count) position := by
  unfold statement
  rw [Assembly.statement_iff distinct, names, assembly_valid, show assembly.model = model from rfl,
    admitted]
  simp

end

end QuodSchemes.RepeatedRound
