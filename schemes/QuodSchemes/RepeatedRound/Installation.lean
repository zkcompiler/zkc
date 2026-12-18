module

public import QuodSchemes.RepeatedRound.Generated
public import QuodLibrary.Transport.Line
public import Demonstrandum.Bridge.World.Assembly
public import Demonstrandum.Bridge.World.Coverage
public import Demonstrandum.Bridge.Goal.Route

/-!
# A round repeated: the registry at every count and top value

The installation of the assembly, the admission of the scheme at every count of rounds and every
top value of a challenge that a slot holds, and the coverage of its goals at every count and top
value, checked independently of the proof of either goal.

The scheme's naturals enter its admission only through the demand of coins of its hearer, which
folds the round's demand over the rounds. A round hears before it draws, so at every demand
before it, it closes the open block and then draws one coin below the size; at every count, each
block holds one such coin, which the line's capacity of one coin admits. The line's reader
gives a coin below the size from a slot exactly where a slot of one byte reduces to the size
(`supports`): that is the one condition on the top value, stated where it arises, as
`reduces 1 (challengeSize top) = true`. Every other part of the admission, and the coverage of a
goal, reads the naturals only through their number and through the value of the error at them:
each is decided at no natural and holds at every count and top value because it is the same term
there. So both goals are covered at every count and top value, and admission is what refuses a
top value that a slot does not reduce to.

The table of the assembly is the line's table at the library (`table`), whose assembly is the
scheme's: the proofs of the goals are stated at it. The line's unit is installed in it
(`table_installed`), and at every table where it is installed and whose registry reads the
scheme's deployment with the line's reader, the scheme is deployed over the line at every count
and top value (`lineDeployed`): the one record of data that the proofs of both goals start from.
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

/-- The line's unit is installed in the table. -/
theorem table_installed : LineTable table :=
  lineTable_installs table found rfl assembly_valid (List.mem_singleton_self _)

/-- **The repeated round deployed over the line**, at every table where the line's unit is
installed and whose registry reads the scheme's deployment with the line's reader, at every
count of rounds and top value: its stage, its hearer and decision, the Boolean claim and the
witness below the size. -/
theorem lineDeployed (a : OracleTable vocabulary ByteArray (Seed 1 1)) (installed : LineTable a)
    (read : a.assembly.deployments.reader? (lineDeployment purpose 0 1 1) =
      some (lineReader 1 1)) (count top : Nat) :
    LineDeployed a (scheme count top) purpose 0 repeatedLinked hearer decision .bool
      (.bounded (Protocol.challengeSize top)) :=
  ⟨installed, rfl, read, rfl, rfl, rfl, heard count top, decided count top, rfl,
    inputs count top read, hearer_keys, decision_keys⟩

/-! ## Admission at every count and top value -/

/-- A round closes the open block and draws one coin below the size, at its top value and every
demand before it. -/
theorem round_demand (top : Nat) (demand : Demand) :
    linkedDemand roundLinked [top] demand =
      some (demand.close.draw (.bounded (Protocol.challengeSize top))) := rfl

/-- The demand of the protocol at a count and a top value is the round's, folded over the
rounds. -/
theorem repeated_demand (count top : Nat) (start : Demand) :
    linkedDemand repeatedLinked [count, top] start =
      ((List.range count).foldlM (fun before (_ : Nat) =>
        some (before.close.draw (.bounded (Protocol.challengeSize top)))) start).bind some := by
  have passive : repeated.passive = .ok () := by decide +kernel
  have view : repeated.view repeated.signature.verifiers = .ok Loop.verifierView :=
    Loop.repeated_view
  have counted : Size.at? [count, top] [] (Size.parameter 0) = some count := by
    simp [Size.at?, Size.wellScoped_parameter, Size.eval_parameter]
  have sized : ∀ round, [Size.parameter 1].mapM
      (Size.at? [count, top] [round, count - round - 1]) = some [top] := by
    intro round
    simp [Size.at?, Size.wellScoped_parameter, Size.eval_parameter]
  have child : (linkedDemands [] [(roundLinked, [])])[0]? =
      some fun given demand => linkedDemand roundLinked given demand := rfl
  simp only [repeatedLinked, linkedDemand, passive, view, Loop.verifierView, LocalBlock.steps,
    Loop.calls, Local.demands, Local.demand, List.drop_zero, List.take_zero, counted, child,
    sized, Option.bind_eq_bind, Option.bind_some, round_demand]

/-- What the demand of the rounds keeps, at a type of coin: at most one coin in a closed block,
coins of the type only, and at most one coin open. -/
def Kept (type : GroundTy) (demand : Demand) : Prop :=
  demand.widest ≤ 1 ∧ (demand.each = [] ∨ demand.each = [(type, 1)]) ∧
    (demand.current = [] ∨ demand.current = [(type, 1)])

/-- A closed demand has no coin open. -/
theorem close_current (demand : Demand) : demand.close.current = [] := by
  unfold Demand.close
  split
  · assumption
  · rfl

theorem kept_close {type : GroundTy} :
    ∀ {demand : Demand}, Kept type demand → Kept type demand.close
  | ⟨current, each, widest, runs⟩, ⟨within, closed, opened⟩ => by
    dsimp only at within closed opened
    rcases opened with rfl | rfl
    · exact ⟨within, closed, .inl rfl⟩
    · refine ⟨Nat.max_le.mpr ⟨within, Nat.le_refl 1⟩, ?_, .inl rfl⟩
      rcases closed with rfl | rfl
      · exact .inr rfl
      · refine .inr ?_
        show CoinCount.raise type 1 [(type, 1)] = [(type, 1)]
        simp [CoinCount.raise, GroundTy.same_self]

theorem kept_step {type : GroundTy} {demand : Demand} (kept : Kept type demand) :
    Kept type (demand.close.draw type) := by
  obtain ⟨within, closed, -⟩ := kept_close kept
  refine ⟨within, closed, .inr ?_⟩
  show demand.close.current.add type = _
  rw [close_current]
  rfl

theorem kept_rounds {type : GroundTy} (rounds : List Nat) {start : Demand}
    (kept : Kept type start) :
    ∃ last, rounds.foldlM (fun before (_ : Nat) => some (before.close.draw type)) start =
      some last ∧ Kept type last := by
  induction rounds generalizing start with
  | nil => exact ⟨start, rfl, kept⟩
  | cons _ rest ih => exact ih (kept_step kept)

/-- The demand of coins of the protocol at every count and top value: each block holds at most
one coin, below the size. -/
theorem repeated_kept (count top : Nat) :
    ∃ demand, repeatedLinked.demand [count, top] = some demand ∧
      Kept (.bounded (Protocol.challengeSize top)) demand := by
  obtain ⟨last, folded, kept⟩ := kept_rounds (type := .bounded (Protocol.challengeSize top))
    (List.range count) (start := ⟨[], [], 0, 0⟩) ⟨Nat.zero_le _, .inl rfl, .inl rfl⟩
  refine ⟨last.close, ?_, kept_close kept⟩
  rw [ResolvedDescription.demand, repeated_demand, folded]
  rfl

/-- **The line's slot holds a challenge** where a slot of one byte reduces to the size: the size
divides 256 or is at most 16. -/
theorem supports {top : Nat} (fits : reduces 1 (Protocol.challengeSize top) = true) :
    coinReduces 1 (.bounded (Protocol.challengeSize top)) = true := fits

/-- The line permits the coins of the scheme's hearer at every count and every top value that a
slot holds: its widest block fits the capacity of one coin, and its one coin type, below the
size, fits a slot of one byte. -/
theorem permitted (count : Nat) {top : Nat} (fits : reduces 1 (Protocol.challengeSize top) = true) :
    (scheme count top).coinsPermitted assembly.deployments = true := by
  obtain ⟨demand, found, within, closed, -⟩ := repeated_kept count top
  have needs : (scheme count top).needs = some (demand.widest, demand.each.map (·.1)) := by
    simp only [CheckedScheme.needs,
      show (scheme count top).claimStage = some repeatedLinked from rfl,
      show (scheme count top).naturals = [count, top] from rfl, Option.bind_some, found,
      Option.map_some]
  have capacity : (scheme count top).deployment.coins.capacity = some 1 := rfl
  have decodes : assembly.deployments.decodes (scheme count top).deployment
      (.bounded (Protocol.challengeSize top)) = true := supports fits
  rw [CheckedScheme.coinsPermitted, needs]
  dsimp only
  rw [capacity]
  rcases closed with closed | closed <;> simp [closed, decodes, within]

/-- The scheme is admitted at the registry of the assembly's deployments at every count and
every top value that a slot holds. Each part but the coins reads the naturals only through their
number, and is decided at no natural. -/
theorem admitted (count : Nat) {top : Nat} (fits : reduces 1 (Protocol.challengeSize top) = true) :
    (scheme count top).admitted vocabulary assembly.deployments = true := by
  have staged : ((scheme count top).stages.length == 1 ||
      (scheme count top).stages.length == 2) = true := rfl
  have stages : (scheme count top).stages.all (CheckedScheme.stageAdmitted vocabulary) = true :=
    (by decide +kernel : (scheme 0 0).stages.all (CheckedScheme.stageAdmitted vocabulary) = true)
  have kinds : (scheme count top).kindsProvided = true :=
    (by decide +kernel : (scheme 0 0).kindsProvided = true)
  have claimed : (scheme count top).claimShaped = true :=
    (by decide +kernel : (scheme 0 0).claimShaped = true)
  have setup : (scheme count top).setupShaped vocabulary = true := rfl
  have related : (scheme count top).relationShaped vocabulary = true :=
    (by decide +kernel : (scheme 0 0).relationShaped vocabulary = true)
  have checked :
      ((scheme count top).verifier vocabulary assembly.deployments).any (·.checked vocabulary) =
        true := by
    rw [generated count top read]
    decide +kernel
  simp only [CheckedScheme.admitted, staged, stages, kinds, permitted count fits, claimed, setup,
    related, checked, Bool.and_self]

/-! ## Coverage at every count and top value -/

/-- The generated verifier, which is the same at every count and top value. -/
@[expose] def verifierCode : Resolved :=
  lineEntry purpose 0 1 1 hearer decision 2
    [repeated.signature.claim, repeated.signature.transcript, repeated.signature.output] []

/-- The model runs the generated verifier at every count and top value. -/
theorem verifier_runs (count top : Nat) : model.runsCode false [count, top] verifierCode = true :=
  (by decide +kernel : model.runsCode false [0, 0] verifierCode = true)

/-- The model runs the relation at every count and top value. -/
theorem relation_runs (count top : Nat) : model.runsCode true [count, top] relationR = true :=
  (by decide +kernel : model.runsCode true [0, 0] relationR = true)

/-- The error of the goal of soundness has a value at every count and top value, counting the
model's class of the queries of the hash: the size is positive by its form. -/
theorem error_covered (count top : Nat) :
    Model.coversError [count, top]
      (model.classes.map (·.1) ++ (soundness (vocabulary := vocabulary)).ownClasses) 0
      goal.error = true := by
  simp only [goal, sizeExpression, Model.coversError, Bool.and_eq_true]
  exact ⟨⟨by decide +kernel, by simp [ratioTerms, NatExpr.eval?]⟩,
    by simp [ratioTerms, NatExpr.eval?]⟩

/-- The model covers the goal of soundness at every count and top value. -/
theorem covered_sound (count top : Nat) :
    model.covers assembly.deployments (scheme count top) ⟨0, Nat.zero_lt_two⟩ = true := by
  rw [model.covers_prepared (scheme := scheme count top) (position := ⟨0, Nat.zero_lt_two⟩)
    (template := soundness)
    (by simp [scheme, goal, property, Property.completeness, Property.soundness])
    (soundness_prepared (scheme count top) (generated count top read) rfl
      (inputs count top read))]
  simp only [soundness, Convention.code, Option.toList_none, List.map_nil, List.append_nil,
    List.all_cons, List.all_nil, Bool.and_true]
  rw [show (scheme count top).naturals = [count, top] from rfl,
    show (scheme count top).relation = relationR from rfl,
    show lineEntry purpose 0 1 1 hearer decision 2 [repeated.signature.claim,
      repeated.signature.transcript, repeated.signature.output] [] = verifierCode from rfl,
    verifier_runs, relation_runs,
    show (scheme count top).goals[(⟨0, Nat.zero_lt_two⟩ :
      Fin (scheme count top).goals.length)] = goal from rfl]
  simp only [show goal.reductions = [] from rfl, List.all_nil, List.length_nil, Bool.true_and]
  exact error_covered count top

/-- The generated prover, which is the same at every count and top value. -/
@[expose] def proverCode : Resolved :=
  senderInstance root 0 1 1 speaker 2 2 [.bool, challenge 1, speaker.signature.result] []

/-- The model runs the generated prover at every count and top value. -/
theorem prover_runs (count top : Nat) : model.runsCode false [count, top] proverCode = true :=
  (by decide +kernel : model.runsCode false [0, 0] proverCode = true)

/-- The error of the goal of completeness has a value at every count and every top value. -/
theorem complete_covered (count top : Nat) :
    Model.coversError [count, top]
      (model.classes.map (·.1) ++ (completeness (vocabulary := vocabulary)).ownClasses) 0
      complete.error = true := by
  simp [complete, Model.coversError, ratioTerms, NatExpr.eval?]

/-- The model covers the goal of completeness at every count and every top value: the calling
convention of the prover holds, and the model runs the prover. -/
theorem covered_complete (count top : Nat) :
    model.covers assembly.deployments (scheme count top) ⟨1, Nat.one_lt_two⟩ = true := by
  have offline : (scheme count top).deployment.coins ≠ .channel := nofun
  rw [model.covers_prepared (scheme := scheme count top) (position := ⟨1, Nat.one_lt_two⟩)
    (template := completeness) (by simp [scheme, complete, property, Property.completeness])
    (completeness_prepared (scheme count top) (generated count top read) (proved count top read)
      rfl offline (proverInputs count top read))]
  simp only [completeness, Convention.code, Option.toList_none, List.map_nil, List.cons_append,
    List.nil_append, List.all_cons, List.all_nil, Bool.and_true]
  rw [show (scheme count top).naturals = [count, top] from rfl,
    show (scheme count top).relation = relationR from rfl,
    show lineEntry purpose 0 1 1 hearer decision 2 [repeated.signature.claim,
      repeated.signature.transcript, repeated.signature.output] [] = verifierCode from rfl,
    show senderInstance root 0 1 1 speaker 2 2 [.bool, challenge 1, speaker.signature.result] [] =
      proverCode from rfl,
    verifier_runs, relation_runs, prover_runs,
    show (scheme count top).goals[(⟨1, Nat.one_lt_two⟩ :
      Fin (scheme count top).goals.length)] = complete from rfl]
  simp only [show complete.reductions = [] from rfl, List.all_nil, List.length_nil, Bool.true_and]
  exact complete_covered count top

/-! ## The statement -/

theorem statement_iff (candidate : ModelRequest) (count : Nat) {top : Nat}
    (fits : reduces 1 (Protocol.challengeSize top) = true)
    (position : Fin (scheme count top).goals.length) :
    statement candidate count top position ↔
      candidate = request ∧
        model.covers assembly.deployments (scheme count top) position = true ∧
        GoalStatement assembly.deployments model (scheme count top) position := by
  unfold statement
  rw [Assembly.statement_iff distinct, names, assembly_valid, show assembly.model = model from rfl,
    admitted count fits]
  simp

end

end QuodSchemes.RepeatedRound
