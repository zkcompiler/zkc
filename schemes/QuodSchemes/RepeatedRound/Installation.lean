module

public import QuodSchemes.RepeatedRound.Generated
public import QuodLibrary.Transport.Prover
public import Demonstrandum.Bridge.World.Assembly
public import Demonstrandum.Bridge.World.Coverage
public import Demonstrandum.Bridge.Goal.Route
import QuodSchemes.RepeatedRound.Loop

/-!
# A round repeated: the registry at every count and top value

The installation of the assembly, the admission of the scheme at every count of rounds and every
top value of a challenge that a slot holds, and the coverage of its goals at every count and top
value, checked independently of the proof of either goal.

The scheme's naturals enter its admission only through the demand of coins of its hearer, a tally
of the protocol (`QuodSchemes.RepeatedRound.Loop.demand_tally`): at every count, a run a round of
one coin below the size, which the line's capacity of one coin admits. The line's reader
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
and top value, with its prover (`lineDeployed`, `lineProved`): the records of data that a proof of
each goal starts from.

Every registry that reads the scheme's deployment with the line's reader gives the generated
verifier and prover, with the types that the games write by (`programs`). The registry of the
assembly does (`read`), and admission and coverage read the programs there.
-/

namespace QuodSchemes.RepeatedRound

open Demonstrandum Quod.Datum QuodLibrary.Transport
open QuodSchemes.RepeatedRound.Protocol (challenge challengeSize challengeSize_pos)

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
    LineDeployed a.assembly.deployments a (scheme count top) purpose 0 Repeated.linked hearer
      decision .bool (.bounded (challengeSize top)) where
  table := installed
  bare := rfl
  last := rfl
  counted := rfl
  generated := generated_lineVerifier (scheme count top) rfl read rfl rfl
    (stagePrograms.scheme_decision rfl) (stagePrograms.scheme_hearer rfl)
  heard := stagePrograms.scheme_hearer rfl
  decided := stagePrograms.scheme_decision rfl
  typed := rfl
  gives := rfl
  relation := ⟨rfl, rfl, rfl, rfl⟩
  hears := hearer_keys
  quiet := decision_keys

/-- **The repeated round deployed over the line with its prover**: its speaking group's program, of
the claim and the prover's value below the size, says values and hears coins. -/
theorem lineProved (a : OracleTable vocabulary ByteArray (Seed 1 1)) (installed : LineTable a)
    (read : a.assembly.deployments.reader? (lineDeployment purpose 0 1 1) =
      some (lineReader 1 1)) (count top : Nat) :
    LineProved a.assembly.deployments a (scheme count top) purpose 0 Repeated.linked hearer
      decision speaker .bool (challenge 1) .bool (.bounded (challengeSize top)) where
  toLineDeployed := lineDeployed a installed read count top
  spoke := stagePrograms.scheme_speaker rfl
  made := generated_lineProver (scheme count top) rfl read rfl rfl
    (stagePrograms.scheme_decision rfl) (stagePrograms.scheme_speaker rfl)
  offline := nofun
  shaped := by rw [speaker_signature]
  known := rfl
  valued := by simp [GroundTy.hasValue, challengeSize_pos]
  sends := by rw [speaker_signature]; decide

/-- **The generated verifier and prover** of the scheme, at every count of rounds and every top
value, and at every registry that reads the scheme's deployment with the line's reader: a Boolean
claim, the bytes of a proof, and a natural below the size as the witness. -/
theorem programs (count top : Nat) {deployments : Deployments}
    (read : deployments.reader? (lineDeployment purpose 0 1 1) = some (lineReader 1 1)) :
    (scheme count top).GeneratedProver vocabulary deployments verifierCode proverCode
      ⟨.bool, .bytes, .bounded (challengeSize top)⟩ :=
  (CheckedScheme.GeneratedVerifier.of_types rfl
    (generated_lineVerifier (scheme count top) rfl read rfl rfl (stagePrograms.scheme_decision rfl)
      (stagePrograms.scheme_hearer rfl))
    rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl).prover
    ((generated_lineProver (scheme count top) rfl read rfl rfl (stagePrograms.scheme_decision rfl)
      (stagePrograms.scheme_speaker rfl)).trans proverCode_inHand)
    nofun rfl rfl (decide_eq_true (challengeSize_pos top))

/-! ## Admission at every count and top value -/

/-- The demand of coins of the protocol at every count and top value: a run a round, each of one
coin below the size. -/
theorem repeated_demand (count top : Nat) : Repeated.linked.demand [count, top] =
    some { each := if count = 0 then [] else [(.bounded (challengeSize top), 1)],
           widest := if count = 0 then 0 else 1, runs := count } := by
  rw [ResolvedDescription.demand, ite_eq_left (by decide +kernel), Loop.demand_tally]

/-- **The line's slot holds a challenge** where a slot of one byte reduces to the size: the size
divides 256 or is at most 16. -/
theorem supports {top : Nat} (fits : reduces 1 (challengeSize top) = true) :
    coinReduces (fun _ => none) 1 (.bounded (challengeSize top)) = true := fits

/-- The line permits the coins of the scheme's hearer at every count and every top value that a
slot holds: its widest block fits the capacity of one coin, and its one coin type, below the
size, fits a slot of one byte. -/
theorem permitted (count : Nat) {top : Nat} (fits : reduces 1 (challengeSize top) = true) :
    (scheme count top).coinsPermitted assembly.deployments = true := by
  have needs : (scheme count top).needs = some (if count = 0 then 0 else 1,
      if count = 0 then [] else [.bounded (challengeSize top)]) := by
    simp only [CheckedScheme.needs,
      show (scheme count top).claimStage = some Repeated.linked from rfl,
      show (scheme count top).naturals = [count, top] from rfl, Option.bind_some, repeated_demand,
      Option.map_some]
    split <;> rfl
  have capacity : (scheme count top).deployment.coins.capacity = some 1 := rfl
  have decodes : assembly.deployments.decodes (scheme count top).deployment
      (.bounded (challengeSize top)) = true := supports fits
  rw [CheckedScheme.coinsPermitted, needs]
  dsimp only
  rw [capacity]
  split <;> simp [decodes]

/-- The scheme is admitted at the registry of the assembly's deployments at every count and
every top value that a slot holds. Each part but the coins reads the naturals only through their
number, and is decided at no natural. -/
theorem admitted (count : Nat) {top : Nat} (fits : reduces 1 (challengeSize top) = true) :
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
      ((scheme count top).verifier vocabulary assembly.deployments).any
        (CheckedScheme.programAdmitted vocabulary) = true := by
    rw [(programs count top read).generated]
    decide +kernel
  have proving :
      ((scheme count top).prover vocabulary assembly.deployments).all
        (CheckedScheme.programAdmitted vocabulary) = true := by
    rw [(programs count top read).proving]
    decide +kernel
  simp only [CheckedScheme.admitted, staged, stages, kinds, permitted count fits, claimed, setup,
    related, proving, checked, Bool.and_self]

/-! ## Coverage at every count and top value -/

/-- The model runs the generated verifier at every count and top value. -/
theorem verifier_runs (count top : Nat) : model.runsCode false [count, top] verifierCode = true :=
  (by decide +kernel : model.runsCode false [0, 0] verifierCode = true)

/-- The model runs the relation at every count and top value. -/
theorem relation_runs (count top : Nat) : model.runsCode true [count, top] Valid.linked = true :=
  (by decide +kernel : model.runsCode true [0, 0] Valid.linked = true)

/-- The error of the goal of soundness has a value at every count and top value, counting the
model's class of the queries of the hash: the size is positive by its form. -/
theorem error_covered (count top : Nat) :
    Model.coversError [count, top]
      (model.classes.map (·.1) ++ (soundness (vocabulary := vocabulary)).ownClasses) 0
      goal.error = true := by
  simp only [goal, Rounds.goals, List.getElem_cons_zero, Model.coversError, Bool.and_eq_true]
  exact ⟨⟨by decide +kernel, by simp [ratioTerms, NatExpr.eval?]⟩,
    by simp [ratioTerms, NatExpr.eval?]⟩

/-- The model covers the goal of soundness at every count and top value. -/
theorem covered_sound (count top : Nat) :
    model.covers assembly.deployments (scheme count top) ⟨0, Nat.zero_lt_two⟩ = true := by
  rw [model.covers_prepared (scheme := scheme count top) (position := ⟨0, Nat.zero_lt_two⟩)
    (template := soundness)
    (by simp [scheme, Rounds.goals, property, Property.completeness, Property.soundness])
    (soundness_prepared (scheme count top) (programs count top read).generated rfl
      (programs count top read).verifier.convention)]
  simp only [soundness, Convention.code, Option.toList_none, List.map_nil, List.append_nil,
    List.all_cons, List.all_nil, Bool.and_true]
  rw [show (scheme count top).naturals = [count, top] from rfl,
    show (scheme count top).relation = Valid.linked from rfl, verifier_runs, relation_runs,
    show (scheme count top).goals[(⟨0, Nat.zero_lt_two⟩ :
      Fin (scheme count top).goals.length)] = goal from rfl]
  simp only [show goal.reductions = [] from rfl, List.all_nil, List.length_nil, Bool.true_and]
  exact error_covered count top

/-- The model runs the generated prover at every count and top value. -/
theorem prover_runs (count top : Nat) : model.runsCode false [count, top] proverCode = true :=
  (by decide +kernel : model.runsCode false [0, 0] proverCode = true)

/-- The error of the goal of completeness has a value at every count and every top value. -/
theorem complete_covered (count top : Nat) :
    Model.coversError [count, top]
      (model.classes.map (·.1) ++ (completeness (vocabulary := vocabulary)).ownClasses) 0
      complete.error = true := by
  simp [complete, Rounds.goals, Model.coversError, ratioTerms, NatExpr.eval?]

/-- The model covers the goal of completeness at every count and every top value: the calling
convention of the prover holds, and the model runs the prover. -/
theorem covered_complete (count top : Nat) :
    model.covers assembly.deployments (scheme count top) ⟨1, Nat.one_lt_two⟩ = true := by
  have offline : (scheme count top).deployment.coins ≠ .channel := nofun
  rw [model.covers_prepared (scheme := scheme count top) (position := ⟨1, Nat.one_lt_two⟩)
    (template := completeness)
    (by simp [scheme, Rounds.goals, property, Property.completeness])
    (completeness_prepared (scheme count top) (programs count top read).generated
      (programs count top read).proving rfl offline (programs count top read).convention)]
  simp only [completeness, Convention.code, Option.toList_none, List.map_nil, List.cons_append,
    List.nil_append, List.all_cons, List.all_nil, Bool.and_true]
  rw [show (scheme count top).naturals = [count, top] from rfl,
    show (scheme count top).relation = Valid.linked from rfl, verifier_runs, relation_runs,
    prover_runs,
    show (scheme count top).goals[(⟨1, Nat.one_lt_two⟩ :
      Fin (scheme count top).goals.length)] = complete from rfl]
  simp only [show complete.reductions = [] from rfl, List.all_nil, List.length_nil, Bool.true_and]
  exact complete_covered count top

/-! ## The statement -/

theorem statement_iff (candidate : ModelRequest) (count : Nat) {top : Nat}
    (fits : reduces 1 (challengeSize top) = true)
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
