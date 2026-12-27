module

public import QuodSchemes.EqualRatioLine.Generated
public import QuodLibrary.Arithmetic.Format
public import QuodLibrary.Transport.Prover
public import Demonstrandum.Bridge.World.Assembly
public import Demonstrandum.Bridge.World.Coverage
public import Demonstrandum.Bridge.Goal.Route

/-!
# Equal ratio over the line: the registry at both goals

The installation of the assembly, the admission of the scheme and the coverage of its two goals, at
every width of the slot and every presented field, checked independently of the proof of either
goal.

**The width** enters through four facts: the vocabulary is checked, the units of the library own
its declarations and serve the hash, and the generated verifier and prover are checked code in it.
Each compares sizes that hold the width, so it is decided at a width by computation and is a
premise at an open one (`Decided`). No field stands in them, so a width is decided once.

**The field** enters admission in one place: the coin that the hearer draws is of the field's type,
and the registry of the assembly, which has the number of elements from the library's ranks, draws
it from a slot exactly where the bytes of the slot reduce to that number (`decodes_field`). So at a
width that is decided the scheme is admitted exactly where `reduces width presented.ranked.size`
is true (`admitted_iff`), and where it is false no request states a goal of it (`refused`).

The table of the assembly is the line's table at the library (`table`), whose assembly is the
scheme's, and the scheme is deployed over the line there, with its prover (`lineDeployed`,
`lineProved`): the records of data that a proof of each goal starts from. The value of each goal's
error at a budget is `errorAt_sound` and `errorAt_complete`.

Every registry that reads the scheme's deployment with the line's reader gives the generated
verifier and prover, with the types that the games write by (`programs`), at every width, with
nothing decided at it. The registry of the assembly does (`read`), and admission and coverage read
the programs there.
-/

namespace QuodSchemes.EqualRatioLine

open Demonstrandum Quod.Datum QuodLibrary.Transport
open QuodLibrary.Arithmetic (Presented carrier field)

public section

/-- **What is decided at a width of the slot**, by computation at each width and with no field in
it: the premises of the scheme's theorems. -/
structure Decided (width : Nat) : Prop where
  /-- The vocabulary is checked. -/
  checked : (vocabulary width).check = .ok ()
  /-- The field's unit and the transport unit own the declarations, and serve the hash. -/
  owned : (Ownership.valid (vocabulary width)
      [QuodLibrary.Arithmetic.declarations, declarations width 1] &&
    Ownership.routes [QuodLibrary.Arithmetic.declarations, declarations width 1]
      (request width).services) = true
  /-- The verifier is checked code. -/
  verifier : (verifierCode width).checked (vocabulary width) = true
  /-- The prover is checked code. -/
  prover : (proverCode width).checked (vocabulary width) = true

variable {width : Nat} (decided : Decided width) (F : Type) [Field F] [DecidableEq F]
  (presented : Presented F) [SampleableType F]

/-! ## The assembly -/

theorem names : (assembly width decided.checked F presented).names = request width := rfl

theorem assembly_valid : (assembly width decided.checked F presented).valid = true :=
  Bool.and_eq_true_iff.mpr ⟨decided.owned, rfl⟩

/-- The assembly's names name no unit twice. -/
theorem distinct : (assembly width decided.checked F presented).names.units.Nodup := by
  rw [names decided F presented]
  change (request 0).units.Nodup
  decide

/-- The registry of deployments of the assembly reads the scheme's deployment with the reader of
the line that the transport unit supplies. -/
theorem read : (assembly width decided.checked F presented).deployments.reader?
    (deployment width) = some (lineReader width 1) := by
  have own : (lineReader width 1).reads (deployment width) = true := by
    simp [QuodLibrary.Transport.lineReader, deployment, lineDeployment]
  change List.find? (·.reads (deployment width))
    [DeploymentReader.transcript, DeploymentReader.channel, lineReader width 1] = _
  rw [List.find?_cons_of_neg (by exact nofun), List.find?_cons_of_neg (by exact nofun)]
  exact List.find?_cons_of_pos own

/-- The table of the line at the library, the hash of the line its one random function. -/
@[expose] def table : OracleTable (vocabulary width) ByteArray (Seed width 1) :=
  lineTable (library width decided.checked F presented)
    (sampling width decided.checked F presented) lineService queries (found width)

/-- The table's assembly is the scheme's. -/
theorem table_assembly :
    (table decided F presented).assembly = assembly width decided.checked F presented := rfl

/-- The line's unit is installed in the table. -/
theorem table_installed : LineTable (table decided F presented) :=
  lineTable_installs (table decided F presented) (found width) rfl
    (assembly_valid decided F presented)
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))

/-- **Equal ratio deployed over the line**, at every table where the line's unit is installed and
whose registry reads the scheme's deployment with the line's reader, at every width and number of
elements. -/
theorem lineDeployed (a : OracleTable (vocabulary width) ByteArray (Seed width 1))
    (installed : LineTable a)
    (read : a.assembly.deployments.reader? (deployment width) = some (lineReader width 1))
    (size : Nat) :
    LineDeployed a.assembly.deployments a (scheme width size) purpose 0 Exchange.linked hearer
      decision (claimTy.eval [] [] []) (field.eval [] [] []) where
  table := installed
  bare := rfl
  last := rfl
  counted := rfl
  generated := generated_lineVerifier (scheme width size) rfl read rfl rfl
    ((stagePrograms width).scheme_decision rfl) ((stagePrograms width).scheme_hearer rfl)
  heard := (stagePrograms width).scheme_hearer rfl
  decided := (stagePrograms width).scheme_decision rfl
  typed := rfl
  gives := rfl
  relation := ⟨rfl, rfl, rfl, rfl⟩
  hears := hearer_keys
  quiet := decision_keys

/-- **Equal ratio deployed over the line with its prover**: its speaking group's program, of the
claim and the witness, says values, hears a coin and samples. -/
theorem lineProved (a : OracleTable (vocabulary width) ByteArray (Seed width 1))
    (installed : LineTable a)
    (read : a.assembly.deployments.reader? (deployment width) = some (lineReader width 1))
    (size : Nat) :
    LineProved a.assembly.deployments a (scheme width size) purpose 0 Exchange.linked hearer
      decision speaker claimTy field (claimTy.eval [] [] []) (field.eval [] [] []) where
  toLineDeployed := lineDeployed a installed read size
  spoke := (stagePrograms width).scheme_speaker rfl
  made := generated_lineProver (scheme width size) rfl read rfl rfl
    ((stagePrograms width).scheme_decision rfl) ((stagePrograms width).scheme_speaker rfl)
  offline := nofun
  shaped := by rw [speaker_signature]
  known := rfl
  valued := rfl
  sends := by rw [speaker_signature]; decide

/-- **The generated verifier and prover** of the scheme, at every width and number of elements, and
at every registry that reads the scheme's deployment with the line's reader: the claim, the bytes of
a proof, and a field element as the witness. -/
theorem programs (size : Nat) {deployments : Deployments}
    (read : deployments.reader? (deployment width) = some (lineReader width 1)) :
    (scheme width size).GeneratedProver (vocabulary width) deployments (verifierCode width)
      (proverCode width) ⟨claimTy.eval [] [] [], .bytes, field.eval [] [] []⟩ :=
  (CheckedScheme.GeneratedVerifier.of_types rfl
    (generated_lineVerifier (scheme width size) rfl read rfl rfl
      ((stagePrograms width).scheme_decision rfl) ((stagePrograms width).scheme_hearer rfl))
    rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl).prover
    ((generated_lineProver (scheme width size) rfl read rfl rfl
      ((stagePrograms width).scheme_decision rfl)
      ((stagePrograms width).scheme_speaker rfl)).trans (proverCode_inHand width))
    nofun rfl rfl rfl

/-! ## Admission -/

/-- **The registry draws a coin of the field** from a slot exactly where the slot's bytes reduce to
the number of elements that the field is presented with. -/
theorem decodes_field :
    (assembly width decided.checked F presented).deployments.decodes (deployment width)
      (field.eval [] [] []) = reduces width presented.ranked.size := by
  rw [Deployments.decodes, read decided F presented]
  rfl

/-- What the claim's hearer needs of its coins: one coin at a time, of the field. -/
theorem needs (size : Nat) :
    (scheme width size).needs = some (1, [field.eval [] [] []]) := by
  change (scheme 0 0).needs = _
  decide +kernel

/-- The line permits the coins of the scheme exactly where the slot's bytes reduce to the number of
elements. -/
theorem permitted (size : Nat) :
    (scheme width size).coinsPermitted (assembly width decided.checked F presented).deployments =
      reduces width presented.ranked.size := by
  rw [CheckedScheme.coinsPermitted, needs size]
  simp only [show (scheme width size).deployment = deployment width from rfl,
    show (deployment width).coins.capacity = some 1 from rfl, List.all_cons, List.all_nil,
    decodes_field decided F presented, Bool.and_true]
  simp

/-- The scheme is admitted exactly where the bytes of a slot reduce to the number of elements that
the field is presented with. -/
theorem admitted_iff (size : Nat) :
    (scheme width size).admitted (vocabulary width)
        (assembly width decided.checked F presented).deployments =
      reduces width presented.ranked.size := by
  have staged : ((scheme width size).stages.length == 1 ||
      (scheme width size).stages.length == 2) = true := rfl
  have stages : (scheme width size).stages.all
      (CheckedScheme.stageAdmitted (vocabulary width)) = true := by
    simp only [scheme, Line.stages, List.all_cons, List.all_nil, CheckedScheme.stageAdmitted,
      stage_checked, Bool.and_true, Bool.true_and]
    decide +kernel
  have kinds : (scheme width size).kindsProvided = true :=
    (by decide +kernel : (scheme 0 0).kindsProvided = true)
  have claimed : (scheme width size).claimShaped = true :=
    (by decide +kernel : (scheme 0 0).claimShaped = true)
  have setup : (scheme width size).setupShaped (vocabulary width) = true := rfl
  have related : (scheme width size).relationShaped (vocabulary width) = true := rfl
  have checked : ((scheme width size).verifier (vocabulary width)
      (assembly width decided.checked F presented).deployments).any
        (CheckedScheme.programAdmitted (vocabulary width)) = true := by
    rw [(programs size (read decided F presented)).generated]
    exact Bool.and_eq_true_iff.mpr ⟨decided.verifier, by cbv⟩
  have proving : ((scheme width size).prover (vocabulary width)
      (assembly width decided.checked F presented).deployments).all
        (CheckedScheme.programAdmitted (vocabulary width)) = true := by
    rw [(programs size (read decided F presented)).proving]
    exact Bool.and_eq_true_iff.mpr ⟨decided.prover, by cbv⟩
  simp only [CheckedScheme.admitted, staged, stages, kinds, permitted decided F presented,
    claimed, setup, related, proving, checked, Bool.and_true, Bool.true_and]

/-! ## Coverage -/

/-- The model serves the wire, the draws and the hash of the line, over every field. -/
theorem served : (model width decided.checked F presented).serviceKeys =
    [Core.send.key, Core.coin.key, Core.sample.key, (hash width 1).key] := rfl

/-- The model runs the generated verifier. -/
theorem verifier_runs :
    (model width decided.checked F presented).runsCode false [] (verifierCode width) = true := by
  rw [Model.runsCode, served decided F presented, decided.verifier]
  rfl

/-- The model runs the generated prover, whose nonce is a draw of the model's own. -/
theorem prover_runs :
    (model width decided.checked F presented).runsCode false [] (proverCode width) = true := by
  rw [Model.runsCode, served decided F presented, decided.prover]
  rfl

/-- The model runs the relation. -/
theorem relation_runs :
    (model width decided.checked F presented).runsCode true [] SameRatio.linked = true := rfl

/-- The classes of queries that the goal of soundness counts: those of the hash. -/
theorem classes_sound :
    (model width decided.checked F presented).names soundness = [queries] := rfl

/-- The classes of queries that the goal of completeness counts: those of the hash. -/
theorem classes_complete :
    (model width decided.checked F presented).names completeness = [queries] := rfl

/-- The model covers the goal of soundness over every positive number of elements. -/
theorem covered_sound {size : Nat} (positive : 0 < size) :
    (model width decided.checked F presented).covers
      (assembly width decided.checked F presented).deployments (scheme width size)
      ⟨0, Nat.zero_lt_two⟩ = true := by
  rw [(model width decided.checked F presented).covers_prepared (scheme := scheme width size)
    (position := ⟨0, Nat.zero_lt_two⟩) (template := soundness)
    (by simp [scheme, goal, Line.goals, property, Property.completeness, Property.soundness])
    (soundness_prepared (scheme width size) (programs size (read decided F presented)).generated rfl
      (programs size (read decided F presented)).verifier.convention)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, rfl⟩, rfl⟩, ?_⟩
  · change ((model width decided.checked F presented).runsCode false [] (verifierCode width) &&
      ((model width decided.checked F presented).runsCode true [] SameRatio.linked && true)) = true
    rw [verifier_runs decided F presented, relation_runs decided F presented]
    rfl
  · rw [classes_sound decided F presented]
    decide
  · rw [classes_sound decided F presented]
    change Model.coversError [] [queries] 0 (goal width size).error = true
    simp [goal, Model.coversError, ratioTerms, NatExpr.eval?, positive.ne']

/-- The model covers the goal of completeness over every number of elements. -/
theorem covered_complete (size : Nat) :
    (model width decided.checked F presented).covers
      (assembly width decided.checked F presented).deployments (scheme width size)
      ⟨1, Nat.one_lt_two⟩ = true := by
  have offline : (scheme width size).deployment.coins ≠ .channel := nofun
  rw [(model width decided.checked F presented).covers_prepared (scheme := scheme width size)
    (position := ⟨1, Nat.one_lt_two⟩) (template := completeness)
    (by simp [scheme, complete, Line.goals, property, Property.completeness])
    (completeness_prepared (scheme width size) (programs size (read decided F presented)).generated
      (programs size (read decided F presented)).proving rfl offline
      (programs size (read decided F presented)).convention)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, rfl⟩, rfl⟩, ?_⟩
  · change ((model width decided.checked F presented).runsCode false [] (verifierCode width) &&
      ((model width decided.checked F presented).runsCode true [] SameRatio.linked &&
        ((model width decided.checked F presented).runsCode false [] (proverCode width) &&
          true))) = true
    rw [verifier_runs decided F presented, relation_runs decided F presented,
      prover_runs decided F presented]
    rfl
  · rw [classes_complete decided F presented]
    decide
  · rw [classes_complete decided F presented]
    rfl

/-- The model covers both goals over a field whose number of elements a slot reduces to. -/
theorem covered (fits : reduces width presented.ranked.size = true)
    (position : Fin (scheme width presented.ranked.size).goals.length) :
    (model width decided.checked F presented).covers
      (assembly width decided.checked F presented).deployments
      (scheme width presented.ranked.size) position = true := by
  obtain ⟨index, bound⟩ := position
  match index, bound with
  | 0, _ => exact covered_sound decided F presented (pos_of_reduces fits)
  | 1, _ => exact covered_complete decided F presented _
  | _ + 2, bound => exact absurd bound (by simp [scheme])

/-! ## The statement -/

/-- **The statement of a goal** at a request of names, over a field whose number of elements a slot
reduces to: the names are the scheme's, and the goal holds in the assembly's model. -/
theorem statement_iff (fits : reduces width presented.ranked.size = true)
    (candidate : ModelRequest)
    (position : Fin (scheme width presented.ranked.size).goals.length) :
    statement width decided.checked F presented candidate position ↔
      candidate = request width ∧
        GoalStatement (assembly width decided.checked F presented).deployments
          (model width decided.checked F presented) (scheme width presented.ranked.size)
          position := by
  unfold statement
  rw [Assembly.statement_iff (distinct decided F presented), names decided F presented,
    assembly_valid decided F presented,
    show (assembly width decided.checked F presented).model =
      model width decided.checked F presented from rfl,
    admitted_iff decided F presented, fits, covered decided F presented fits]
  simp

/-- Over a field whose number of elements a slot does not reduce to, no request states a goal of
the scheme: it is not admitted. -/
theorem refused (misses : reduces width presented.ranked.size = false) (candidate : ModelRequest)
    (position : Fin (scheme width presented.ranked.size).goals.length) :
    ¬ statement width decided.checked F presented candidate position := by
  unfold statement
  rw [Assembly.statement_iff (distinct decided F presented), admitted_iff decided F presented,
    misses]
  simp

/-! ## The errors -/

/-- **The error of soundness** at a budget: one more than the queries of the hash, times the ratio
of a slot, over the number of elements. -/
theorem errorAt_sound (width : Nat) {size : Nat} (positive : 0 < size) (budget : Budget) :
    errorAt [] budget [] (goal width size).error =
      some (((budget queries : ENNReal) + 1) * (slotRatio width * (1 / (size : ENNReal)))) := by
  simp [goal, errorAt, ratioTerms, NatExpr.eval?, positive.ne', slotRatio]

/-- The error of completeness is zero at every budget. -/
theorem errorAt_complete (budget : Budget) : errorAt [] budget [] complete.error = some 0 := by
  simp [complete, Line.goals, errorAt, ratioTerms, NatExpr.eval?]

end

end QuodSchemes.EqualRatioLine
