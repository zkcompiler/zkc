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
and the deployment over the line, which has the number of elements that the field is presented with,
draws it from a slot exactly where the bytes of the slot reduce to that number (`decodes_field`). So
at a width that is decided the scheme is admitted exactly where `reduces width
presented.ranked.size` is true (`admitted_iff`), and where it is false no request states a goal of
it (`refused`).

The table of the assembly is the line's table at the library (`table`), whose assembly is the
scheme's, and the scheme is deployed over the line there, with its prover (`lineDeployed`,
`lineProved`): the records of data that a proof of each goal starts from. The value of each goal's
error at a budget is `errorAt_sound` and `errorAt_complete`.

The deployment over the line makes the generated verifier and prover of the scheme, with the types
that the games write by (`programs`), at every width, with nothing decided at it, and admission and
coverage read the programs there.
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

/-! ## The deployment over the line

What the deployment makes of the scheme, and what it asks of it, is of the field and how it is
presented. No assembly has a part in it. -/

section Line

variable {width : Nat} (F : Type) [Field F] (presented : Presented F)

/-- **Equal ratio deployed over the line**, at every table where the line's unit is installed, at
every width and number of elements. -/
theorem lineDeployed (a : OracleTable (vocabulary width) ByteArray (Seed width 1))
    (installed : LineTable a) (size : Nat) :
    LineDeployed (overLine width F presented) a (scheme width size) purpose 0 Exchange.linked hearer
      decision (claimTy.eval [] [] []) (field.eval [] [] []) where
  table := installed
  bare := rfl
  last := rfl
  counted := rfl
  generated := generated_lineVerifier (scheme width size) rfl rfl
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
    (installed : LineTable a) (size : Nat) :
    LineProved (overLine width F presented) a (scheme width size) purpose 0 Exchange.linked hearer
      decision speaker claimTy field (claimTy.eval [] [] []) (field.eval [] [] []) where
  toLineDeployed := lineDeployed F presented a installed size
  spoke := (stagePrograms width).scheme_speaker rfl
  made := generated_lineProver (scheme width size) rfl rfl
    ((stagePrograms width).scheme_decision rfl) ((stagePrograms width).scheme_speaker rfl)
  offline := rfl
  shaped := by rw [speaker_signature]
  known := rfl
  valued := rfl
  sends := by rw [speaker_signature]; decide

/-- **The generated verifier and prover** of the scheme, at every width and number of elements: the
claim, the bytes of a proof, and a field element as the witness. -/
theorem programs (size : Nat) :
    (scheme width size).GeneratedProver (vocabulary width) (overLine width F presented)
      (verifierCode width) (proverCode width)
      ⟨claimTy.eval [] [] [], .bytes, field.eval [] [] []⟩ :=
  (CheckedScheme.GeneratedVerifier.of_types rfl
    (generated_lineVerifier (scheme width size) rfl rfl
      ((stagePrograms width).scheme_decision rfl) ((stagePrograms width).scheme_hearer rfl))
    rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl).prover
    ((generated_lineProver (scheme width size) rfl rfl
      ((stagePrograms width).scheme_decision rfl)
      ((stagePrograms width).scheme_speaker rfl)).trans (proverCode_inHand width))
    rfl rfl rfl rfl

/-! ## Admission -/

/-- **The deployment draws a coin of the field** from a slot exactly where the slot's bytes reduce
to the number of elements that the field is presented with. -/
theorem decodes_field : (overLine width F presented).decodes (field.eval [] [] []) =
    reduces width presented.ranked.size := rfl

/-- What the claim's hearer needs of its coins: one coin at a time, of the field. -/
theorem needs (size : Nat) :
    (scheme width size).needs = some (1, [field.eval [] [] []]) := by
  change (scheme 0 0).needs = _
  decide +kernel

/-- The line permits the coins of the scheme exactly where the slot's bytes reduce to the number of
elements. -/
theorem permitted (size : Nat) :
    (scheme width size).coinsPermitted (overLine width F presented) =
      reduces width presented.ranked.size := by
  rw [CheckedScheme.coinsPermitted, needs size]
  simp only [show (overLine width F presented).capacity = some 1 from rfl, List.all_cons,
    List.all_nil, decodes_field F presented, Bool.and_true]
  simp

/-- The scheme is admitted exactly where the bytes of a slot reduce to the number of elements that
the field is presented with. -/
theorem admitted_iff (decided : Decided width) (size : Nat) :
    (scheme width size).admitted (vocabulary width) (overLine width F presented) =
      reduces width presented.ranked.size := by
  have staged : ((scheme width size).stages.length == 1 ||
      (scheme width size).stages.length == 2) = true := rfl
  have stages : (scheme width size).stages.all
      (CheckedScheme.stageAdmitted (vocabulary width)) = true := by
    simp only [scheme, Line.stages, List.all_cons, List.all_nil, CheckedScheme.stageAdmitted,
      stage_checked, Bool.and_true, Bool.true_and]
    decide +kernel
  have kinds : (scheme width size).kindsProvided (overLine width F presented) = true :=
    (by decide +kernel : (scheme 0 0).kindsProvided (lineDeployment [] 0 0 0 fun _ => none) = true)
  have claimed : (scheme width size).claimShaped = true :=
    (by decide +kernel : (scheme 0 0).claimShaped = true)
  have setup : (scheme width size).setupShaped (vocabulary width) = true := rfl
  have related : (scheme width size).relationShaped (vocabulary width) = true := rfl
  have checked : ((scheme width size).verifier (vocabulary width)
      (overLine width F presented)).any
        (CheckedScheme.programAdmitted (vocabulary width)) = true := by
    rw [(programs F presented size).generated]
    exact Bool.and_eq_true_iff.mpr ⟨decided.verifier, by cbv⟩
  have proving : ((scheme width size).prover (vocabulary width)
      (overLine width F presented)).all
        (CheckedScheme.programAdmitted (vocabulary width)) = true := by
    rw [(programs F presented size).proving]
    exact Bool.and_eq_true_iff.mpr ⟨decided.prover, by cbv⟩
  simp only [CheckedScheme.admitted, staged, stages, kinds, permitted F presented,
    claimed, setup, related, proving, checked, Bool.and_true, Bool.true_and]

end Line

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
    (model width decided.checked F presented).covers (overLine width F presented)
      (scheme width size) ⟨0, Nat.zero_lt_two⟩ = true := by
  rw [(model width decided.checked F presented).covers_prepared (scheme := scheme width size)
    (position := ⟨0, Nat.zero_lt_two⟩) (template := soundness)
    (by simp [scheme, goal, Line.goals, property, Property.completeness, Property.soundness])
    (soundness_prepared (scheme width size) (programs F presented size).generated rfl
      (programs F presented size).verifier.convention)]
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
    (model width decided.checked F presented).covers (overLine width F presented)
      (scheme width size) ⟨1, Nat.one_lt_two⟩ = true := by
  rw [(model width decided.checked F presented).covers_prepared (scheme := scheme width size)
    (position := ⟨1, Nat.one_lt_two⟩) (template := completeness)
    (by simp [scheme, complete, Line.goals, property, Property.completeness])
    (completeness_prepared (scheme width size) (programs F presented size).generated
      (programs F presented size).proving rfl rfl (programs F presented size).convention)]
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
    (model width decided.checked F presented).covers (overLine width F presented)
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
        GoalStatement (overLine width F presented) (model width decided.checked F presented)
          (scheme width presented.ranked.size) position := by
  unfold statement
  rw [Assembly.statement_iff (distinct decided F presented), names decided F presented,
    assembly_valid decided F presented,
    show (assembly width decided.checked F presented).model =
      model width decided.checked F presented from rfl,
    admitted_iff F presented decided, fits, covered decided F presented fits]
  simp

/-- Over a field whose number of elements a slot does not reduce to, no request states a goal of
the scheme: it is not admitted. -/
theorem refused (misses : reduces width presented.ranked.size = false) (candidate : ModelRequest)
    (position : Fin (scheme width presented.ranked.size).goals.length) :
    ¬ statement width decided.checked F presented candidate position := by
  unfold statement
  rw [Assembly.statement_iff (distinct decided F presented), admitted_iff F presented decided,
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
