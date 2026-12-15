module

public import Demonstrandum.Statement.Registry
public import Demonstrandum.Bridge.Safety
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Bridge.Speaker

/-!
# What the coverage of a goal fixes

A model covers a goal only where the template's preparation gives the game's pieces and the
code that the game runs is code that the model runs at its naturals: checked, at as many
naturals as it takes, with its operations among the model's services (`Model.covers_iff`).

**A covered goal has a game at every budget, and a player within it** (`Model.game_of_covers`):
the preparation gives the pieces, the game is a total function of them, and what a player of
it gives has a value (`Template.inhabited`), so no bound holds because no player exists.
Coverage does not fix that a reduction's solver exists: where a generic part applies between
the face of the goal's game and the face of a problem is an equality of faces, which no check
of data decides, so a covered goal with a reduction may build no solver, and then its statement
is false.

So, where the generated verifier reads the world's table rightly (`Execution.readsRightly`: it
makes no handle, or its operations hold no query of a kind), no run of it at values that read
at its parameters ends with a fault, and the generated prover, where the goal runs it and it
reads the table rightly, never faults and gives a value of its result type: the player owes no
proof of access, and the honest prover none of its result. Coverage does not fix the condition:
it keeps the model's own services off the operations of a kind, but it routes the code's
queries of a kind to the table, and a verifier that runs a stage under a package that makes
handles of a kind may also ask the world's table at another.

**The typed run is the run** at code that the model runs and that reads the table rightly
(`Model.runsAt_of_runsCode`): every value that it gives reads at its result type, so reading
it there and writing it back changes nothing. Where every value that the prover gives reads at
the proof type, the honest run is the run that hands the prover's value on as it is
(`Model.honest_of_reads`): a proof about the honest run ports by that rewrite.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {scheme : CheckedScheme} {position : Fin scheme.goals.length}
  {deployments : Deployments}

/-- A run of code that the model runs at the naturals and that reads the world's table rightly,
at values that read at its parameters and hold no handle, ends with a value of its result type
or a verdict. -/
theorem Model.valid_of_runsCode (m : Model v) {statement : Bool} {naturals : List Nat}
    {code : Resolved} (runs : m.runsCode statement naturals code = true)
    (rightly : Execution.readsRightly code = true)
    (args : List (Val m.interpretation.carrier))
    (types : ReadsAll m.interpretation (parametersAt code naturals) args)
    (plain : Val.anyHoldsHandle args = false) (initial : m.world.State)
    {final : m.world.State} {result : Except Ending (Val m.interpretation.carrier)}
    (hit : (result, final) ∈ support ((m.runs code naturals args).run initial)) :
    Execution.ValidResult (Reads m.interpretation (code.signature.result.eval naturals [] []))
      result := by
  simp only [Model.runsCode, Bool.and_eq_true, beq_iff_eq] at runs
  exact Execution.validResult_of_check m.services initial statement code runs.1.1 rightly
    naturals args runs.1.2 types plain runs.2 hit

/-- No run of code that the model runs at the naturals and that reads the world's table rightly
ends with a fault. -/
theorem Model.no_fault_of_runsCode (m : Model v) {statement : Bool} {naturals : List Nat}
    {code : Resolved} (runs : m.runsCode statement naturals code = true)
    (rightly : Execution.readsRightly code = true)
    (args : List (Val m.interpretation.carrier))
    (types : ReadsAll m.interpretation (parametersAt code naturals) args)
    (plain : Val.anyHoldsHandle args = false) (initial final : m.world.State) :
    (.error .fault, final) ∉ support ((m.runs code naturals args).run initial) :=
  fun hit => m.valid_of_runsCode runs rightly args types plain initial hit rfl

/-- **Coverage, read off**: a model covers a goal exactly where the theory has the template of
its property, the template's preparation gives pieces at the scheme and the goal's constructed
algorithm, the code that the game runs is code that the model runs, the reductions name parts of
the registry and problems of the model, and the error has a value. -/
theorem Model.covers_iff (m : Model v) :
    m.covers deployments scheme position = true ↔
      ∃ (template : Template v) (pieces : template.Pieces),
        property scheme.goals[position].property = some template ∧
        template.prepare deployments scheme scheme.goals[position].construction = some pieces ∧
        (template.code pieces).all
          (fun code => m.runsCode code.statement code.naturals code.code) = true ∧
        scheme.goals[position].reductions.all (fun reduction =>
          genericKeys.contains reduction.construction.generic &&
            (m.problem reduction.problem).isSome) = true ∧
        Model.coversError scheme.naturals (m.classes.map (·.1) ++ template.ownClasses)
          scheme.goals[position].reductions.length scheme.goals[position].error = true := by
  unfold Model.covers
  dsimp only
  constructor
  · intro covered
    split at covered
    · cases covered
    · rename_i template found
      split at covered
      · cases covered
      · rename_i pieces prepared
        simp only [Bool.and_eq_true] at covered
        exact ⟨template, pieces, found, prepared, covered.1.1, covered.1.2, covered.2⟩
  · rintro ⟨template, pieces, found, prepared, running, reducing, valued⟩
    simp only [found, prepared, running, reducing, valued, Bool.and_self]

/-- Coverage at prepared pieces: the checks of the code that the game runs, of the reductions and
of the error. -/
theorem Model.covers_prepared (m : Model v) {template : Template v} {pieces : template.Pieces}
    (found : property scheme.goals[position].property = some template)
    (prepared : template.prepare deployments scheme scheme.goals[position].construction =
      some pieces) :
    m.covers deployments scheme position =
      ((template.code pieces).all
          (fun code => m.runsCode code.statement code.naturals code.code) &&
        scheme.goals[position].reductions.all (fun reduction =>
          genericKeys.contains reduction.construction.generic &&
            (m.problem reduction.problem).isSome) &&
        Model.coversError scheme.naturals (m.classes.map (·.1) ++ template.ownClasses)
          scheme.goals[position].reductions.length scheme.goals[position].error) := by
  unfold Model.covers
  simp only [found, prepared]

/-- **A covered goal has a game at every budget, and a player within it**: the template's
preparation gives the pieces, the game is played at them, and a player that gives a value of the
game's output at once is within every budget. -/
theorem Model.game_of_covers (m : Model v)
    (covered : m.covers deployments scheme position = true) :
    ∃ template, property scheme.goals[position].property = some template ∧ ∀ budget, ∃ game,
      template.play deployments m scheme scheme.goals[position].construction budget =
        some game ∧ ∃ player : game.Player, game.within budget player := by
  obtain ⟨template, pieces, found, prepared, -, -, -⟩ := m.covers_iff.mp covered
  refine ⟨template, found, fun budget => ⟨template.game pieces m budget, ?_, ?_⟩⟩
  · rw [Template.play, prepared]
    rfl
  · obtain ⟨given⟩ := template.inhabited deployments scheme _ pieces prepared m budget
    exact ⟨fun _ => pure given, fun _ _ _ => isQueryBoundP_pure _ _ _⟩

/-- The code of every template's prepared game holds the generated verifier, at the scheme's
naturals. -/
theorem Template.verifier_of_prepared {template : Template v} {key : Key}
    {construction : Option (Constructed Resolved)} {pieces : template.Pieces}
    (found : property key = some template)
    (prepared : template.prepare deployments scheme construction = some pieces) :
    ∃ verify, scheme.verifier v deployments = some verify ∧
      (⟨false, scheme.naturals, verify⟩ : CodeAt) ∈ template.code pieces := by
  unfold property at found
  split_ifs at found <;> cases found
  · simp only [completeness] at prepared ⊢
    split at prepared
    · cases prepared
    · split at prepared
      · obtain ⟨types, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨verify, generated, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨prove, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨sides, -, rfl⟩ := Option.map_eq_some_iff.mp prepared
        exact ⟨verify, generated, by simp⟩
      · obtain ⟨types, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨verify, generated, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨prove, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
        obtain ⟨setup, -, rfl⟩ := Option.map_eq_some_iff.mp prepared
        exact ⟨verify, generated, by simp [Convention.code]⟩
  · simp only [soundness] at prepared ⊢
    split at prepared
    · cases prepared
    · obtain ⟨convention, found, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨setup, -, rfl⟩ := Option.map_eq_some_iff.mp prepared
      unfold CheckedScheme.convention at found
      obtain ⟨types, -, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨verify, generated, found⟩ := Option.bind_eq_some_iff.mp found
      cases found
      exact ⟨verify, generated, by simp [Convention.code]⟩
  · simp only [knowledge] at prepared ⊢
    obtain ⟨convention, found, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨algorithm, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨part, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
    unfold CheckedScheme.convention at found
    obtain ⟨types, -, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨verify, generated, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    refine ⟨verify, generated, ?_⟩
    split at prepared
    · cases prepared
    · split at prepared
      · split at prepared
        · cases prepared
          simp [Convention.code]
        · cases prepared
      · cases prepared
  · simp only [unforgeability] at prepared ⊢
    split at prepared
    · cases prepared
    · obtain ⟨types, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨verify, generated, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨prove, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨keyed, -, rfl⟩ := Option.map_eq_some_iff.mp prepared
      exact ⟨verify, generated, by simp⟩

/-- The code of the prepared game of completeness holds the generated prover, at the scheme's
naturals. -/
theorem completeness_prover_of_prepared {construction : Option (Constructed Resolved)}
    {pieces : (completeness (vocabulary := v)).Pieces}
    (prepared : completeness.prepare deployments scheme construction = some pieces) :
    ∃ prove, scheme.prover v deployments = some prove ∧
      (⟨false, scheme.naturals, prove⟩ : CodeAt) ∈ completeness.code pieces := by
  simp only [completeness] at prepared ⊢
  split at prepared
  · cases prepared
  · split at prepared
    · obtain ⟨types, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨verify, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨prove, proving, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨sides, -, rfl⟩ := Option.map_eq_some_iff.mp prepared
      exact ⟨prove, proving, by simp⟩
    · obtain ⟨types, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨verify, -, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨prove, proving, prepared⟩ := Option.bind_eq_some_iff.mp prepared
      obtain ⟨setup, -, rfl⟩ := Option.map_eq_some_iff.mp prepared
      exact ⟨prove, proving, by simp⟩

/-- **The verifier of a covered goal does not fault**: the generated verifier is code that the
model runs, so where it reads the world's table rightly, no run of it at values that read at
its parameters and hold no handle ends with a fault, in any state of the world. -/
theorem Model.verifier_safe_of_covered (m : Model v)
    (covered : m.covers deployments scheme position = true) :
    ∃ verify, scheme.verifier v deployments = some verify ∧
      (Execution.readsRightly verify = true → ∀ (args : List (Val m.interpretation.carrier)),
        ReadsAll m.interpretation (parametersAt verify scheme.naturals) args →
        Val.anyHoldsHandle args = false → ∀ initial final : m.world.State,
        (.error .fault, final) ∉ support ((m.runs verify scheme.naturals args).run initial)) := by
  obtain ⟨template, pieces, found, prepared, running, -, -⟩ := m.covers_iff.mp covered
  obtain ⟨verify, generated, member⟩ := Template.verifier_of_prepared found prepared
  have runs := List.all_eq_true.mp running _ member
  exact ⟨verify, generated, fun rightly args types plain initial final =>
    m.no_fault_of_runsCode runs rightly args types plain initial final⟩

/-- **The prover of a covered goal of completeness does not fault**: the generated prover is
code that the model runs, so where it reads the world's table rightly, a run of it at values
that read at its parameters and hold no handle ends with a value of its result type or a
verdict. -/
theorem Model.honest_safe_of_covered (m : Model v)
    (covered : m.covers deployments scheme position = true)
    (complete : scheme.goals[position].property = Property.completeness) :
    ∃ prove, scheme.prover v deployments = some prove ∧
      (Execution.readsRightly prove = true → ∀ (args : List (Val m.interpretation.carrier)),
        ReadsAll m.interpretation (parametersAt prove scheme.naturals) args →
        Val.anyHoldsHandle args = false → ∀ (initial next : m.world.State)
          (result : Except Ending (Val m.interpretation.carrier)),
        (result, next) ∈ support ((m.runs prove scheme.naturals args).run initial) →
        Execution.ValidResult
          (Reads m.interpretation (prove.signature.result.eval scheme.naturals [] [])) result) := by
  obtain ⟨template, pieces, found, prepared, running, -, -⟩ := m.covers_iff.mp covered
  rw [complete] at found
  have same : template = completeness := by
    simpa [property, Property.completeness] using found.symm
  subst same
  obtain ⟨prove, proving, member⟩ := completeness_prover_of_prepared prepared
  have runs := List.all_eq_true.mp running _ member
  exact ⟨prove, proving, fun rightly args types plain initial next result hit =>
    m.valid_of_runsCode runs rightly args types plain initial hit⟩

/-! ## The typed run -/

/-- **The typed run is the run** where every value that the run gives reads at the type: the
typed run, its value written back in universal form, is the run. -/
theorem Model.runsAt_of_reads (m : Model v) {entry : Resolved} {naturals : List Nat}
    {values : List (Val m.interpretation.carrier)} {type : GroundTy}
    (reads : ∀ initial, ∀ ended ∈ support ((m.runs entry naturals values).run initial),
      ∀ value, ended.1 = .ok value → Reads m.interpretation type value) :
    Except.map (encode m.interpretation.carrier type) <$> m.runsAt entry naturals values type =
      m.runs entry naturals values := by
  unfold Model.runsAt
  rw [Functor.map_map]
  apply StateT.ext
  intro initial
  rw [StateT.run_map]
  conv_rhs => rw [← id_map ((m.runs entry naturals values).run initial)]
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun ended member => ?_
  obtain ⟨result, final⟩ := ended
  cases result with
  | error which => rfl
  | ok value =>
    obtain ⟨typed, decoded⟩ := Option.isSome_iff_exists.mp (reads initial _ member value rfl)
    simp [readEnd, decoded, Except.map, encode_of_decode decoded]

/-- At code that the model runs and that reads the world's table rightly, run at values that read
at its parameters and hold no handle, every value that a run gives reads at the code's result
type. -/
theorem Model.reads_of_runsCode (m : Model v) {statement : Bool} {naturals : List Nat}
    {code : Resolved} (runs : m.runsCode statement naturals code = true)
    (rightly : Execution.readsRightly code = true)
    (args : List (Val m.interpretation.carrier))
    (types : ReadsAll m.interpretation (parametersAt code naturals) args)
    (plain : Val.anyHoldsHandle args = false) :
    ∀ initial, ∀ ended ∈ support ((m.runs code naturals args).run initial),
      ∀ value, ended.1 = .ok value →
        Reads m.interpretation (code.signature.result.eval naturals [] []) value := by
  rintro initial ⟨result, final⟩ member value returned
  have valid := m.valid_of_runsCode runs rightly args types plain initial member
  cases returned
  exact valid

/-- **The typed run is the run at code that the model runs and that reads the world's table
rightly**, at values that read at its parameters and hold no handle: read at the code's result
type and written back, its value is the run's. -/
theorem Model.runsAt_of_runsCode (m : Model v) {statement : Bool} {naturals : List Nat}
    {code : Resolved} (runs : m.runsCode statement naturals code = true)
    (rightly : Execution.readsRightly code = true)
    (args : List (Val m.interpretation.carrier))
    (types : ReadsAll m.interpretation (parametersAt code naturals) args)
    (plain : Val.anyHoldsHandle args = false) :
    Except.map (encode m.interpretation.carrier _) <$>
        m.runsAt code naturals args (code.signature.result.eval naturals [] []) =
      m.runs code naturals args :=
  m.runsAt_of_reads (m.reads_of_runsCode runs rightly args types plain)

/-- **The honest run, where the prover's values read at the proof type**, is the run that hands
the prover's value on as it is: a proof about the honest run ports by this rewrite. -/
theorem Model.honest_of_reads (m : Model v) {verify prove : Resolved} {naturals : List Nat}
    {proof : GroundTy} {leading : List (Val m.interpretation.carrier)}
    {known : Val m.interpretation.carrier}
    (reads : ∀ initial, ∀ ended ∈ support ((m.runs prove naturals (leading ++ [known])).run
        initial), ∀ value, ended.1 = .ok value → Reads m.interpretation proof value) :
    m.honest verify prove naturals proof leading known = (do
      match ← m.runs prove naturals (leading ++ [known]) with
      | .ok made => accepts <$> m.runs verify naturals (leading ++ [made])
      | .error _ => pure false) := by
  rw [← m.runsAt_of_reads reads, Model.honest, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun ended => ?_
  cases ended <;> rfl

end

end Demonstrandum
