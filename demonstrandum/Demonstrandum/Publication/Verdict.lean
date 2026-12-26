module

public import Demonstrandum.Publication.Services
public import Demonstrandum.Statement.Published.Verdict
import Demonstrandum.Bridge.World.Ownership

/-!
# The verdict of an instance and the run of its game

The game of an instance runs the verifier in the world of a model, where a hash is a random
function. Whoever holds the instance runs the same code with the function that the deployment names
in its place, and gets the verdict of the instance (`Instance.verdict`).

**The function is the one difference** (`Instance.RunsAt.runs_eq`): from a state of the world whose
hashes hold the values of the named functions at every input, the run of the verifier in the game,
at the tag of the instance, ends with the verdict of the instance. A state that holds the values of
another function may give another verdict. No game comes to a state that holds a value at every
input, since it asks finitely many. The law compares two runs of the code.

**Every claim and every proof has a verdict** (`Instance.RunsAt.verdict_isSome_iff`), and no other
bytes in the place of a claim have one. In the game every run of the verifier ends with an
acceptance or a rejection, from whatever state, and so from one that holds the values of the named
functions. These answer every operation of the services, since the instance is well formed
(`Instance.RunsAt.answers`). The law has two premises, and a library proves both at its catalogue:

- its services hold any function (`Catalogue.HoldsAny`), so there is such a state;
- the verifier asks operations of the services alone. No function answers a draw of a value.

**What has a verdict is what a statement can be about** (`Instance.of_verdict`), but for one thing:
a verdict on some bytes does not say that every run of the verifier ends with one.

These are laws of a run at one function. None is about how likely a run is, and none says that a
function behaves as a random one.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {catalogue : Catalogue} {deployed : Instance} {v : Vocabulary} {claim : GroundTy}
  {a : Assembly v}

/-- **The run of the verifier in the game, from a state that gives the answers of the functions that
the deployment names, ends with the verdict of the instance**, and it leaves the state. -/
theorem _root_.Quod.Datum.Instance.RunsAt.runs_eq (runs : deployed.RunsAt catalogue claim a)
    {held : a.model.world.State}
    (gives : Execution.Gives a.model.services
      (catalogue.answers deployed.deployment a.model.interpretation)
      deployed.verifier.signature.interface.keys held)
    {bytes : List UInt8} {stated : El a.model.interpretation.carrier claim}
    (read : readValue a.model.interpretation.formats deployed.deployment.choices.format claim
      bytes = some (stated, [])) (proof : List UInt8) :
    (fun ended => (verdict ended.1, ended.2)) <$> (a.model.runs deployed.verifier deployed.naturals
        (encodeAll a.model.interpretation.carrier _ (deployed.given stated proof))).run held =
      pure (deployed.verdict catalogue bytes proof, held) := by
  have checked : deployed.verifier.checked v false = true := by
    have runsCode := runs.verifies.1
    simp only [Model.runsCode, Bool.and_eq_true] at runsCode
    exact runsCode.1.1
  obtain ⟨ended, ends, ran⟩ := Model.runs_answered checked gives deployed.naturals
    (encodeAll a.model.interpretation.carrier _ (deployed.given stated proof))
  have same : deployed.verdict catalogue bytes proof = verdict ended := by
    unfold Quod.Datum.Instance.verdict
    rw [ite_eq_left runs.formed, runs.meant, runs.verifies.2.2.1]
    simp only [ite_eq_left runs.verifies, read]
    exact congrArg (Option.bind · verdict) ends
  rw [ran, map_pure, same]

/-- **The functions that the deployment names answer every operation of a service.** The unit of
some use declares it, and the instance is well formed. -/
theorem _root_.Quod.Datum.Instance.RunsAt.answers (runs : deployed.RunsAt catalogue claim a)
    (operation : Operation a.model.interpretation)
    (provided : operation.declaration.key ∈ a.model.ideals.flatMap (·.provides)) :
    (catalogue.answers deployed.deployment a.model.interpretation operation).isSome := by
  obtain ⟨first, listed, unit, places, declaration, own, same⟩ :=
    Catalogue.exists_declares runs.meant provided
  have among : (first, unit.declarations.owned) ∈ catalogue.owned deployed.deployment :=
    List.mem_filterMap.mpr ⟨first, listed, by rw [places]; rfl⟩
  obtain ⟨⟨use, declared⟩, found⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun (entry : UnitUse × Vocabulary) =>
      entry.2.operations.any (·.key == operation.declaration.key))).mpr
        ⟨_, among, List.any_eq_true.mpr ⟨declaration, own, beq_iff_eq.mpr same⟩⟩)
  have inside := List.mem_of_find?_eq_some found
  obtain ⟨other, listed, supplies⟩ := List.mem_filterMap.mp inside
  obtain ⟨placed, places, is⟩ := Option.map_eq_some_iff.mp supplies
  cases is
  obtain ⟨declaration, own, same⟩ := List.any_eq_true.mp
    (List.find?_some (p := fun (entry : UnitUse × Vocabulary) =>
      entry.2.operations.any (·.key == operation.declaration.key)) found)
  obtain ⟨service, served, provides⟩ := List.mem_flatMap.mp provided
  have is := Catalogue.declaration_eq runs.meant listed places own (beq_iff_eq.mp same)
    (Ownership.noncore (Assembly.routes (Catalogue.valid_of_assembly runs.meant))
      (List.mem_map_of_mem (f := Ideal.service) served) provides)
  have formed := runs.formed
  simp only [Quod.Datum.Instance.wellFormed, Bool.and_eq_true] at formed
  rw [Catalogue.answers, HashRule.answers_of_owner _ (by rw [HashRule.owner, found]; rfl)]
  exact HashRule.isSome_answer _ formed.1.2 inside (is ▸ own)

/-- **Some state of the world gives the answers of the named functions**, where the services of the
catalogue hold any function and the verifier asks nothing else. -/
theorem _root_.Quod.Datum.Instance.RunsAt.exists_gives (runs : deployed.RunsAt catalogue claim a)
    (holds : catalogue.HoldsAny)
    (asks : ∀ key ∈ deployed.verifier.signature.interface.keys,
      key ∈ a.model.ideals.flatMap (·.provides)) :
    ∃ held : a.model.world.State, Execution.Gives a.model.services
      (catalogue.answers deployed.deployment a.model.interpretation)
      deployed.verifier.signature.interface.keys held := by
  obtain ⟨held, gives⟩ := Assembly.exists_gives (Catalogue.valid_of_assembly runs.meant)
    (Catalogue.holdsAny_of_assembly holds runs.meant) _ runs.answers
  exact ⟨held, fun operation asked => gives operation (asks _ asked)⟩

/-- **Every claim and every proof has a verdict** at an instance that a statement can be about,
where the services of the catalogue hold any function and the verifier asks nothing else. -/
theorem _root_.Quod.Datum.Instance.RunsAt.exists_verdict (runs : deployed.RunsAt catalogue claim a)
    (holds : catalogue.HoldsAny)
    (asks : ∀ key ∈ deployed.verifier.signature.interface.keys,
      key ∈ a.model.ideals.flatMap (·.provides))
    {bytes : List UInt8} {stated : El a.model.interpretation.carrier claim}
    (read : readValue a.model.interpretation.formats deployed.deployment.choices.format claim
      bytes = some (stated, [])) (proof : List UInt8) :
    (deployed.verdict catalogue bytes proof).isSome := by
  obtain ⟨held, gives⟩ := runs.exists_gives holds asks
  have ends : (deployed.verdict catalogue bytes proof, held) ∈
      support (pure (deployed.verdict catalogue bytes proof, held) :
        ProbComp (Option Bool × a.model.world.State)) := by simp
  rw [← runs.runs_eq gives read proof, support_map] at ends
  obtain ⟨ended, member, same⟩ := ends
  have verdictOf : verdict ended.1 = deployed.verdict catalogue bytes proof :=
    congrArg Prod.fst same
  exact verdictOf ▸ Option.isSome_iff_ne_none.mpr
    (runs.total (deployed.given stated proof) held ended member)

/-- **There is a verdict for the bytes of a claim and for no other bytes**, whatever is given as the
proof, under the same premises. -/
theorem _root_.Quod.Datum.Instance.RunsAt.verdict_isSome_iff
    (runs : deployed.RunsAt catalogue claim a) (holds : catalogue.HoldsAny)
    (asks : ∀ key ∈ deployed.verifier.signature.interface.keys,
      key ∈ a.model.ideals.flatMap (·.provides)) (bytes proof : List UInt8) :
    (deployed.verdict catalogue bytes proof).isSome ↔
      ∃ stated : El a.model.interpretation.carrier claim,
        readValue a.model.interpretation.formats deployed.deployment.choices.format claim bytes =
          some (stated, []) := by
  refine ⟨fun given => ?_, fun ⟨_, read⟩ => runs.exists_verdict holds asks read proof⟩
  unfold Quod.Datum.Instance.verdict at given
  rw [ite_eq_left runs.formed, runs.meant, runs.verifies.2.2.1] at given
  simp only [ite_eq_left runs.verifies] at given
  split at given
  · next stated read => exact ⟨stated, read⟩
  · cases given

/-- **An instance that has a verdict on some bytes has what a statement asks of it, but for the end
of every run**: it is well formed, its deployment has a model, and its verifier is a program of that
model that takes a tag, a claim and the bytes of a proof and gives the empty tuple. The bytes are
those of a claim. -/
theorem _root_.Quod.Datum.Instance.of_verdict {bytes proof : List UInt8}
    (given : (deployed.verdict catalogue bytes proof).isSome) :
    deployed.wellFormed catalogue = true ∧ ∃ (v : Vocabulary) (a : Assembly v) (claim : GroundTy),
      catalogue.assembly deployed.deployment.choices deployed.deployment.capacity = some ⟨v, a⟩ ∧
      a.model.IsProgram deployed.verifier deployed.naturals [.bytes, claim, .bytes] (.tuple []) ∧
      ∃ stated : El a.model.interpretation.carrier claim,
        readValue a.model.interpretation.formats deployed.deployment.choices.format claim bytes =
          some (stated, []) := by
  unfold Quod.Datum.Instance.verdict at given
  split at given
  · next formed =>
    split at given
    · next v a claim meant takes =>
      dsimp only at given
      split at given
      · next program =>
        split at given
        · next stated read => exact ⟨formed, v, a, claim, meant, program, stated, read⟩
        · cases given
      · cases given
    · cases given
  · cases given

/-- An instance that is not well formed has no verdict. -/
theorem _root_.Quod.Datum.Instance.verdict_of_not_wellFormed
    (malformed : deployed.wellFormed catalogue = false) (bytes proof : List UInt8) :
    deployed.verdict catalogue bytes proof = none := by
  simp [Quod.Datum.Instance.verdict, malformed]

end

end Demonstrandum
