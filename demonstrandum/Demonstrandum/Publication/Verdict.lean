module

public import Demonstrandum.Publication.Services
public import Demonstrandum.Statement.Published.Verdict
import Demonstrandum.Bridge.World.Ownership

/-!
# The verdict of an instance and the run of its game

The game of an instance runs the verifier in the world of a model, where a hash is a random
function. Whoever holds the instance runs the same code with the function that the deployment names
in its place, and gets the verdict of the instance (`Instance.verdict`).

**The function is the one difference** (`Instance.verdict_of_run`): a run of the verifier in the
game, at the tag of the instance, ends with the verdict of the instance where every answer that the
services hold at its end is that of the named functions (`Assembly.Agrees`). They hold each answer
that they gave, those given before the run included. So where a player got another answer before,
the law says nothing of the run, even if the verifier does not ask for that answer.

**There is such a run** (`Instance.exists_run`) from each state whose answers are those of the named
functions, as is the first state of a game, which holds none. A run in which the services answer as
another function may end with another verdict.

**Every claim and every proof has a verdict** (`Instance.RunsAt.verdict_isSome_iff`), and no other
bytes in the place of a claim have one: every run of the verifier in the game ends with an
acceptance or a rejection, and so does one in which the services answer as the named functions.
These answer every operation of the services, since the instance is well formed
(`Instance.answers`). The law has two premises, and a library proves both at its catalogue:

- its services can follow any function (`Catalogue.FollowsAny`), so there is such a run;
- the verifier asks operations of the services alone. No function answers a draw of a value.

**What has a verdict is what a statement can be about** (`Instance.of_verdict`), but for one thing:
a verdict on some bytes does not say that every run of the verifier ends with one.

These are laws of the runs that are possible. None says how likely a run is, and none says that a
function behaves as a random one.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {catalogue : Catalogue} {deployed : Instance} {v : Vocabulary} {claim : GroundTy}
  {a : Assembly v}

/-- The process of code that a model runs performs operations of the services alone, where the
code's interface has no other. -/
theorem asks_alone {code : Resolved} {naturals : List Nat}
    (runs : a.model.runsCode false naturals code = true)
    (asks : ∀ key ∈ code.signature.interface.keys, key ∈ a.model.ideals.flatMap (·.provides))
    (given : List Nat) (values : List (Val a.model.interpretation.carrier)) :
    Effects.Only (a.model.ideals.flatMap (·.provides))
      (meaning a.model.interpretation code given values) := by
  simp only [Model.runsCode, Bool.and_eq_true] at runs
  exact (Effects.of_checked a.model.interpretation false code runs.1.1 given values).mono asks

/-- **A run of the verifier in the game ends with the verdict of the instance, where every answer
that the services hold at its end is that of the functions that the deployment names**, those given
before the run included. The run is at the tag of the instance, and the verifier asks the services
alone. The instance has what one with a verdict has (`Instance.of_verdict`). -/
theorem _root_.Quod.Datum.Instance.verdict_of_run (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (verifies : a.model.IsProgram deployed.verifier deployed.naturals [.bytes, claim, .bytes]
      (.tuple []))
    (asks : ∀ key ∈ deployed.verifier.signature.interface.keys,
      key ∈ a.model.ideals.flatMap (·.provides))
    {bytes : List UInt8} {stated : El a.model.interpretation.carrier claim}
    (read : readValue a.model.interpretation.formats deployed.deployment.choices.format claim
      bytes = some (stated, [])) {proof : List UInt8} {first last : a.model.world.State}
    {ended : Except Ending (Val a.model.interpretation.carrier)}
    (possible : (ended, last) ∈ support ((a.model.runs deployed.verifier deployed.naturals
      (encodeAll a.model.interpretation.carrier _ (deployed.given stated proof))).run first))
    (agrees : a.Agrees (catalogue.answers deployed.deployment a.model.interpretation) last) :
    deployed.verdict catalogue bytes proof = verdict ended := by
  have ends := (Assembly.run_answered (Catalogue.valid_of_assembly meant)
    (asks_alone verifies.1 asks _ _) possible agrees).2
  unfold Quod.Datum.Instance.verdict
  rw [ite_eq_left formed, meant, verifies.2.2.1]
  simp only [ite_eq_left verifies, read]
  exact congrArg (Option.bind · verdict) ends

/-- **The functions that the deployment names answer every operation of a service.** The unit of
some use declares it, and the instance is well formed. -/
theorem _root_.Quod.Datum.Instance.answers (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) (operation : Operation a.model.interpretation)
    (provided : operation.declaration.key ∈ a.model.ideals.flatMap (·.provides)) :
    (catalogue.answers deployed.deployment a.model.interpretation operation).isSome := by
  obtain ⟨first, listed, unit, places, declaration, own, same⟩ :=
    Catalogue.exists_declares meant provided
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
  have is := Catalogue.declaration_eq meant listed places own (beq_iff_eq.mp same)
    (Ownership.noncore (Assembly.routes (Catalogue.valid_of_assembly meant))
      (List.mem_map_of_mem (f := Ideal.service) served) provides)
  simp only [Quod.Datum.Instance.wellFormed, Bool.and_eq_true] at formed
  rw [Catalogue.answers, HashRule.answers_of_owner _ (by rw [HashRule.owner, found]; rfl)]
  exact HashRule.isSome_answer _ formed.1.2 inside (is ▸ own)

/-- **There is a run of the verifier in the game in which the services answer as the functions that
the deployment names**, from each state whose answers are those of these functions, as is the first
one (`Assembly.agrees_initial`). The services of the catalogue can follow any function, and the
verifier asks nothing else. -/
theorem _root_.Quod.Datum.Instance.exists_run (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (runs : a.model.runsCode false deployed.naturals deployed.verifier = true)
    (follows : catalogue.FollowsAny)
    (asks : ∀ key ∈ deployed.verifier.signature.interface.keys,
      key ∈ a.model.ideals.flatMap (·.provides)) {first : a.model.world.State}
    (agrees : a.Agrees (catalogue.answers deployed.deployment a.model.interpretation) first)
    (values : List (Val a.model.interpretation.carrier)) :
    ∃ ended last, (ended, last) ∈
        support ((a.model.runs deployed.verifier deployed.naturals values).run first) ∧
      a.Agrees (catalogue.answers deployed.deployment a.model.interpretation) last :=
  Assembly.exists_run (Catalogue.valid_of_assembly meant)
    (Catalogue.followsAny_of_assembly follows meant)
    (Quod.Datum.Instance.answers formed meant) (asks_alone runs asks _ _) agrees

/-- **Every claim and every proof has a verdict** at an instance that a statement can be about,
where the services of the catalogue can follow any function and the verifier asks nothing else. -/
theorem _root_.Quod.Datum.Instance.RunsAt.exists_verdict (runs : deployed.RunsAt catalogue claim a)
    (follows : catalogue.FollowsAny)
    (asks : ∀ key ∈ deployed.verifier.signature.interface.keys,
      key ∈ a.model.ideals.flatMap (·.provides))
    {bytes : List UInt8} {stated : El a.model.interpretation.carrier claim}
    (read : readValue a.model.interpretation.formats deployed.deployment.choices.format claim
      bytes = some (stated, [])) (proof : List UInt8) :
    (deployed.verdict catalogue bytes proof).isSome := by
  obtain ⟨ended, last, possible, agrees⟩ := Quod.Datum.Instance.exists_run runs.formed runs.meant
    runs.verifies.1 follows asks
    (Assembly.agrees_initial (Catalogue.valid_of_assembly runs.meant) _)
    (encodeAll a.model.interpretation.carrier _ (deployed.given stated proof))
  rw [Quod.Datum.Instance.verdict_of_run runs.formed runs.meant runs.verifies asks read possible
    agrees]
  exact Option.isSome_iff_ne_none.mpr
    (runs.total (deployed.given stated proof) _ (ended, last) possible)

/-- **There is a verdict for the bytes of a claim and for no other bytes**, whatever is given as the
proof, under the same premises. -/
theorem _root_.Quod.Datum.Instance.RunsAt.verdict_isSome_iff
    (runs : deployed.RunsAt catalogue claim a) (follows : catalogue.FollowsAny)
    (asks : ∀ key ∈ deployed.verifier.signature.interface.keys,
      key ∈ a.model.ideals.flatMap (·.provides)) (bytes proof : List UInt8) :
    (deployed.verdict catalogue bytes proof).isSome ↔
      ∃ stated : El a.model.interpretation.carrier claim,
        readValue a.model.interpretation.formats deployed.deployment.choices.format claim bytes =
          some (stated, []) := by
  refine ⟨fun given => ?_, fun ⟨_, read⟩ => runs.exists_verdict follows asks read proof⟩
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
