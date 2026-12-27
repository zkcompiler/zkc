module

public import Demonstrandum.Bridge.World.Answers
public import Demonstrandum.Publication.Services
public import Demonstrandum.Statement.Published.Verdict
import Demonstrandum.Bridge.Opening.Names
import Demonstrandum.Bridge.World.Ownership

/-!
# The verdict of an instance and the run of its game

The game of an instance runs the verifier in the world of a model, where a hash is a random
function. Whoever holds the instance runs the same code with the function that the deployment names
in its place, and gets the verdict of the instance (`Instance.verdict`).

**The function is the one difference** (`Instance.verdict_of_run`): a run of the verifier in the
game, at the tag of the instance and from whatever state, ends with the verdict of the instance
where each answer that the verifier was given is that of the named functions. The log of the run
says what it was given (`Model.logged`), and the run is the one that the game has, with a log beside
it (`Model.runs_eq_logged`). What the services answered to a player before the run counts where the
verifier asks for it too, and nowhere else. Of a run in which the verifier performs an operation
that the named functions do not answer, such as a draw of a value, the law says nothing.

**There is such a run** from each state in which the services hold no other answer to what the
verifier asks when it runs at the named functions, and from no other state
(`Instance.exists_run_iff`). In the first state of a game they hold none (`Instance.exists_run`). A
run in which the verifier is given an answer of another function may end with another verdict.

**Every claim and every proof has a verdict** (`Instance.RunsAt.verdict_isSome_iff`), and no other
bytes in the place of a claim have one: every run of the verifier in the game ends with an
acceptance or a rejection, and so does one in which the services answer as the named functions. The
bytes of a claim are what the format of the deployment writes of a value
(`Instance.isClaim_iff`), so each claim has one sequence of bytes.

These laws rest on some of the catalogue, which hold at every catalogue by the laws of its units:

- the services of a deployment remember what they answered, and are free where they answered nothing
  (`Catalogue.remembers_of_assembly`);
- a verifier that a deployment carries asks operations of the services alone
  (`Catalogue.asks_services`). The named functions answer all of these, since the instance is well
  formed (`Instance.answers`);
- the formats of the primitive types read back what they write and accept nothing else
  (`Catalogue.formats_of_assembly`).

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

/-- **A run of the verifier in the game ends with the verdict of the instance, where each answer
that the verifier was given is that of the functions that the deployment names**, from whatever
state. The run is at the tag of the instance, and the instance has what one with a verdict has
(`Instance.of_verdict`). Where the verifier performs an operation that these functions do not
answer, such as a draw of a value, nothing is said of the run. -/
theorem _root_.Quod.Datum.Instance.verdict_of_run (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (verifies : a.model.IsProgram deployed.verifier deployed.naturals [.bytes, claim, .bytes]
      (.tuple []))
    {bytes : List UInt8} {stated : El a.model.interpretation.carrier claim}
    (read : readValue a.model.interpretation.formats deployed.deployment.choices.format claim
      bytes = some (stated, [])) {proof : List UInt8} {first last : a.model.world.State}
    {ended : Except Ending (Val a.model.interpretation.carrier)}
    {log : Log a.model.interpretation}
    (possible : (.ok (ended, log), last) ∈ support ((a.model.logged deployed.verifier
      deployed.naturals (encodeAll a.model.interpretation.carrier _
        (deployed.given stated proof))).run first))
    (named : ∀ entry ∈ log, catalogue.answers deployed.deployment a.model.interpretation entry.1 =
      some entry.2) :
    deployed.verdict catalogue bytes proof = verdict ended := by
  have goes := Execution.answered_of_logged a.model.services possible named
  have ends := (Process.answered_logged _ _).trans (congrArg (Option.map _) goes)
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

section Runs

variable (formed : deployed.wellFormed catalogue = true)
  (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
    some ⟨v, a⟩)
  (runs : a.model.runsCode false deployed.naturals deployed.verifier = true)
  (values : List (Val a.model.interpretation.carrier))

include formed meant runs

/-- **There is a run of the verifier in the game in which each answer that it is given is that of
the functions that the deployment names** from each state in which the services hold no other answer
to what the verifier asks when it runs at these functions, and from no other state. -/
theorem _root_.Quod.Datum.Instance.exists_run_iff {first : a.model.world.State} :
    (∃ ended log last, (.ok (ended, log), last) ∈ support ((a.model.logged deployed.verifier
        deployed.naturals values).run first) ∧
      ∀ entry ∈ log, catalogue.answers deployed.deployment a.model.interpretation entry.1 =
        some entry.2) ↔
      ∀ ended log, (meaning a.model.interpretation deployed.verifier deployed.naturals
          values).logged.answered (catalogue.answers deployed.deployment a.model.interpretation) =
            some (.ok (ended, log)) →
        ∀ entry ∈ log, ∀ held, a.Holds entry.1 held first → held = entry.2 := by
  have valid := Catalogue.valid_of_assembly meant
  have keeps := Catalogue.remembers_of_assembly meant
  have only := Assembly.asks_alone runs
    (Catalogue.asks_services meant (Bool.and_eq_true_iff.mp formed).2) deployed.naturals values
  constructor
  · rintro ⟨ended, log, last, possible, named⟩ _ _ goes
    cases (Execution.answered_of_logged a.model.services possible named).symm.trans goes
    exact (Assembly.exists_logged_iff valid keeps only goes).mp ⟨last, possible⟩
  · intro free
    obtain ⟨ended, log, goes⟩ :=
      Process.exists_answered (Quod.Datum.Instance.answers formed meant) only
    obtain ⟨last, possible⟩ :=
      (Assembly.exists_logged_iff valid keeps only goes).mpr (free ended log goes)
    exact ⟨ended, log, last, possible, Process.answers_of_logged goes⟩

/-- **From the first state of a game there is a run of the verifier in which each answer that it is
given is that of the functions that the deployment names**, since the services hold no answer
there. -/
theorem _root_.Quod.Datum.Instance.exists_run :
    ∃ ended log last, (.ok (ended, log), last) ∈ support ((a.model.logged deployed.verifier
        deployed.naturals values).run a.model.world.initial) ∧
      ∀ entry ∈ log, catalogue.answers deployed.deployment a.model.interpretation entry.1 =
        some entry.2 :=
  (Quod.Datum.Instance.exists_run_iff formed meant runs values).mpr
    fun _ _ _ _ _ _ holds => absurd holds (Assembly.not_holds_initial
      (Catalogue.valid_of_assembly meant) (Catalogue.remembers_of_assembly meant) _ _)

end Runs

/-- **Every claim and every proof has a verdict** at an instance that a statement can be about. -/
theorem _root_.Quod.Datum.Instance.RunsAt.exists_verdict (runs : deployed.RunsAt catalogue claim a)
    {bytes : List UInt8} {stated : El a.model.interpretation.carrier claim}
    (read : readValue a.model.interpretation.formats deployed.deployment.choices.format claim
      bytes = some (stated, [])) (proof : List UInt8) :
    (deployed.verdict catalogue bytes proof).isSome := by
  obtain ⟨ended, log, last, possible, named⟩ := Quod.Datum.Instance.exists_run runs.formed
    runs.meant runs.verifies.1
    (encodeAll a.model.interpretation.carrier _ (deployed.given stated proof))
  rw [Quod.Datum.Instance.verdict_of_run runs.formed runs.meant runs.verifies read possible named]
  exact Option.isSome_iff_ne_none.mpr (runs.total (deployed.given stated proof) _ (ended, last)
    (a.model.mem_support_runs _ _ _ possible))

/-- **Bytes are those of a claim of an instance**: the format of its deployment reads them as a
value of the claim's type, at the formats that the catalogue gives the primitive types. -/
@[expose] def _root_.Quod.Datum.Instance.IsClaim (catalogue : Catalogue) (deployed : Instance)
    (claim : GroundTy) (bytes : List UInt8) : Prop :=
  ∃ (v : Vocabulary) (a : Assembly v),
    catalogue.assembly deployed.deployment.choices deployed.deployment.capacity = some ⟨v, a⟩ ∧
      ∃ stated : El a.model.interpretation.carrier claim,
        readValue a.model.interpretation.formats deployed.deployment.choices.format claim bytes =
          some (stated, [])

/-- **The bytes of a claim are what the format of the deployment writes of a value**, where the type
of the claim is one of data. -/
theorem _root_.Quod.Datum.Instance.isClaim_iff
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩) (data : claim.isData = true) {bytes : List UInt8} :
    deployed.IsClaim catalogue claim bytes ↔
      ∃ stated : El a.model.interpretation.carrier claim, bytes =
        writeValue a.model.interpretation.formats deployed.deployment.choices.format claim
          stated := by
  obtain ⟨back, canonical⟩ :=
    Catalogue.formats_of_assembly meant deployed.deployment.choices.format
  constructor
  · rintro ⟨_, _, again, stated, read⟩
    cases meant.symm.trans again
    exact ⟨stated, (readValue_canonical _ _ canonical claim bytes stated [] read).trans
      (List.append_nil _)⟩
  · rintro ⟨stated, rfl⟩
    have read := readValue_writeValue _ _ back claim data stated []
    exact ⟨v, a, meant, stated, by rwa [List.append_nil] at read⟩

/-- **There is a verdict for the bytes of a claim and for no other bytes**, whatever is given as the
proof. -/
theorem _root_.Quod.Datum.Instance.RunsAt.verdict_isSome_iff
    (runs : deployed.RunsAt catalogue claim a) (bytes proof : List UInt8) :
    (deployed.verdict catalogue bytes proof).isSome ↔ deployed.IsClaim catalogue claim bytes := by
  constructor
  · intro given
    unfold Quod.Datum.Instance.verdict at given
    rw [ite_eq_left runs.formed, runs.meant, runs.verifies.2.2.1] at given
    simp only [ite_eq_left runs.verifies] at given
    split at given
    · next stated read => exact ⟨v, a, runs.meant, stated, read⟩
    · cases given
  · rintro ⟨_, _, meant, _, read⟩
    cases runs.meant.symm.trans meant
    exact runs.exists_verdict read proof

/-- **What has a verdict at an instance of which soundness is published**: the bytes of a claim,
with whatever bytes in the place of a proof, and nothing else. -/
theorem _root_.Quod.Datum.Instance.Sound.verdict_isSome_iff {types : Carriers} {witness : GroundTy}
    {relation : Relates types claim witness} {bound : Budget → ENNReal}
    (sound : deployed.Sound catalogue types claim witness relation bound)
    (bytes proof : List UInt8) :
    (deployed.verdict catalogue bytes proof).isSome ↔ deployed.IsClaim catalogue claim bytes := by
  obtain ⟨_, _, runs, -⟩ := sound.bounded
  exact runs.verdict_isSome_iff bytes proof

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
