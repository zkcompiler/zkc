module

public import Demonstrandum.Publication.Verdict
public import QuodLibrary.Catalogue
public import QuodLibrary.Transport.Answers

/-!
# The verdicts of the instances of the library

At the library's catalogue the laws of a verdict need no premise of the catalogue or of what a
verifier asks:

- a run of the verifier in the game ends with the verdict where every answer that the hashes hold at
  its end, those given before the run included, is that of the functions that the deployment names
  (`verdict_of_run`), and there is such a run from the first state (`exists_run`);
- what a published statement asks of an instance (`Quod.Datum.Instance.RunsAt`) is enough for a
  verdict of every claim and every proof (`verdict_isSome_iff`).

A verifier that a deployment carries asks the hash of the line, and by its wrapper nothing else but
queries of a kind of commitment, which no unit of the catalogue declares (`asks_services`). So it
draws no value of its own, and the function that the deployment names answers all that it asks.
-/

namespace QuodSchemes

open Quod.Datum Demonstrandum QuodLibrary OracleSpec OracleComp

public section

variable {deployed : Quod.Datum.Instance} {v : Vocabulary} {claim : GroundTy} {a : Assembly v}

/-- The arithmetic has no service, declares no kind of commitment and makes no verifier. -/
theorem arithmetic_supplies {capacity : Nat} {use : UnitUse} {placed : PlacedUnit}
    (means : Arithmetic.meaning use capacity = some placed) :
    (∀ {v : Vocabulary} (I : Interpretation v), placed.services I = some []) ∧
      placed.declarations.owned.kinds = [] ∧
      ∀ purpose format verifier, placed.carries purpose format verifier = false := by
  unfold Arithmetic.meaning at means
  split at means
  · split at means <;> cases means
    exact ⟨fun _ => rfl, rfl, fun _ _ _ => rfl⟩
  · cases means

/-- What a use of the library supplies is the transport at a width or the arithmetic. -/
theorem place_cases {capacity : Nat} {use : UnitUse} {placed : PlacedUnit}
    (places : catalogue.place capacity use = some placed) :
    (∃ width, placed = Transport.placed width capacity use.key) ∨
      Arithmetic.meaning use capacity = some placed := by
  obtain ⟨unit, has, means⟩ := Option.bind_eq_some_iff.mp places
  have listed := List.mem_of_find?_eq_some has
  simp only [catalogue, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · obtain ⟨width, -, is⟩ := Transport.placed_of_meaning means
    exact .inl ⟨width, is⟩
  · exact .inr means

/-- No unit of the library declares a kind of commitment. -/
theorem storeKeys_of_assembly {choices : DeploymentChoices} {capacity : Nat}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) : storeKeys v = [] := by
  obtain ⟨placed, found, -⟩ := Catalogue.placed_of_assembly means
  obtain ⟨rfl, -⟩ := Catalogue.services_of_assembly means found
  have none : (PlacedUnit.vocabulary placed).kinds = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun kind inside => ?_
    obtain ⟨data, among, own⟩ := List.mem_flatMap.mp (mem_orderBy.mp inside)
    obtain ⟨unit, there, rfl⟩ := List.mem_map.mp among
    obtain ⟨use, -, places⟩ := Catalogue.mem_placed found unit there
    rcases place_cases places with ⟨width, rfl⟩ | arithmetic
    · cases own
    · rw [(arithmetic_supplies arithmetic).2.1] at own
      cases own
  rw [storeKeys, none, List.flatMap_nil]

/-- **The verifier of an instance that is well formed asks the services alone**, where the model
runs it. -/
theorem asks_services (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (runs : a.model.runsCode false deployed.naturals deployed.verifier = true) :
    ∀ key ∈ deployed.verifier.signature.interface.keys,
      key ∈ a.model.ideals.flatMap (·.provides) := by
  intro key asked
  simp only [Model.runsCode, Bool.and_eq_true] at runs
  have carried := (Bool.and_eq_true_iff.mp formed).2
  unfold Catalogue.carries at carried
  split at carried
  · next purpose transport _ =>
    obtain ⟨unit, places, line⟩ := (Option.any_eq_true _ _).mp carried
    rcases place_cases places with ⟨width, rfl⟩ | arithmetic
    · have either := Transport.asks_of_isLine line runs.1.1 key asked
      simp only [Execution.covers, Bool.and_eq_true] at runs
      have served := List.contains_iff_mem.mp (List.all_eq_true.mp runs.2.2 key asked)
      rw [storeKeys_of_assembly meant, List.nil_append] at served
      simp only [Model.serviceKeys, List.mem_append, List.mem_singleton] at served
      rcases served with drawn | drawn | drawn | service
      · rcases either with rfl | ⟨_, rfl⟩ <;> cases drawn
      · rcases either with rfl | ⟨_, rfl⟩ <;> cases drawn
      · rcases either with rfl | ⟨_, rfl⟩ <;> cases drawn
      · exact service
    · rw [(arithmetic_supplies arithmetic).2.2] at line
      cases line
  · cases carried
  · cases carried

/-- **The services of the library can follow any function.** -/
theorem catalogue_followsAny : catalogue.FollowsAny := by
  intro unit listed use capacity placed means v I services served
  simp only [catalogue, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact Transport.followsAny I means served
  · cases ((arithmetic_supplies (capacity := capacity) means).1 I).symm.trans served
    exact fun _ inside => absurd inside List.not_mem_nil

/-- **A run of the verifier in the game ends with the verdict of the instance, where every answer
that the hashes hold at its end is that of the functions that the deployment names**, those given
before the run included. The run is at the tag of the instance. -/
theorem verdict_of_run (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (verifies : a.model.IsProgram deployed.verifier deployed.naturals [.bytes, claim, .bytes]
      (.tuple [])) {bytes : List UInt8} {stated : El a.model.interpretation.carrier claim}
    (read : readValue a.model.interpretation.formats deployed.deployment.choices.format claim
      bytes = some (stated, [])) {proof : List UInt8} {first last : a.model.world.State}
    {ended : Except Ending (Val a.model.interpretation.carrier)}
    (possible : (ended, last) ∈ support ((a.model.runs deployed.verifier deployed.naturals
      (encodeAll a.model.interpretation.carrier _ (deployed.given stated proof))).run first))
    (agrees : a.Agrees (catalogue.answers deployed.deployment a.model.interpretation) last) :
    deployed.verdict catalogue bytes proof = Demonstrandum.verdict ended :=
  Quod.Datum.Instance.verdict_of_run formed meant verifies (asks_services formed meant verifies.1)
    read possible agrees

/-- **There is a run of the verifier in the game in which the hashes answer as the functions that
the deployment names**, from each state whose answers are those of these functions, as is the first
one (`Assembly.agrees_initial`). -/
theorem exists_run (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (runs : a.model.runsCode false deployed.naturals deployed.verifier = true)
    {first : a.model.world.State}
    (agrees : a.Agrees (catalogue.answers deployed.deployment a.model.interpretation) first)
    (values : List (Val a.model.interpretation.carrier)) :
    ∃ ended last, (ended, last) ∈
        support ((a.model.runs deployed.verifier deployed.naturals values).run first) ∧
      a.Agrees (catalogue.answers deployed.deployment a.model.interpretation) last :=
  Quod.Datum.Instance.exists_run formed meant runs catalogue_followsAny
    (asks_services formed meant runs) agrees values

/-- **At every published instance, every claim and every proof has a verdict.** Bytes that are no
claim have none. -/
theorem verdict_isSome_iff (runs : deployed.RunsAt catalogue claim a) (bytes proof : List UInt8) :
    (deployed.verdict catalogue bytes proof).isSome ↔
      ∃ stated : El a.model.interpretation.carrier claim,
        readValue a.model.interpretation.formats deployed.deployment.choices.format claim bytes =
          some (stated, []) :=
  runs.verdict_isSome_iff catalogue_followsAny
    (asks_services runs.formed runs.meant runs.verifies.1) bytes proof

end

end QuodSchemes
