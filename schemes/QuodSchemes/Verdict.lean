module

public import Demonstrandum.Publication.Verdict
public import QuodLibrary.Catalogue
public import QuodLibrary.Transport.Answers

/-!
# The verdicts of the instances of the library

At the library's catalogue the laws of a verdict need no premise of the catalogue or of what a
verifier asks:

- there is a run of the verifier in the game in which each answer that it is given is that of the
  functions that the deployment names, from the first state (`exists_run`), and from each other in
  which the hashes hold no other answer to what it asks there (`exists_run_iff`). Such a run ends
  with the verdict of the instance (`Quod.Datum.Instance.verdict_of_run`);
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

/-- **The services of the library remember what they answered, and are free where they answered
nothing.** -/
theorem catalogue_remembers : catalogue.Remembers := by
  intro unit listed use capacity placed means v I services served
  simp only [catalogue, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact Transport.remembers I means served
  · cases ((arithmetic_supplies (capacity := capacity) means).1 I).symm.trans served
    exact fun _ inside => absurd inside List.not_mem_nil

section Runs

variable (formed : deployed.wellFormed catalogue = true)
  (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
    some ⟨v, a⟩)
  (runs : a.model.runsCode false deployed.naturals deployed.verifier = true)
  (values : List (Val a.model.interpretation.carrier))

include formed meant runs

/-- **There is a run of the verifier in the game in which each answer that it is given is that of
the functions that the deployment names** from each state in which the hashes hold no other answer
to what the verifier asks when it runs at these functions, and from no other state. -/
theorem exists_run_iff {first : a.model.world.State} :
    (∃ ended log last, (.ok (ended, log), last) ∈ support ((a.model.logged deployed.verifier
        deployed.naturals values).run first) ∧
      ∀ entry ∈ log, catalogue.answers deployed.deployment a.model.interpretation entry.1 =
        some entry.2) ↔
      ∀ ended log, (meaning a.model.interpretation deployed.verifier deployed.naturals
          values).logged.answered (catalogue.answers deployed.deployment a.model.interpretation) =
            some (.ok (ended, log)) →
        ∀ entry ∈ log, ∀ held, a.Holds entry.1 held first → held = entry.2 :=
  Quod.Datum.Instance.exists_run_iff formed meant runs catalogue_remembers
    (asks_services formed meant runs) values

/-- **From the first state of a game there is a run of the verifier in which each answer that it is
given is that of the functions that the deployment names**, since the hashes hold no answer
there. -/
theorem exists_run :
    ∃ ended log last, (.ok (ended, log), last) ∈ support ((a.model.logged deployed.verifier
        deployed.naturals values).run a.model.world.initial) ∧
      ∀ entry ∈ log, catalogue.answers deployed.deployment a.model.interpretation entry.1 =
        some entry.2 :=
  Quod.Datum.Instance.exists_run formed meant runs catalogue_remembers
    (asks_services formed meant runs) values

end Runs

/-- **At every published instance, every claim and every proof has a verdict.** Bytes that are no
claim have none. -/
theorem verdict_isSome_iff (runs : deployed.RunsAt catalogue claim a) (bytes proof : List UInt8) :
    (deployed.verdict catalogue bytes proof).isSome ↔
      ∃ stated : El a.model.interpretation.carrier claim,
        readValue a.model.interpretation.formats deployed.deployment.choices.format claim bytes =
          some (stated, []) :=
  runs.verdict_isSome_iff catalogue_remembers
    (asks_services runs.formed runs.meant runs.verifies.1) bytes proof

end

end QuodSchemes
