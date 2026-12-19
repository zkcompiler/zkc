module

public import Demonstrandum.Bridge.Goal.Deployed
import Demonstrandum.Bridge.World.RandomOracle
import Demonstrandum.Theory.Commitment.Players
import Demonstrandum.Theory.Interaction.Positional
import Demonstrandum.Theory.Line.Route
import Demonstrandum.Theory.Provider.Package

/-!
# The entry at a table of two services

The entry of a provider that is not trivial, in the form of the entry at a table of one service
(`OracleTable.trivialEntry`): a view of an assembly with two random functions, the line's hash
whose inputs are the keys of the line's table and the hash of the provider's primitive
(`ProviderTable`); the player built from a player of the game of soundness of a verifier, which
asks a cell of the line for each operation of the line's service, the primitive for each
operation of the second service, and draws for each sample (`ProviderTable.toProvider`); and
the route from that game to the non-interactive game of the interaction compiled by the provider
over a hearing of wire messages and their line, with the primitive answered by its random
function (`ProviderTable.providerEntry`).

The line is a line of what is on the wire, as the code's cells are: a hearing of wire messages
gives the compiled interaction's transcripts, and where it reads the compiled hearing by
position the route of the reading carries its game onto the committed game
(`Provider.wireRoute`). The compiled interaction over its own hearing and a line of heard values
is the instance at the compiled hearing itself.

The route takes one comparison of the verifier's run, where the entry at a table of one service
takes an equation: from the state of any two caches, the run of the verifier at what a player
gives accepts at most as often as the hearing of wire messages, replayed on the line at
what is read of the proof, reaches a transcript that the compiled decision accepts in the world
of the primitive at the second cache (`Provider.wireAccepts`). Code may reject where the theory
accepts, and that loses the player nothing. The comparison is the law of a unit's code; it is a
hypothesis here, not part of the entry. The class of the primitive's queries is apart from the
class of the cells, so that each is counted at its own charge.

The entry is proved as the entry at a table of one service is (`ProviderTable.provider_entry_le`),
with each operation carried by the step of its service (`ProviderTable.step`): the line's
service and the samples as at a table of one service, and the primitive's service by its own
step (`ProviderTable.hash_step`), which is the step of that service at its place in the
installation.

Code that a verifier runs is carried by the same two steps in the model's world
(`ProviderTable.run_line_bind`, `ProviderTable.run_hash_bind`): an operation of a service is
answered by that service's random function from its own cache, and the other cache is as it
was. The law of a unit's code is proved from them.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- A view of a concrete assembly with two random functions: the line's hash, asked at the keys
of the line's table, and the hash of a provider's primitive. A proof uses this view by equality
with the model selected in the statement. -/
structure ProviderTable (v : Vocabulary) (X Seed A D : Type) where
  library : Library v
  sampling : Sampling library.interpretation
  lineName : Key
  lineCharge : Key
  linePorts : List PortName
  linePort : Ideal.Port library.interpretation (linePorts.map (·.operation)) X Seed
  hashName : Key
  hashCharge : Key
  hashPorts : List PortName
  hashPort : Ideal.Port library.interpretation (hashPorts.map (·.operation)) A D

namespace ProviderTable

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [SampleableType D] (a : ProviderTable v X Seed A D)

/-- The service of the line's hash. -/
def lineService : Ideal.Recipe a.library.interpretation :=
  .oracle a.lineName a.lineCharge a.linePorts a.linePort

/-- The service of the primitive's hash. -/
def hashService : Ideal.Recipe a.library.interpretation :=
  .oracle a.hashName a.hashCharge a.hashPorts a.hashPort

/-- The assembly of the view: the line's service, then the primitive's. -/
def assembly : Assembly v := ⟨a.library, a.sampling, [a.lineService, a.hashService]⟩

abbrev model := a.assembly.model

/-- The state of the model at a cache of the line's hash and a cache of the primitive's. -/
def state (lineCache : (X →ₒ Seed).QueryCache) (hashCache : (A →ₒ D).QueryCache) :
    a.model.world.State :=
  a.model.state [] [] (lineCache, hashCache, ())

abbrev PlayerSpec := restrict a.model.interpretation (within a.model.asked)

/-- What the built player asks: draws and the primitive, beside the line's table. -/
abbrev Oracles (X Seed A D : Type) := (unifSpec + (A →ₒ D)) + Table X Seed

/-- An operation that the model's player asks and that neither service provides is a sample. -/
theorem paid_or_sample (op : Operation a.model.interpretation)
    (asked : within a.model.asked op = true)
    (unpaid : ¬ within (a.linePorts.map (·.operation)) op = true)
    (unhashed : ¬ within (a.hashPorts.map (·.operation)) op = true) :
    within [Core.sample.key] op = true := by
  change within (Core.sample.key :: (a.linePorts.map (·.operation) ++
    (a.hashPorts.map (·.operation) ++ []))) op = true at asked
  simp only [within, List.contains_cons, List.append_nil, List.contains_append, Bool.or_eq_true,
    List.contains_nil, Bool.or_false] at asked unpaid unhashed ⊢
  rcases asked with sample | line | hash
  · exact sample
  · exact absurd line unpaid
  · exact absurd hash unhashed

/-- The handler of the built player: an operation of the line's service asks the cell at its
input, an operation of the primitive's service asks the primitive at its input, and a sample
draws. -/
noncomputable def handler :
    QueryImpl a.PlayerSpec (StateT Unit (OracleComp (Oracles X Seed A D))) :=
  ⟨fun op =>
    if paid : within (a.linePorts.map (·.operation)) op.val = true then
      let input := a.linePort.project ⟨op.val, paid⟩
      liftM (cast input.property <$>
        (liftM ((Oracles X Seed A D).query (.inr input.val)) :
          OracleComp (Oracles X Seed A D) Seed))
    else if hashed : within (a.hashPorts.map (·.operation)) op.val = true then
      let input := a.hashPort.project ⟨op.val, hashed⟩
      liftM (cast input.property <$>
        (liftM ((Oracles X Seed A D).query (.inl (.inr input.val))) :
          OracleComp (Oracles X Seed A D) D))
    else
      liftM (liftComp ((a.sampling.samples.handler
        ⟨op.val, a.paid_or_sample op.val op.property paid hashed⟩).run' ())
          (Oracles X Seed A D))⟩

/-- **The player built by the entry at a table of two services**: the given player with each
operation answered by the handler, giving what its submission reads as, with no value heard
where the proof reads as none. -/
noncomputable def toProvider {Claim Message : Type} {B : Type}
    (read : B → Claim × Option (List Message)) (player : Unit → OracleComp a.PlayerSpec B) :
    Unit → OracleComp (Oracles X Seed A D) (Claim × List Message × Unit) :=
  fun input => (fun submitted => ((read submitted).1, ((read submitted).2.getD []), ())) <$>
    translated a.handler () player input

/-- The budget that the built player keeps to: the cells of the line at the charge of the line's
hash, the queries of the primitive at the charge of its hash, and nothing else. It gives the two
classes their two numbers where the primitive's class is apart from the line's cells; under one
name it gives both the number of the line's cells. -/
def counts (hashed : Key) (budget : Budget) : Budget :=
  fun key => if key = cells then budget a.lineCharge
    else if key = hashed then budget a.hashCharge else 0

/-- The state of the model at a state of the world of the built player's game: the cache of the
primitive's hash, and the line's table as the cache of the line's hash. -/
def carry (state : Unit × ((A →ₒ D).QueryCache × (Table X Seed).QueryCache)) :
    a.model.world.State :=
  a.state (OracleTable.project id state.2.2) state.2.1

end ProviderTable

variable {ι : Type} {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload : Label → Type} {Claim View Output X : Type} [DecidableEq X]
  [DecidableEq Label] [∀ type, SampleableType (Coin type)]

/-- **The acceptance of a compiled interaction replayed on a line of wire messages**, at a
cache of the line's hash and a state of the primitive's world: where the proof reads as wire
messages, a hearing of them that gives the compiled interaction's transcripts replayed at the
cells of their line, with the coins of each block drawn from its cell, and the compiled decision
run in the world of the primitive at the transcript; no message read is a rejection. -/
noncomputable def Provider.wireAccepts {τ Wire : Type} {prim : OracleSpec.{0, 0} ι}
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (wire : Claim → Hearing Wire CoinType Coin ((View × Handles Label Com) × P.Opened))
    (line : Line Claim Wire X) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (input : Claim × Option (List Wire))
    (lineCache : (X →ₒ drawing.Seed).QueryCache) (worldState : τ) : ProbComp Bool :=
  match input.2 with
  | none => pure false
  | some said => do
    let replayed ← (replay drawing.draw
      (fun before => (X →ₒ drawing.Seed).randomOracle (line.write (input.1, before)))
      (wire input.1) [] said).run' lineCache
    match replayed with
    | none => pure false
    | some (_, transcript) =>
      (P.verdict most names world (fun _ => False) worldState input.1 [] transcript ()).run'
        worldState

end

public section

namespace ProviderTable

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [SampleableType D] (a : ProviderTable v X Seed A D)

/-- The handler at an operation of the line's service asks the cell at its input. -/
theorem handler_paid (op : Operation a.model.interpretation)
    (asked : within a.model.asked op = true)
    (paid : within (a.linePorts.map (·.operation)) op = true) :
    a.handler ⟨op, asked⟩ = liftM (cast (a.linePort.project ⟨op, paid⟩).property <$>
      (liftM ((Oracles X Seed A D).query (.inr (a.linePort.project ⟨op, paid⟩).val)) :
        OracleComp (Oracles X Seed A D) Seed)) :=
  dite_eq_left paid

/-- The handler at an operation of the primitive's service that the line's service does not
provide asks the primitive at its input. -/
theorem handler_hashed (op : Operation a.model.interpretation)
    (asked : within a.model.asked op = true)
    (unpaid : ¬ within (a.linePorts.map (·.operation)) op = true)
    (hashed : within (a.hashPorts.map (·.operation)) op = true) :
    a.handler ⟨op, asked⟩ = liftM (cast (a.hashPort.project ⟨op, hashed⟩).property <$>
      (liftM ((Oracles X Seed A D).query (.inl (.inr (a.hashPort.project ⟨op, hashed⟩).val))) :
        OracleComp (Oracles X Seed A D) D)) :=
  (dite_eq_right unpaid).trans (dite_eq_left hashed)

/-- The handler at an operation of the line's service asks one cell and answers by it. -/
theorem handler_paid_asks (op : Operation a.model.interpretation)
    (asked : within a.model.asked op = true)
    (paid : within (a.linePorts.map (·.operation)) op = true) :
    ∃ (input : X) (answer : Seed → a.PlayerSpec.Range ⟨op, asked⟩), ∀ state,
      (a.handler ⟨op, asked⟩).run state = (fun seed => (answer seed, state)) <$>
        (liftM ((Oracles X Seed A D).query (.inr input)) : OracleComp (Oracles X Seed A D) Seed) :=
  ⟨_, cast (a.linePort.project ⟨op, paid⟩).property, fun state => by
    rw [a.handler_paid op asked paid]
    erw [StateT.run_monadLift, monadLift_self]
    rfl⟩

/-- The handler at an operation of the primitive's service that the line's service does not
provide asks the primitive once and answers by it. -/
theorem handler_hashed_asks (op : Operation a.model.interpretation)
    (asked : within a.model.asked op = true)
    (unpaid : ¬ within (a.linePorts.map (·.operation)) op = true)
    (hashed : within (a.hashPorts.map (·.operation)) op = true) :
    ∃ (input : A) (answer : D → a.PlayerSpec.Range ⟨op, asked⟩), ∀ state,
      (a.handler ⟨op, asked⟩).run state = (fun digest => (answer digest, state)) <$>
        (liftM ((Oracles X Seed A D).query (.inl (.inr input))) :
          OracleComp (Oracles X Seed A D) D) :=
  ⟨_, cast (a.hashPort.project ⟨op, hashed⟩).property, fun state => by
    rw [a.handler_hashed op asked unpaid hashed]
    erw [StateT.run_monadLift, monadLift_self]
    rfl⟩

/-- A sample of the built player's handler, in the world of the primitive beside the line's
table, draws and leaves the state as it was. -/
theorem run_sample (noted : X → (A →ₒ D).QueryCache → (A →ₒ D).QueryCache) {α : Type}
    (draws : ProbComp α) (state : (A →ₒ D).QueryCache × (Table X Seed).QueryCache) :
    (simulateQ (tableWorld (drawsAnd (A →ₒ D).randomOracle) noted)
      ((liftM (liftComp draws (Oracles X Seed A D)) :
        StateT Unit (OracleComp (Oracles X Seed A D)) α).run ())).run state =
      (fun value => ((value, ()), state)) <$> draws := by
  simp only [StateT.run_monadLift, monadLift_self, bind_pure_comp, simulateQ_map,
    StateT.run_map, simulateQ_tableWorld_liftComp, Functor.map_map]

/-- **An operation of the primitive's service commutes with the map of caches**: an operation
that the line's service does not provide and the primitive's service does, answered by the
built player's handler in the world of the primitive's random function beside the line's table,
and then the caches carried to the model's state, is the model's step from the carried state.

The model's step of such an operation is the step of the primitive's service at its place in
the installation (`Assembly.service_step`, at the reference past the line's service), whose port
answers as the random function of the primitive at the cache of its place; the handler asks the
primitive at the port's projection of the operation, which the world of the game answers by the
same random function at the cache of the primitive, and leaves the line's table as it was. -/
theorem hash_step (valid : a.assembly.valid = true)
    (noted : X → (A →ₒ D).QueryCache → (A →ₒ D).QueryCache)
    (op : Operation a.model.interpretation) (asked : within a.model.asked op = true)
    (unpaid : ¬ within (a.linePorts.map (·.operation)) op = true)
    (hashed : within (a.hashPorts.map (·.operation)) op = true)
    (hashCache : (A →ₒ D).QueryCache) (lineCache : (Table X Seed).QueryCache) :
    (fun result => (result.1.1, a.carry (result.1.2, result.2))) <$>
        (simulateQ (tableWorld (drawsAnd (A →ₒ D).randomOracle) noted)
          ((a.handler ⟨op, asked⟩).run ())).run (hashCache, lineCache) =
      ((a.model.world.narrow a.model.asked_provided).handler ⟨op, asked⟩).run
        (a.carry ((), (hashCache, lineCache))) := by
  erw [World.narrow_handler]
  let ref : Ideal.Reference a.hashService.install a.model.ideals := .there _ (.here _)
  refine Eq.trans ?_ (Assembly.service_step valid ref op _ hashed [] []
    (OracleTable.project id lineCache, hashCache, ())).symm
  erw [a.hashPort.answer ⟨op, hashed⟩ hashCache]
  rw [show a.handler ⟨op, asked⟩ = _ from (dite_eq_right unpaid).trans (dite_eq_left hashed)]
  simp only [StateT.run_monadLift, monadLift_self, bind_pure_comp, simulateQ_map,
    simulateQ_spec_query, StateT.run_map, Functor.map_map]
  erw [tableWorld_run_inl]
  simp only [drawsAnd, Functor.map_map]
  erw [Functor.map_map]
  rfl

/-- **Each operation commutes with the map of caches**, at a table of two services: an operation
of the line's service asks the cell at its input, as at a table of one service; one of the
primitive's service asks the primitive (`ProviderTable.hash_step`); a sample draws. The world's
notes of a cell leave the primitive's cache as it was. -/
theorem step (valid : a.assembly.valid = true)
    (noted : X → (A →ₒ D).QueryCache → (A →ₒ D).QueryCache)
    (keeps : ∀ key state, noted key state = state)
    (op : Operation a.model.interpretation) (asked : within a.model.asked op = true)
    (hashCache : (A →ₒ D).QueryCache) (lineCache : (Table X Seed).QueryCache) :
    (fun result => (result.1.1, a.carry (result.1.2, result.2))) <$>
        (simulateQ (tableWorld (drawsAnd (A →ₒ D).randomOracle) noted)
          ((a.handler ⟨op, asked⟩).run ())).run (hashCache, lineCache) =
      ((a.model.world.narrow a.model.asked_provided).handler ⟨op, asked⟩).run
        (a.carry ((), (hashCache, lineCache))) := by
  by_cases paid : within (a.linePorts.map (·.operation)) op = true
  · erw [World.narrow_handler]
    let ref : Ideal.Reference a.lineService.install a.model.ideals := .here _
    let x := (a.linePort.project ⟨op, paid⟩).val
    refine Eq.trans ?_ (Assembly.service_step valid ref op _ paid [] []
      (OracleTable.project id lineCache, hashCache, ())).symm
    erw [a.linePort.answer ⟨op, paid⟩ (OracleTable.project id lineCache)]
    erw [← randomOracle_run_map (OracleTable.project id) x x (fun _ => rfl)
      (fun table seed => OracleTable.project_store id Function.injective_id table x seed)
      lineCache]
    rw [show a.handler ⟨op, asked⟩ = _ from dite_eq_left paid]
    simp only [StateT.run_monadLift, monadLift_self, bind_pure_comp, simulateQ_map,
      simulateQ_spec_query, StateT.run_map, Functor.map_map]
    erw [tableWorld_run_inr, Functor.map_map, Functor.map_map]
    simp only [keeps]
    rfl
  · by_cases hashed : within (a.hashPorts.map (·.operation)) op = true
    · exact a.hash_step valid noted op asked paid hashed hashCache lineCache
    · erw [World.narrow_handler]
      have own := a.paid_or_sample op asked paid hashed
      refine Eq.trans ?_ (a.model.sample_step op _ own [] []
        (OracleTable.project id lineCache, hashCache, ())).symm
      rw [show a.handler ⟨op, asked⟩ = _ from (dite_eq_right paid).trans (dite_eq_right hashed)]
      erw [run_sample, Functor.map_map]
      rfl

/-- **A step of code at the line's service**: code that performs an operation of the line's
service and goes on runs, from the state of two caches, as the random function of the line
answers at the port's reading of the operation from the first cache, and then as what follows
from the cache that it leaves, with the primitive's cache as it was. -/
theorem run_line_bind (valid : a.assembly.valid = true) (op : Operation a.model.interpretation)
    (paid : within (a.linePorts.map (·.operation)) op = true) {α : Type}
    (rest : El a.model.interpretation.carrier op.reply → Process a.model.interpretation α)
    (lineCache : (X →ₒ Seed).QueryCache) (hashCache : (A →ₒ D).QueryCache) :
    (Execution.run a.model.services (perform op >>= rest)).run (a.state lineCache hashCache) =
      ((X →ₒ Seed).randomOracle (a.linePort.project ⟨op, paid⟩).val).run lineCache >>=
        fun answer => (Execution.run a.model.services
          (rest (cast (a.linePort.project ⟨op, paid⟩).property answer.1))).run
            (a.state answer.2 hashCache) := by
  let ref : Ideal.Reference a.lineService.install a.model.ideals := .here _
  refine (Assembly.run_service_bind valid ref op paid rest [] [] (lineCache, hashCache, ())).trans
    ?_
  erw [a.linePort.answer ⟨_, paid⟩ lineCache, bind_map_left]
  rfl

/-- **A step of code at the primitive's service**: code that performs an operation of the
primitive's service and goes on runs, from the state of two caches, as the random function of
the primitive answers at the port's reading of the operation from the second cache, and then as
what follows from the cache that it leaves, with the line's cache as it was. -/
theorem run_hash_bind (valid : a.assembly.valid = true) (op : Operation a.model.interpretation)
    (hashed : within (a.hashPorts.map (·.operation)) op = true) {α : Type}
    (rest : El a.model.interpretation.carrier op.reply → Process a.model.interpretation α)
    (lineCache : (X →ₒ Seed).QueryCache) (hashCache : (A →ₒ D).QueryCache) :
    (Execution.run a.model.services (perform op >>= rest)).run (a.state lineCache hashCache) =
      ((A →ₒ D).randomOracle (a.hashPort.project ⟨op, hashed⟩).val).run hashCache >>=
        fun answer => (Execution.run a.model.services
          (rest (cast (a.hashPort.project ⟨op, hashed⟩).property answer.1))).run
            (a.state lineCache answer.2) := by
  let ref : Ideal.Reference a.hashService.install a.model.ideals := .there _ (.here _)
  refine (Assembly.run_service_bind valid ref op hashed rest [] []
    (lineCache, hashCache, ())).trans ?_
  erw [a.hashPort.answer ⟨_, hashed⟩ hashCache, bind_map_left]
  rfl

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- Draws lifted beside the primitive and the line's table ask neither: lifted beside the
primitive they ask it nothing (`isQueryBoundP_liftComp_left`), and lifted beside the cells
after that they ask no cell (`IsQueryBoundP.liftComp_cells`), the one lift being the two in turn.
-/
theorem isQueryBoundP_liftComp_draws (counted : (ℕ ⊕ A) ⊕ X → Prop) [DecidablePred counted]
    (free : ∀ n, ¬ counted (.inl (.inl n))) {α : Type} (computation : ProbComp α) :
    IsQueryBoundP (liftComp computation (Oracles X Seed A D)) counted 0 := by
  have twice : liftComp computation (Oracles X Seed A D) =
      liftComp (liftComp computation (unifSpec + (A →ₒ D))) (Oracles X Seed A D) := by
    rw [liftComp_liftComp_eq_mapLens, liftComp_eq_mapLens_liftLens]
    rfl
  have beside := isQueryBoundP_liftComp_left (others := A →ₒ D)
    (fun index => decide (counted (.inl index)) = true) (by simpa using free) computation
  have lifted := IsQueryBoundP.liftComp_cells (K := X) (Seed := Seed)
    (counted := fun index => decide (counted (.inl index))) (fun index => decide (counted index))
    (fun _ => rfl) beside
  rw [twice]
  simpa using lifted

/-- An operation answered by the built player's handler asks at most one oracle of a class: the
line's cells only at an operation of the line's service, and the primitive only at an operation
of the primitive's service that the line's service does not provide. -/
theorem handler_isQueryBoundP (counted : (ℕ ⊕ A) ⊕ X → Prop) [DecidablePred counted]
    (free : ∀ n, ¬ counted (.inl (.inl n)))
    (lineCounted : Bool) (hashCounted : Bool)
    (cell : ∀ key, counted (.inr key) → lineCounted = true)
    (hashOf : ∀ asked, counted (.inl (.inr asked)) → hashCounted = true)
    (op : Operation a.model.interpretation) (asked : within a.model.asked op = true) :
    ((a.handler ⟨op, asked⟩).run ()).IsQueryBoundP counted
      (if (lineCounted && within (a.linePorts.map (·.operation)) op) ||
        (hashCounted && within (a.hashPorts.map (·.operation)) op) then 1 else 0) := by
  by_cases paid : within (a.linePorts.map (·.operation)) op = true
  · rw [a.handler_paid op asked paid]
    erw [StateT.run_monadLift, monadLift_self, bind_pure_comp, isQueryBoundP_map_iff,
      isQueryBoundP_map_iff]
    refine (isQueryBoundP_query_iff _ _ _).2 fun counts => ?_
    simp [cell _ counts, paid]
  · by_cases hashed : within (a.hashPorts.map (·.operation)) op = true
    · rw [a.handler_hashed op asked paid hashed]
      erw [StateT.run_monadLift, monadLift_self, bind_pure_comp, isQueryBoundP_map_iff,
        isQueryBoundP_map_iff]
      refine (isQueryBoundP_query_iff _ _ _).2 fun counts => ?_
      simp [hashOf _ counts, hashed]
    · rw [show a.handler ⟨op, asked⟩ = _ from (dite_eq_right paid).trans (dite_eq_right hashed)]
      erw [StateT.run_monadLift, monadLift_self, bind_pure_comp, isQueryBoundP_map_iff]
      exact (isQueryBoundP_liftComp_draws counted free _).mono (Nat.zero_le _)

end ProviderTable

/-- The replay of a hearing at the cells of a table in a world that keeps another state beside
the table, at keys of the values heard: the replay at the table alone, with the other state kept
as it was. -/
theorem replay_tableWorld_at {κ σ K Seed Message CoinType Transcript : Type}
    {Coin : CoinType → Type} [DecidableEq K] [SampleableType Seed]
    {others : OracleSpec.{0, 0} κ} (world : QueryImpl others (StateT σ ProbComp))
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (key : List Message → K)
    (hearing : Hearing Message CoinType Coin Transcript) (before said : List Message)
    (state : σ) (table : (Table K Seed).QueryCache) :
    (replay draw (fun heard => tableWorld world (fun _ (state : σ) => state) (.inr (key heard)))
        hearing before said).run (state, table) =
      (fun result => (result.1, (state, result.2))) <$>
        (replay draw (fun heard => (Table K Seed).randomOracle (key heard)) hearing before
          said).run table := by
  rw [replay_eq_simulateQ (m := StateT (σ × (Table K Seed).QueryCache) ProbComp),
    replay_eq_simulateQ (m := StateT (Table K Seed).QueryCache ProbComp)
      (cell := fun heard => (Table K Seed).randomOracle (key heard))]
  refine (map_run_simulateQ_eq_of_query_map_eq (m := ProbComp) _ _
    (fun table => (state, table)) (fun heard table => ?_) _ table).symm
  change Prod.map id _ <$> ((Table K Seed).randomOracle (key heard)).run table =
    (tableWorld world (fun _ (state : σ) => state) (.inr (key heard))).run (state, table)
  rw [tableWorld_run_inr]
  rfl

/-- The verdict of a compiled interaction at a claim that is not valid is its verdict where no
claim is valid. -/
theorem Provider.verdict_of_invalid {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
    {Plain Label CoinType : Type} {Coin : CoinType → Type}
    {Position Reply Com Payload : Label → Type} {Claim View Output : Type} [DecidableEq Label]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (world : QueryImpl prim (StateT τ ProbComp)) (valid : Claim → Prop) (left : τ)
    (claim : Claim) (invalid : ¬ valid claim) path transcript answer :
    P.verdict most names world valid left claim path transcript answer =
      P.verdict most names world (fun _ => False) left claim path transcript answer := by
  simp [Provider.verdict, invalid]

variable {v : Vocabulary} {X A D : Type} [DecidableEq X] [DecidableEq A] [SampleableType D]
  {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Claim View Output Wire : Type} [DecidableEq Label] [∀ type, SampleableType (Coin type)]

/-- **The built player keeps to the budget**, whatever the verifier, its relation and what it
reads: a player of the game of soundness within a budget is carried by the built player into the
non-interactive game of an interaction compiled by a provider over a hearing of wire messages,
within the budget of the line's cells at the line's charge and the primitive's queries at the
primitive's charge (`ProviderTable.counts`). Each operation asks at most one oracle of a class:
an operation of the line's service one cell, and one of the primitive's service that the line's
service does not provide one query of the primitive; a sample asks neither. A query of the
primitive is counted whether or not the random function has answered it before.

The class of the primitive's queries is named `hashed`, and it is assumed apart from the class
of the cells (`apart`), the one other class of the game: under one name, `counts` gives the
primitive's queries the number of the line's cells. -/
theorem ProviderTable.toProvider_within
    (drawing : Drawing CoinType Coin) (hashed : Key) (apart : hashed ≠ cells)
    (a : ProviderTable v X drawing.Seed A D)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Provider (A →ₒ D) Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (wire : Claim → Hearing Wire CoinType Coin ((View × Handles Label Com) × P.Opened))
    (line : Line Claim Wire X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Wire))
    (budget : Budget) (player : (a.model.sound verify relation naturals claim proof witness).Player)
    (held : (a.model.sound verify relation naturals claim proof witness).within budget player) :
    (P.nonInteractiveOver most names wire line drawing (A →ₒ D).randomOracle ∅
      [(hashed, fun _ => true)] valid).within (a.counts hashed budget)
        (a.toProvider read player) := by
  refine within_translated_map a.handler () _ _ _ _ _ _ _ _ 0 0 _ _ budget
    (a.counts hashed budget) ?_ _ player held
  intro entry member
  simp only [beside, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl
  · refine ⟨_, List.mem_cons_self, by simp [ProviderTable.counts]; exact le_rfl, ?_⟩
    rintro ⟨op, asked⟩ ⟨⟩
    change ((a.handler ⟨op, asked⟩).run ()).IsQueryBoundP (fun index => index.isRight = true)
      (if within (a.linePorts.map (·.operation)) op then 1 else 0)
    have bounded := a.handler_isQueryBoundP (fun index => index.isRight = true) (by simp) true
      false (fun _ _ => rfl) (fun _ counts => by simp at counts) op asked
    simpa using bounded
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
      by simp [ProviderTable.counts, apart]; exact le_rfl, ?_⟩
    rintro ⟨op, asked⟩ ⟨⟩
    change ((a.handler ⟨op, asked⟩).run ()).IsQueryBoundP
      (fun index => Sum.elim (Sum.elim (fun _ => false) fun _ => true) (fun _ => false) index
        = true)
      (if within (a.hashPorts.map (·.operation)) op then 1 else 0)
    have bounded := a.handler_isQueryBoundP
      (fun index => Sum.elim (Sum.elim (fun _ => false) fun _ => true) (fun _ => false) index
        = true) (by simp) false true (fun _ counts => by simp at counts) (fun _ _ => rfl) op
      asked
    simpa using bounded

/-- **The entry at a table of two services keeps to the budget and wins at least as often.**
The game of soundness of a verifier whose run, from the state of any two caches and at what a
player gives, accepts at most as often as a hearing of wire messages that gives the
transcripts of the interaction compiled by a provider whose primitive is the second service's
random function, replayed on the line of wire messages at what is read of the proof, is accepted
in the world of the primitive at the second cache, and whose relation holds of the claim exactly
where the claim read is valid: the built player keeps to the budget of the line's cells at the
line's charge and the primitive's queries at its charge, a class of its own, and wins the
non-interactive game of the compiled interaction over the hearing of wire messages, with the
primitive answered by its random function from no query, at least as often.

The budget is the built player's own (`ProviderTable.toProvider_within`). The advantage is as
at the entry at a table of one service (`OracleTable.trivial_entry_le`), with the comparison at
acceptance: the game of soundness is won only where the verifier accepts; the built player's
handler carries the model's world at the two caches onto the world of the non-interactive game,
each operation by the step of its service (`ProviderTable.step`, whose step of the primitive's
service is `ProviderTable.hash_step`); and at each proof and pair of caches that both games reach, by `reads` and
`related`, the first game is won at most as often as the second, whose referee replays the
hearing of wire messages at the cells of the line, which leave the primitive's cache as it was,
and reads the compiled verdict there. -/
theorem ProviderTable.provider_entry_le
    (drawing : Drawing CoinType Coin) (hashed : Key) (apart : hashed ≠ cells)
    (a : ProviderTable v X drawing.Seed A D) (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Provider (A →ₒ D) Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (wire : Claim → Hearing Wire CoinType Coin ((View × Handles Label Com) × P.Opened))
    (line : Line Claim Wire X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Wire))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted lineCache hashCache,
      Pr{let accepted ← ((accepts <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (P.wireAccepts most names wire line drawing (A →ₒ D).randomOracle
        (read submitted) lineCache hashCache)}[accepted = true]) :
    let source := a.model.sound verify relation naturals claim proof witness
    let target := P.nonInteractiveOver most names wire line drawing (A →ₒ D).randomOracle ∅
      [(hashed, fun _ => true)] valid
    (∀ budget player, source.within budget player →
      target.within (a.counts hashed budget) (a.toProvider read player)) ∧
    ∀ budget player, source.within budget player →
      source.advantage player ≤ target.advantage (a.toProvider read player) := by
  dsimp only
  refine ⟨fun budget player held => a.toProvider_within drawing hashed apart verify relation
    naturals claim proof witness P most names wire line valid read budget player held,
    fun budget player _ => ?_⟩
  · refine advantage_translated_map_le a.handler () _ _ _ _ _ _ _ _
      (fun submitted => ((read submitted).1, (read submitted).2.getD [], ())) 0 _ _ a.carry
      rfl ?_ ?_ player
    · rintro ⟨op, asked⟩ ⟨⟩ ⟨hashCache, lineCache⟩
      exact a.step installed _ (fun _ _ => by split <;> rfl) op asked hashCache lineCache
    · classical
      rintro ⟨⟩ given ⟨⟩ ⟨hashCache, lineCache⟩
      have bound := reads given (OracleTable.project id lineCache) hashCache
      have decided : (decide ¬∃ witnessed : El a.model.interpretation.carrier witness,
          inRelation a.model.interpretation relation naturals claim witness given.2.1
            witnessed) = decide ¬ valid (read given).1 :=
        decide_eq_decide.mpr (not_congr (related given).symm)
      simp only [StateT.run_bind, StateT.run_pure, map_bind, map_pure] at bound ⊢
      rw [decided]
      generalize read given = submitted at bound ⊢
      obtain ⟨stated, input⟩ := submitted
      by_cases holds : valid stated
      · simp [holds]
      · simp only [holds, not_false_eq_true, decide_true, Bool.and_true]
        refine le_trans (le_of_eq ?_) (le_trans bound ?_)
        · simp only [StateT.run'_eq, StateT.run_map, Functor.map_map, bind_pure_comp]
          rfl
        · cases input with
          | none => simp [Provider.wireAccepts]
          | some said =>
            refine le_of_eq ?_
            simp only [Option.getD_some, StateT.run_get, pure_bind]
            rw [replay_tableWorld_at (drawsAnd (A →ₒ D).randomOracle) drawing.draw
              (fun before => line.write (stated, before)) (wire stated) [] said hashCache
              lineCache]
            simp only [Provider.wireAccepts, StateT.run'_eq, map_bind, bind_map_left]
            refine congrArg prEvent (bind_congr fun replayed => ?_)
            rcases replayed with ⟨_ | ⟨path, transcript⟩, table'⟩
            · simp
            · simp [StateT.run_mk, P.verdict_of_invalid most names (A →ₒ D).randomOracle valid
                hashCache stated holds]

end

@[expose] public section

variable {v : Vocabulary} {X A D : Type} [DecidableEq X] [DecidableEq A] [SampleableType D]
  {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Claim View Output Wire : Type} [DecidableEq Label] [∀ type, SampleableType (Coin type)]

/-- **The entry at a table of two services**: from the game of soundness of a verifier whose run
accepts at most as often as a hearing of wire messages that gives the transcripts of an
interaction compiled by a provider is accepted over the line of wire messages, to the
non-interactive game of that compiled interaction over the hearing of wire messages, with no
loss. -/
noncomputable def ProviderTable.providerEntry (drawing : Drawing CoinType Coin) (hashed : Key)
    (apart : hashed ≠ cells) (a : ProviderTable v X drawing.Seed A D)
    (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Provider (A →ₒ D) Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (wire : Claim → Hearing Wire CoinType Coin ((View × Handles Label Com) × P.Opened))
    (line : Line Claim Wire X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Wire))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted lineCache hashCache,
      Pr{let accepted ← ((accepts <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (P.wireAccepts most names wire line drawing (A →ₒ D).randomOracle
        (read submitted) lineCache hashCache)}[accepted = true]) :
    Route (a.model.sound verify relation naturals claim proof witness)
      [P.nonInteractiveOver most names wire line drawing (A →ₒ D).randomOracle ∅
        [(hashed, fun _ => true)] valid] :=
  have law := a.provider_entry_le drawing hashed apart installed verify relation naturals claim
    proof witness P most names wire line valid read related reads
  Route.added ⟨a.toProvider read, a.counts hashed, law.1⟩ (fun _ => 0)
    fun budget player held => by
      rw [add_zero]
      exact law.2 budget player held

end

end Demonstrandum
