module

public import Demonstrandum.Bridge.Opening.Services
public import Demonstrandum.Bridge.Table.OracleTable
import VCVio.OracleComp.MapLens
import Demonstrandum.Theory.Route.Draws

/-!
# The handler of a table of services: its queries, the player's budget and its steps

**The handler of a table of services asks at most one query of a class at an operation**
(`ServiceTable.handler_isQueryBoundP`): at an operation of the line's service it asks the cell at
its input (`ServiceTable.handler_paid`), at an operation of a hash the primitive at its query
(`ServiceTable.handler_hashed`), and at a sample only draws, which ask no counted query
(`ServiceTable.isQueryBoundP_liftComp_draws`).

**A computation lifted beside the cells of a table** asks a class of the oracles beside them as
often as it did (`IsQueryBoundP.liftComp_cells`).

**The built player keeps to the budget of the hashes' charges** (`ServiceTable.player_within`):
a player of the game of soundness within a budget is carried by the built player into the game
over wire messages at the primitive's random oracle and the classes of the hashes, within the
budget that `ServiceTable.counts` gives, where the cells and the classes of the hashes are all
distinct.

**Each operation is a step of its service** (`ServiceTable.step`): answered by the handler in the
world of the primitive beside the line's table, and then carried to the model's state
(`ServiceTable.carry`), it is the model's step at the carried state. An operation of a hash is
the step of that hash's service at its place in the installation (`ServiceTable.hash_step`), and
a sample draws and leaves the state as it was (`ServiceTable.run_sample`). A run that begins with
an operation of the line's service goes on at the answer of the line's random oracle
(`ServiceTable.run_cell_bind`).

SKELETON: real.
-/

@[expose] public section

/-! ## A computation lifted beside cells -/

namespace Demonstrandum

open OracleSpec OracleComp

section Cells

variable {κ K Seed : Type} {others : OracleSpec.{0, 0} κ}

/-- A computation lifted beside cells asks a class of the oracles beside them as often as it
did a class that agrees with it on the computation's oracles. -/
theorem IsQueryBoundP.liftComp_cells {α : Type} {computation : OracleComp others α}
    {counted : κ → Bool} (lifted : κ ⊕ K → Bool)
    (agrees : ∀ index, lifted (.inl index) = counted index)
    {count : Nat} (held : computation.IsQueryBoundP (fun index => counted index = true) count) :
    (liftComp computation (others + Table K Seed)).IsQueryBoundP
      (fun index => lifted index = true) count := by
  induction computation using OracleComp.inductionOn generalizing count with
  | pure value => simp
  | query_bind asked continuation same =>
    rw [isQueryBoundP_query_bind_iff] at held
    rw [liftComp_bind, liftComp_query]
    change IsQueryBoundP (liftM ((others + Table K Seed).query (.inl asked)) >>=
      fun value => liftComp (continuation value) (others + Table K Seed)) _ count
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨by simpa [agrees] using held.1, fun value => ?_⟩
    have next := same value (held.2 value)
    rcases hit : counted asked <;> simpa [hit, agrees] using next

end Cells

end Demonstrandum

/-! ## Lifting one operation charges only its own service -/

namespace Demonstrandum.Opening.ServiceTable

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]
  (a : ServiceTable v X Seed)

/-- The handler at an operation of the line's service asks the cell at its input, and answers by
the seed cast to the type of the reply. -/
theorem handler_paid (op : Operation a.model.interpretation)
    (asked : within a.model.asked op = true)
    (paid : within (a.linePorts.map (·.operation)) op = true) :
    a.handler ⟨op, asked⟩ = liftM (cast (a.linePort.project ⟨op, paid⟩).property <$>
      (liftM (a.Oracles.query (.inr (a.linePort.project ⟨op, paid⟩).val)) :
        OracleComp a.Oracles Seed)) :=
  dite_eq_left paid

/-- The handler at an operation of a hash that the line's service does not provide asks the
primitive at the query that `HashService.project` gives, and answers by the digest cast to the
type of the reply. -/
theorem handler_hashed (op : Operation a.model.interpretation)
    (asked : within a.model.asked op = true)
    (unpaid : ¬ within (a.linePorts.map (·.operation)) op = true)
    (hashed : within (HashService.operations a.hashes) op = true) :
    a.handler ⟨op, asked⟩ = liftM (cast (HashService.project a.hashes ⟨op, hashed⟩).property <$>
      (liftM (a.Oracles.query (.inl (.inr (HashService.project a.hashes ⟨op, hashed⟩).val))) :
        OracleComp a.Oracles (a.prim.Range (HashService.project a.hashes ⟨op, hashed⟩).val))) :=
  (dite_eq_right unpaid).trans (dite_eq_left hashed)


omit [DecidableEq X] [SampleableType Seed] in
/-- Draws lifted to the built player's oracles ask no query of a class that counts no draw: lifted
beside the primitive they ask it nothing, and lifted beside the cells after that they ask no
cell. -/
theorem isQueryBoundP_liftComp_draws (counted : (ℕ ⊕ HashService.Asked a.hashes) ⊕ X → Prop)
    [DecidablePred counted]
    (free : ∀ n, ¬ counted (.inl (.inl n))) {α : Type} (computation : ProbComp α) :
    IsQueryBoundP (liftComp computation a.Oracles) counted 0 := by
  have twice : liftComp computation a.Oracles =
      liftComp (liftComp computation (unifSpec + a.prim)) a.Oracles := by
    rw [liftComp_liftComp_eq_mapLens, liftComp_eq_mapLens_liftLens]
    rfl
  have beside := isQueryBoundP_liftComp_left (others := a.prim)
    (fun index => decide (counted (.inl index)) = true) (by simpa using free) computation
  have lifted := IsQueryBoundP.liftComp_cells (K := X) (Seed := Seed)
    (counted := fun index => decide (counted (.inl index))) (fun index => decide (counted index))
    (fun _ => rfl) beside
  rw [twice]
  simpa using lifted

/-- **An operation answered by the handler asks at most one query of a class**, where the class
counts no draw: one where the class counts the line's cells and the operation is of the line's
service, or where the operation is one of `keys`; none otherwise. A counted cell needs the line's
cells counted (`cell`), and a counted query of the primitive needs its operation among `keys`
(`hashOf`). -/
theorem handler_isQueryBoundP (counted : (ℕ ⊕ HashService.Asked a.hashes) ⊕ X → Prop)
    [DecidablePred counted]
    (free : ∀ n, ¬ counted (.inl (.inl n)))
    (lineCounted : Bool) (keys : List OperationKey)
    (cell : ∀ key, counted (.inr key) → lineCounted = true)
    (hashOf : ∀ op (h : within (HashService.operations a.hashes) op = true),
      counted (.inl (.inr (HashService.project a.hashes ⟨op, h⟩).val)) → within keys op = true)
    (op : Operation a.model.interpretation) (asked : within a.model.asked op = true) :
    ((a.handler ⟨op, asked⟩).run ()).IsQueryBoundP counted
      (if (lineCounted && within (a.linePorts.map (·.operation)) op) ||
        within keys op then 1 else 0) := by
  by_cases paid : within (a.linePorts.map (·.operation)) op = true
  · rw [a.handler_paid op asked paid]
    erw [StateT.run_monadLift, monadLift_self, bind_pure_comp, isQueryBoundP_map_iff,
      isQueryBoundP_map_iff]
    refine (isQueryBoundP_query_iff _ _ _).2 fun counts => ?_
    simp [cell _ counts, paid]
  · by_cases hashed : within (HashService.operations a.hashes) op = true
    · rw [a.handler_hashed op asked paid hashed]
      erw [StateT.run_monadLift, monadLift_self, bind_pure_comp, isQueryBoundP_map_iff,
        isQueryBoundP_map_iff]
      refine (isQueryBoundP_query_iff _ _ _).2 fun counts => ?_
      erw [hashOf op hashed counts]
      simp
    · rw [show a.handler ⟨op, asked⟩ = _ from (dite_eq_right paid).trans (dite_eq_right hashed)]
      erw [StateT.run_monadLift, monadLift_self, bind_pure_comp, isQueryBoundP_map_iff]
      exact (a.isQueryBoundP_liftComp_draws counted free _).mono (Nat.zero_le _)

end Demonstrandum.Opening.ServiceTable

/-! ## A budget for the translated player at any list of services -/

namespace Demonstrandum.Opening.ServiceTable

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {X : Type} [DecidableEq X]
  {Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output Wire : Type}
  [∀ type, SampleableType (Coin type)]


/-- **The built player keeps to the budget of the hashes' charges**, whatever the verifier, its
relation and what it reads: a player of the game of soundness within a budget is carried by the
built player (`ServiceTable.toPlayer`) into the game over wire messages of the rules, at the
primitive's random oracle from the empty cache and the classes of the hashes, within the budget
that `ServiceTable.counts` gives. The cells and the counted classes of the hashes are all distinct
(`apart`). -/
theorem player_within (drawing : Drawing CoinType Coin) (a : ServiceTable v X drawing.Seed)
    (apart : (cells :: a.hashes.map (·.counted)).Nodup)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Opening.Rules a.prim Com Payload Position Reply Evidence)
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Wire))
    (budget : Budget) (player : (a.model.sound verify relation naturals claim proof witness).Player)
    (held : (a.model.sound verify relation naturals claim proof witness).within budget player) :
    (P.overWire drawing a.prim.randomOracle ∅ (HashService.classes a.hashes) valid
      wire line).within (a.counts budget) (a.toPlayer read player) := by
  refine within_translated_map a.handler () _ _ _ _ _ _ _ _ 0 0 _ _ budget
    (a.counts budget) ?_ _ player held
  intro entry member
  rcases List.mem_cons.mp member with rfl | member
  · refine ⟨_, List.mem_cons_self, by simp [counts]; exact le_rfl, ?_⟩
    rintro ⟨op, asked⟩ ⟨⟩
    change ((a.handler ⟨op, asked⟩).run ()).IsQueryBoundP (fun index => index.isRight = true)
      (if within (a.linePorts.map (·.operation)) op then 1 else 0)
    have bounded := a.handler_isQueryBoundP (fun index => index.isRight = true) (by simp) true
      [] (fun _ _ => rfl) (fun _ _ counts => by simp at counts) op asked
    simpa [within] using bounded
  · obtain ⟨lifted, inLifted, rfl⟩ := List.mem_map.mp member
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp inLifted
    obtain ⟨h, hs, ne, found, pays⟩ := HashService.service_counted a.hashes apart e mem
    have supplied : h.service.install ∈ a.model.ideals :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem hs))
    have named := List.mem_map_of_mem
      (f := fun ideal : Ideal a.model.interpretation =>
        (ideal.service.charge, fun operation : a.PlayerSpec.Domain =>
          ideal.provides.contains operation.val.declaration.key)) supplied
    refine ⟨_, named, ?_, ?_⟩
    · change budget h.charge ≤ a.counts budget e.1
      rw [counts, ite_eq_right ne, found]
    · rintro ⟨op, asked⟩ ⟨⟩
      change ((a.handler ⟨op, asked⟩).run ()).IsQueryBoundP
        (fun index => Sum.elim (Sum.elim (fun _ => false) e.2) (fun _ => false) index = true)
        (if within (h.ports.map (·.operation)) op then 1 else 0)
      have bounded := a.handler_isQueryBoundP
        (fun index => Sum.elim (Sum.elim (fun _ => false) e.2) (fun _ => false) index = true)
        (by simp) false (h.ports.map (·.operation)) (fun _ counts => by simp at counts)
        (fun q asked counted => pays q asked counted) op asked
      simpa using bounded

end Demonstrandum.Opening.ServiceTable

/-! ## The joint service state after a translated operation -/

namespace Demonstrandum.Opening.ServiceTable

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]
  (a : ServiceTable v X Seed)

/-- The state of the model at a state of the world of the built player's game: the cache of the
primitive, and the line's table as the cache of the line's hash. -/
def carry (state : Unit × (a.prim.QueryCache × (Table X Seed).QueryCache)) :
    a.model.world.State :=
  a.state (OracleTable.project id state.2.2) state.2.1

/-- Draws lifted to the built player's oracles, in the world of the primitive beside the line's
table, draw and leave the state as it was. -/
theorem run_sample (noted : X → a.prim.QueryCache → a.prim.QueryCache) {α : Type}
    (draws : ProbComp α) (state : a.prim.QueryCache × (Table X Seed).QueryCache) :
    (simulateQ (tableWorld (drawsAnd a.prim.randomOracle) noted)
      ((liftM (liftComp draws a.Oracles) :
        StateT Unit (OracleComp a.Oracles) α).run ())).run state =
      (fun value => ((value, ()), state)) <$> draws := by
  simp only [StateT.run_monadLift, monadLift_self, bind_pure_comp, simulateQ_map,
    StateT.run_map, simulateQ_tableWorld_liftComp, Functor.map_map]

/-- **An operation of a hash commutes with the map of caches**: an operation that the line's
service does not provide and a hash does, answered by the handler in the world of the
primitive's random oracle beside the line's table, and then the caches carried to the model's
state, is the model's step at the carried state. That step is the step of the hash's service at
its place in the installation (`HashService.served`), past the line's service. -/
theorem hash_step (valid : a.assembly.valid = true)
    (noted : X → a.prim.QueryCache → a.prim.QueryCache)
    (op : Operation a.model.interpretation) (asked : within a.model.asked op = true)
    (unpaid : ¬ within (a.linePorts.map (·.operation)) op = true)
    (hashed : within (HashService.operations a.hashes) op = true)
    (hashCache : a.prim.QueryCache) (lineCache : (Table X Seed).QueryCache) :
    (fun result => (result.1.1, a.carry (result.1.2, result.2))) <$>
        (simulateQ (tableWorld (drawsAnd a.prim.randomOracle) noted)
          ((a.handler ⟨op, asked⟩).run ())).run (hashCache, lineCache) =
      ((a.model.world.narrow a.model.asked_provided).handler ⟨op, asked⟩).run
        (a.carry ((), (hashCache, lineCache))) := by
  erw [World.narrow_handler]
  obtain ⟨h, location, owns, routed⟩ := HashService.served a.hashes op hashed hashCache
  let ref : Ideal.Reference h.service.install a.model.ideals := .there _ location
  refine Eq.trans ?_ (Assembly.service_step valid ref op _ owns [] []
    (OracleTable.project id lineCache, HashService.states a.hashes hashCache)).symm
  refine Eq.trans ?_ (show (fun r => (r.1, a.model.state [] []
      (OracleTable.project id lineCache, r.2))) <$>
      HashService.ask a.hashes op hashed hashCache = _ from ?_)
  · rw [show a.handler ⟨op, asked⟩ = _ from (dite_eq_right unpaid).trans (dite_eq_left hashed)]
    simp only [StateT.run_monadLift, monadLift_self, bind_pure_comp, simulateQ_map,
      simulateQ_spec_query, StateT.run_map, Functor.map_map]
    erw [tableWorld_run_inl]
    simp only [drawsAnd, Functor.map_map]
    erw [Functor.map_map]
    rfl
  · erw [routed, Functor.map_map]
    rfl

end Demonstrandum.Opening.ServiceTable

/-! ## Simulation of a cell, a hash operation, or a draw -/

namespace Demonstrandum.Opening.ServiceTable

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]
  (a : ServiceTable v X Seed)

/-- **Each operation commutes with the map of caches**: answered by the handler in the world of
the primitive's random oracle beside the line's table, and then the caches carried to the model's
state, an operation is the model's step at the carried state. An operation of the line's service
asks the cell at its input, one of a hash asks the primitive (`ServiceTable.hash_step`), and a
sample draws. The world's notes of a cell leave the primitive's cache as it was (`keeps`). -/
theorem step (valid : a.assembly.valid = true)
    (noted : X → a.prim.QueryCache → a.prim.QueryCache)
    (keeps : ∀ key state, noted key state = state)
    (op : Operation a.model.interpretation) (asked : within a.model.asked op = true)
    (hashCache : a.prim.QueryCache) (lineCache : (Table X Seed).QueryCache) :
    (fun result => (result.1.1, a.carry (result.1.2, result.2))) <$>
        (simulateQ (tableWorld (drawsAnd a.prim.randomOracle) noted)
          ((a.handler ⟨op, asked⟩).run ())).run (hashCache, lineCache) =
      ((a.model.world.narrow a.model.asked_provided).handler ⟨op, asked⟩).run
        (a.carry ((), (hashCache, lineCache))) := by
  by_cases paid : within (a.linePorts.map (·.operation)) op = true
  · erw [World.narrow_handler]
    let ref : Ideal.Reference a.lineService.install a.model.ideals := .here _
    let x := (a.linePort.project ⟨op, paid⟩).val
    refine Eq.trans ?_ (Assembly.service_step valid ref op _ paid [] []
      (OracleTable.project id lineCache, HashService.states a.hashes hashCache)).symm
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
  · by_cases hashed : within (HashService.operations a.hashes) op = true
    · exact a.hash_step valid noted op asked paid hashed hashCache lineCache
    · erw [World.narrow_handler]
      have own := a.paid_or_sample op asked paid hashed
      refine Eq.trans ?_ (a.model.sample_step op _ own [] []
        (OracleTable.project id lineCache, HashService.states a.hashes hashCache)).symm
      rw [show a.handler ⟨op, asked⟩ = _ from (dite_eq_right paid).trans (dite_eq_right hashed)]
      erw [run_sample, Functor.map_map]
      rfl

/-- **An operation that the line's port pays is answered by the line's random oracle**, with the
cache of the primitive as it was: the run of the operation and then `rest` at the table's state is
the line's random oracle at the port's projection of the operation, and then `rest` at its
answer. -/
theorem run_cell_bind (valid : a.assembly.valid = true) (op : Operation a.model.interpretation)
    (paid : within (a.linePorts.map (·.operation)) op = true) {α : Type}
    (rest : El a.model.interpretation.carrier op.reply → Process a.model.interpretation α)
    (lineCache : (X →ₒ Seed).QueryCache) (hashCache : a.prim.QueryCache) :
    (Execution.run a.model.services (perform op >>= rest)).run (a.state lineCache hashCache) =
      ((X →ₒ Seed).randomOracle (a.linePort.project ⟨op, paid⟩).val).run lineCache >>=
        fun answer => (Execution.run a.model.services
          (rest (cast (a.linePort.project ⟨op, paid⟩).property answer.1))).run
            (a.state answer.2 hashCache) := by
  let ref : Ideal.Reference a.lineService.install a.model.ideals := .here _
  refine (Assembly.run_service_bind valid ref op paid rest [] []
    (lineCache, HashService.states a.hashes hashCache)).trans ?_
  erw [a.linePort.answer ⟨_, paid⟩ lineCache, bind_map_left]
  rfl

end Demonstrandum.Opening.ServiceTable

end
