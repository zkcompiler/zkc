module

public import Demonstrandum.Theory.Provider
public import Demonstrandum.Theory.Speaking.Through
import Demonstrandum.Theory.Compose.Seq
import Demonstrandum.Theory.StateRestoration.Replay

/-!
# The law of the prover's side under the operations on providers

A provider that keeps the law of the prover's side (`Provider.Opens`) keeps it lifted to a
larger primitive that holds its own (`Provider.Opens.lift`): where the larger primitive answers
as one function, the provider's primitive answers as that function at the queries lifted into
it (`restrictAnswers`), and the lifted provider commits, opens and checks as the provider does
under those answers.

Two providers over one primitive that keep the law keep it as their sum (`Provider.Opens.sum`).
A check that verifies each item of an opening passes where each item does (`forM_passes`), and
an opening phase that hears lists of values in turn ends at the lists said one after another
(`hearList_advance`, `hearEach_advance`).
The payloads and the queries of the left labels are those of the left provider
(`leftEntries`, `leftQueries`), and likewise on the right; the prover of the opening phase is
the left prover and then the right one, which says from the path of the left phase, with the
coins chosen after that path (`Speaking.said_bind`, `Speaking.said_shift`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

variable {CoinType : Type} {Coin : CoinType → Type}

public section

/-- Steps that each pass, where the primitive answers as one function, pass in turn: the form
of a check that verifies each item of an opening. -/
theorem forM_passes {ι : Type} {spec : OracleSpec.{0, 0} ι} (answers : QueryImpl spec Id)
    {Item : Type} (step : Item → OptionT (OracleComp spec) PUnit) :
    (items : List Item) → (∀ item ∈ items, (simulateQ answers (step item).run).run = some ⟨⟩) →
      (simulateQ answers (items.forM step).run).run = some ⟨⟩
  | [], _ => rfl
  | item :: rest, passes => by
    have first := passes item List.mem_cons_self
    have later := forM_passes answers step rest fun other inside =>
      passes other (List.mem_cons_of_mem _ inside)
    simp only [List.forM]
    simp only [OptionT.run_bind, Option.elimM, simulateQ_bind]
    simp [first]
    exact later

section Heard

variable {Message : Type} [DecidableEq CoinType]

/-- A number of values heard ends at the values said. -/
theorem hearList_advance :
    (values : List Message) →
      (hearList values.length : Hearing Message CoinType Coin (List Message)).advance
        (values.map .heard) = some (.done values)
  | [] => rfl
  | value :: rest => by
    change ((hearList rest.length : Hearing Message CoinType Coin (List Message)).map
      (value :: ·)).advance (rest.map .heard) = _
    rw [Hearing.advance_map, hearList_advance rest]
    rfl

/-- **Lists of values heard in turn end at the lists said one after another.** -/
theorem hearEach_advance :
    (chunks : List (List Message)) →
      (hearEach (chunks.map List.length) :
        Hearing Message CoinType Coin (List (List Message))).advance
          (chunks.flatten.map .heard) = some (.done chunks)
  | [] => rfl
  | chunk :: rest => by
    change ((hearList chunk.length).bind fun first =>
      (hearEach (rest.map List.length) :
        Hearing Message CoinType Coin (List (List Message))).map (first :: ·)).advance _ = _
    rw [List.flatten_cons, List.map_append, Hearing.advance_append,
      Hearing.advance_bind_of_advance _ _ (hearList_advance chunk)]
    simp only [Option.bind_some, Hearing.bind]
    rw [Hearing.advance_map, hearEach_advance rest]
    rfl

end Heard

section Lift

variable {ι κ : Type} {prim : OracleSpec.{0, 0} ι} {larger : OracleSpec.{0, 0} κ}
  [prim ⊂ₒ larger]

/-- The answers of a primitive held in a larger one, where the larger one answers as one
function: the answer to each query lifted into it. -/
@[expose] def restrictAnswers (answers : QueryImpl larger Id) : QueryImpl prim Id :=
  answers ∘ₛ ⟨fun asked => liftM (prim.query asked)⟩

/-- A computation lifted into a larger primitive, answered as one function, is the computation
answered by the restriction. -/
theorem simulateQ_liftComp_restrict (answers : QueryImpl larger Id) {α : Type}
    (computation : OracleComp prim α) :
    simulateQ answers (liftComp computation larger) =
      simulateQ (restrictAnswers answers) computation := by
  rw [liftComp_def, restrictAnswers, QueryImpl.simulateQ_compose]

variable {Plain Label : Type} {Position Reply Com Payload : Label → Type}

/-- The lifted provider commits as the provider does under the restricted answers. -/
theorem Provider.lift_commitOf (logOf : QueryLog larger → QueryLog prim)
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (answers : QueryImpl larger Id) :
    (P.lift larger logOf).commitOf answers = P.commitOf (restrictAnswers answers) := by
  funext entry
  simp only [Provider.commitOf, Provider.lift, simulateQ_liftComp_restrict]

/-- **The law of the prover's side, lifted.** A provider that keeps the law keeps it lifted to a
larger primitive that holds its own. -/
theorem Provider.Opens.lift [DecidableEq Label] [DecidableEq CoinType]
    (logOf : QueryLog larger → QueryLog prim)
    {P : Provider prim Plain Label CoinType Coin Position Reply Com Payload} (opens : P.Opens) :
    (P.lift larger logOf).Opens := by
  intro answers payloads most asked choose distinct members within
  have commits := P.lift_commitOf logOf answers
  have handles : (P.lift larger logOf).handleOf answers =
      P.handleOf (restrictAnswers answers) := by
    funext entry
    simp only [Provider.handleOf, commits]
  have committed : (P.lift larger logOf).commitAll answers =
      P.commitAll (restrictAnswers answers) := by
    funext payloads
    simp only [Provider.commitAll]
    rw [commits]
    rfl
  obtain ⟨⟨⟩, path, opened, found, reached, table, checked, answered⟩ :=
    (opens (restrictAnswers answers) payloads most asked choose
      (fun first inFirst second inSecond same =>
        distinct first inFirst second inSecond (by rw [handles]; exact same)) members
      within)
  have restricted : (⟨fun asked => simulateQ (answering answers)
      (liftM (prim.query asked) : OracleComp larger _)⟩ : QueryImpl prim Option) =
      answering (restrictAnswers answers) := by
    congr 1
  have run := Speaking.said_through (fun plain : Plain => plain)
    (⟨fun asked => liftM (prim.query asked)⟩ : QueryImpl prim (OracleComp larger))
    (answering answers) (fun path type => some (choose path type))
    (P.respond (P.commitAll (restrictAnswers answers) payloads) most (asked.map fun query =>
      ⟨query.1.1, (P.commitOf (restrictAnswers answers) query.1).1, query.2⟩)) []
  have unchanged : (fun out : Unit × Path Plain CoinType Coin => (out.1, out.2)) = id := rfl
  rw [restricted] at run
  simp only [Path.mapHeard_id] at run
  rw [unchanged, id_map] at run
  change Ends (P.opening (payloads.map ((P.lift larger logOf).handleOf answers)) most) _
    (Speaking.said (answering answers) _ (simulateQ (Speaking.through _ _)
      (P.respond ((P.lift larger logOf).commitAll answers payloads) most _)) [])
  rw [handles, committed, commits, run, found]
  refine Ends.some_iff.mpr ⟨opened, reached, table, ?_, answered⟩
  change (simulateQ answers (liftComp (P.check _ opened).run larger)).run = some table
  rw [simulateQ_liftComp_restrict]
  exact checked

end Lift

section Sum

variable {L₁ L₂ : Type}

/-- The queries of payloads of the left labels, in order. -/
def leftQueries {Payload Position : L₁ ⊕ L₂ → Type} :
    List ((entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1) →
      List ((entry : (label : L₁) × Payload (.inl label)) × Position (.inl entry.1))
  | [] => []
  | ⟨⟨.inl label, payload⟩, position⟩ :: rest => ⟨⟨label, payload⟩, position⟩ :: leftQueries rest
  | ⟨⟨.inr _, _⟩, _⟩ :: rest => leftQueries rest

/-- The queries of payloads of the right labels, in order. -/
def rightQueries {Payload Position : L₁ ⊕ L₂ → Type} :
    List ((entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1) →
      List ((entry : (label : L₂) × Payload (.inr label)) × Position (.inr entry.1))
  | [] => []
  | ⟨⟨.inl _, _⟩, _⟩ :: rest => rightQueries rest
  | ⟨⟨.inr label, payload⟩, position⟩ :: rest =>
    ⟨⟨label, payload⟩, position⟩ :: rightQueries rest

theorem mem_leftEntries {Family : L₁ ⊕ L₂ → Type} :
    (entries : List ((label : L₁ ⊕ L₂) × Family label)) →
      (entry : (label : L₁) × Family (.inl label)) → entry ∈ leftEntries entries →
        (⟨.inl entry.1, entry.2⟩ : (label : L₁ ⊕ L₂) × Family label) ∈ entries
  | [], _, member => by simp [leftEntries] at member
  | ⟨.inl label, value⟩ :: rest, entry, member => by
    simp only [leftEntries, List.mem_cons] at member
    rcases member with rfl | member
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_leftEntries rest entry member)
  | ⟨.inr _, _⟩ :: rest, entry, member =>
    List.mem_cons_of_mem _ (mem_leftEntries rest entry member)

theorem mem_rightEntries {Family : L₁ ⊕ L₂ → Type} :
    (entries : List ((label : L₁ ⊕ L₂) × Family label)) →
      (entry : (label : L₂) × Family (.inr label)) → entry ∈ rightEntries entries →
        (⟨.inr entry.1, entry.2⟩ : (label : L₁ ⊕ L₂) × Family label) ∈ entries
  | [], _, member => by simp [rightEntries] at member
  | ⟨.inl _, _⟩ :: rest, entry, member =>
    List.mem_cons_of_mem _ (mem_rightEntries rest entry member)
  | ⟨.inr label, value⟩ :: rest, entry, member => by
    simp only [rightEntries, List.mem_cons] at member
    rcases member with rfl | member
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_rightEntries rest entry member)

theorem leftEntries_mem {Family : L₁ ⊕ L₂ → Type} {label : L₁} {value : Family (.inl label)} :
    (entries : List ((label : L₁ ⊕ L₂) × Family label)) →
      (⟨.inl label, value⟩ : (label : L₁ ⊕ L₂) × Family label) ∈ entries →
        (⟨label, value⟩ : (label : L₁) × Family (.inl label)) ∈ leftEntries entries
  | [], member => by simp at member
  | ⟨.inl _, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp only [Sigma.mk.injEq, Sum.inl.injEq] at same
      obtain ⟨rfl, same⟩ := same
      obtain rfl := eq_of_heq same
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (leftEntries_mem rest member)
  | ⟨.inr _, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp at same
    · exact leftEntries_mem rest member

theorem rightEntries_mem {Family : L₁ ⊕ L₂ → Type} {label : L₂} {value : Family (.inr label)} :
    (entries : List ((label : L₁ ⊕ L₂) × Family label)) →
      (⟨.inr label, value⟩ : (label : L₁ ⊕ L₂) × Family label) ∈ entries →
        (⟨label, value⟩ : (label : L₂) × Family (.inr label)) ∈ rightEntries entries
  | [], member => by simp at member
  | ⟨.inl _, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp at same
    · exact rightEntries_mem rest member
  | ⟨.inr _, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp only [Sigma.mk.injEq, Sum.inr.injEq] at same
      obtain ⟨rfl, same⟩ := same
      obtain rfl := eq_of_heq same
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (rightEntries_mem rest member)

variable {Payload Position : L₁ ⊕ L₂ → Type}

theorem mem_leftQueries :
    (asked : List ((entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1)) →
      (query : (entry : (label : L₁) × Payload (.inl label)) × Position (.inl entry.1)) →
      query ∈ leftQueries asked → (⟨⟨.inl query.1.1, query.1.2⟩, query.2⟩ :
        (entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1) ∈ asked
  | [], _, member => by simp [leftQueries] at member
  | ⟨⟨.inl label, value⟩, position⟩ :: rest, query, member => by
    simp only [leftQueries, List.mem_cons] at member
    rcases member with rfl | member
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_leftQueries rest query member)
  | ⟨⟨.inr _, _⟩, _⟩ :: rest, query, member =>
    List.mem_cons_of_mem _ (mem_leftQueries rest query member)

theorem mem_rightQueries :
    (asked : List ((entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1)) →
      (query : (entry : (label : L₂) × Payload (.inr label)) × Position (.inr entry.1)) →
      query ∈ rightQueries asked → (⟨⟨.inr query.1.1, query.1.2⟩, query.2⟩ :
        (entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1) ∈ asked
  | [], _, member => by simp [rightQueries] at member
  | ⟨⟨.inl _, _⟩, _⟩ :: rest, query, member =>
    List.mem_cons_of_mem _ (mem_rightQueries rest query member)
  | ⟨⟨.inr label, value⟩, position⟩ :: rest, query, member => by
    simp only [rightQueries, List.mem_cons] at member
    rcases member with rfl | member
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_rightQueries rest query member)

theorem leftQueries_mem {label : L₁} {payload : Payload (.inl label)}
    {position : Position (.inl label)} :
    (asked : List ((entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1)) →
      (⟨⟨.inl label, payload⟩, position⟩ :
        (entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1) ∈ asked →
      (⟨⟨label, payload⟩, position⟩ :
        (entry : (label : L₁) × Payload (.inl label)) × Position (.inl entry.1)) ∈
          leftQueries asked
  | [], member => by simp at member
  | ⟨⟨.inl _, _⟩, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp only [Sigma.mk.injEq, Sum.inl.injEq] at same
      obtain ⟨⟨rfl, same⟩, positions⟩ := same
      obtain rfl := eq_of_heq same
      obtain rfl := eq_of_heq positions
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (leftQueries_mem rest member)
  | ⟨⟨.inr _, _⟩, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp at same
    · exact leftQueries_mem rest member

theorem rightQueries_mem {label : L₂} {payload : Payload (.inr label)}
    {position : Position (.inr label)} :
    (asked : List ((entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1)) →
      (⟨⟨.inr label, payload⟩, position⟩ :
        (entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1) ∈ asked →
      (⟨⟨label, payload⟩, position⟩ :
        (entry : (label : L₂) × Payload (.inr label)) × Position (.inr entry.1)) ∈
          rightQueries asked
  | [], member => by simp at member
  | ⟨⟨.inl _, _⟩, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp at same
    · exact rightQueries_mem rest member
  | ⟨⟨.inr _, _⟩, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp only [Sigma.mk.injEq, Sum.inr.injEq] at same
      obtain ⟨⟨rfl, same⟩, positions⟩ := same
      obtain rfl := eq_of_heq same
      obtain rfl := eq_of_heq positions
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (rightQueries_mem rest member)

theorem countP_leftQueries [DecidableEq L₁] [DecidableEq L₂] (label : L₁) :
    (asked : List ((entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1)) →
      (leftQueries asked).countP (fun query => decide (query.1.1 = label)) =
        asked.countP fun query => decide (query.1.1 = .inl label)
  | [] => rfl
  | ⟨⟨.inl _, _⟩, _⟩ :: rest => by
    simp [leftQueries, List.countP_cons, countP_leftQueries label rest]
  | ⟨⟨.inr _, _⟩, _⟩ :: rest => by
    simp [leftQueries, countP_leftQueries label rest]

theorem countP_rightQueries [DecidableEq L₁] [DecidableEq L₂] (label : L₂) :
    (asked : List ((entry : (label : L₁ ⊕ L₂) × Payload label) × Position entry.1)) →
      (rightQueries asked).countP (fun query => decide (query.1.1 = label)) =
        asked.countP fun query => decide (query.1.1 = .inr label)
  | [] => rfl
  | ⟨⟨.inl _, _⟩, _⟩ :: rest => by
    simp [rightQueries, countP_rightQueries label rest]
  | ⟨⟨.inr _, _⟩, _⟩ :: rest => by
    simp [rightQueries, List.countP_cons, countP_rightQueries label rest]

section SumProvider

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {Plain : Type}
  {Position₁ Reply₁ Com₁ Payload₁ : L₁ → Type} {Position₂ Reply₂ Com₂ Payload₂ : L₂ → Type}
  [DecidableEq CoinType]
  (left : Provider prim Plain L₁ CoinType Coin Position₁ Reply₁ Com₁ Payload₁)
  (right : Provider prim Plain L₂ CoinType Coin Position₂ Reply₂ Com₂ Payload₂)
  (answers : QueryImpl prim Id)

theorem leftEntries_sum_handles :
    (payloads : List ((label : L₁ ⊕ L₂) × Sum.elim Payload₁ Payload₂ label)) →
      leftEntries (payloads.map ((left.sum right).handleOf answers)) =
        (leftEntries payloads).map (left.handleOf answers)
  | [] => rfl
  | ⟨.inl _, _⟩ :: rest => by
    simp only [List.map_cons, Provider.handleOf, leftEntries]
    exact congrArg _ (leftEntries_sum_handles rest)
  | ⟨.inr _, _⟩ :: rest => by
    simp only [List.map_cons, Provider.handleOf, leftEntries]
    exact leftEntries_sum_handles rest

theorem rightEntries_sum_handles :
    (payloads : List ((label : L₁ ⊕ L₂) × Sum.elim Payload₁ Payload₂ label)) →
      rightEntries (payloads.map ((left.sum right).handleOf answers)) =
        (rightEntries payloads).map (right.handleOf answers)
  | [] => rfl
  | ⟨.inl _, _⟩ :: rest => by
    simp only [List.map_cons, Provider.handleOf, rightEntries]
    exact rightEntries_sum_handles rest
  | ⟨.inr _, _⟩ :: rest => by
    simp only [List.map_cons, Provider.handleOf, rightEntries]
    exact congrArg _ (rightEntries_sum_handles rest)

theorem leftEntries_sum_commitAll :
    (payloads : List ((label : L₁ ⊕ L₂) × Sum.elim Payload₁ Payload₂ label)) →
      leftEntries ((left.sum right).commitAll answers payloads) =
        left.commitAll answers (leftEntries payloads)
  | [] => rfl
  | ⟨.inl _, _⟩ :: rest => by
    simp only [Provider.commitAll, List.map_cons, leftEntries]
    exact congrArg _ (leftEntries_sum_commitAll rest)
  | ⟨.inr _, _⟩ :: rest => by
    simp only [Provider.commitAll, List.map_cons, leftEntries]
    exact leftEntries_sum_commitAll rest

theorem rightEntries_sum_commitAll :
    (payloads : List ((label : L₁ ⊕ L₂) × Sum.elim Payload₁ Payload₂ label)) →
      rightEntries ((left.sum right).commitAll answers payloads) =
        right.commitAll answers (rightEntries payloads)
  | [] => rfl
  | ⟨.inl _, _⟩ :: rest => by
    simp only [Provider.commitAll, List.map_cons, rightEntries]
    exact rightEntries_sum_commitAll rest
  | ⟨.inr _, _⟩ :: rest => by
    simp only [Provider.commitAll, List.map_cons, rightEntries]
    exact congrArg _ (rightEntries_sum_commitAll rest)

theorem leftEntries_sum_recorded :
    (asked : List ((entry : (label : L₁ ⊕ L₂) × Sum.elim Payload₁ Payload₂ label) ×
      Sum.elim Position₁ Position₂ entry.1)) →
      leftEntries (asked.map fun query =>
          (⟨query.1.1, ((left.sum right).commitOf answers query.1).1, query.2⟩ :
            (label : L₁ ⊕ L₂) × Sum.elim Com₁ Com₂ label × Sum.elim Position₁ Position₂ label)) =
        (leftQueries asked).map fun query =>
          (⟨query.1.1, (left.commitOf answers query.1).1, query.2⟩ :
            (label : L₁) × Com₁ label × Position₁ label)
  | [] => rfl
  | ⟨⟨.inl _, _⟩, _⟩ :: rest => by
    simp only [List.map_cons, leftEntries, leftQueries]
    exact congrArg _ (leftEntries_sum_recorded rest)
  | ⟨⟨.inr _, _⟩, _⟩ :: rest => by
    simp only [List.map_cons, leftEntries, leftQueries]
    exact leftEntries_sum_recorded rest

theorem rightEntries_sum_recorded :
    (asked : List ((entry : (label : L₁ ⊕ L₂) × Sum.elim Payload₁ Payload₂ label) ×
      Sum.elim Position₁ Position₂ entry.1)) →
      rightEntries (asked.map fun query =>
          (⟨query.1.1, ((left.sum right).commitOf answers query.1).1, query.2⟩ :
            (label : L₁ ⊕ L₂) × Sum.elim Com₁ Com₂ label × Sum.elim Position₁ Position₂ label)) =
        (rightQueries asked).map fun query =>
          (⟨query.1.1, (right.commitOf answers query.1).1, query.2⟩ :
            (label : L₂) × Com₂ label × Position₂ label)
  | [] => rfl
  | ⟨⟨.inl _, _⟩, _⟩ :: rest => by
    simp only [List.map_cons, rightEntries, rightQueries]
    exact rightEntries_sum_recorded rest
  | ⟨⟨.inr _, _⟩, _⟩ :: rest => by
    simp only [List.map_cons, rightEntries, rightQueries]
    exact congrArg _ (rightEntries_sum_recorded rest)

theorem sum_commitAll_handles
    (payloads : List ((label : L₁ ⊕ L₂) × Sum.elim Payload₁ Payload₂ label)) :
    ((left.sum right).commitAll answers payloads).map (fun entry =>
        (⟨entry.1, entry.2.1⟩ : (label : L₁ ⊕ L₂) × Sum.elim Com₁ Com₂ label)) =
      payloads.map ((left.sum right).handleOf answers) := by
  simp [Provider.commitAll, Provider.handleOf, Function.comp_def]

variable {left right} in
/-- **The law of the prover's side, of a sum.** Two providers over one primitive that keep the
law keep it as one: the left prover opens the payloads of the left labels at their queries,
and then the right prover the others, with the coins after the left opening phase. -/
theorem Provider.Opens.sum [DecidableEq L₁] [DecidableEq L₂] (leftOpens : left.Opens)
    (rightOpens : right.Opens) : (left.sum right).Opens := by
  intro answers payloads most asked choose distinct members within
  have leftDistinct : ∀ first ∈ leftEntries payloads, ∀ second ∈ leftEntries payloads,
      left.handleOf answers first = left.handleOf answers second → first = second := by
    rintro ⟨one, value⟩ inOne ⟨other, otherValue⟩ inOther same
    obtain ⟨rfl, commitments⟩ := Sigma.mk.inj same
    have whole := distinct _ (mem_leftEntries payloads _ inOne) _
      (mem_leftEntries payloads _ inOther) (by
        change (⟨.inl one, (left.commitOf answers ⟨one, value⟩).1⟩ :
            (label : L₁ ⊕ L₂) × Sum.elim Com₁ Com₂ label) =
          ⟨.inl one, (left.commitOf answers ⟨one, otherValue⟩).1⟩
        exact congrArg (fun commitment =>
          (⟨.inl one, commitment⟩ : (label : L₁ ⊕ L₂) × Sum.elim Com₁ Com₂ label))
          (eq_of_heq commitments))
    obtain ⟨_, values⟩ := Sigma.mk.inj whole
    obtain rfl := eq_of_heq values
    rfl
  have rightDistinct : ∀ first ∈ rightEntries payloads, ∀ second ∈ rightEntries payloads,
      right.handleOf answers first = right.handleOf answers second → first = second := by
    rintro ⟨one, value⟩ inOne ⟨other, otherValue⟩ inOther same
    obtain ⟨rfl, commitments⟩ := Sigma.mk.inj same
    have whole := distinct _ (mem_rightEntries payloads _ inOne) _
      (mem_rightEntries payloads _ inOther) (by
        change (⟨.inr one, (right.commitOf answers ⟨one, value⟩).1⟩ :
            (label : L₁ ⊕ L₂) × Sum.elim Com₁ Com₂ label) =
          ⟨.inr one, (right.commitOf answers ⟨one, otherValue⟩).1⟩
        exact congrArg (fun commitment =>
          (⟨.inr one, commitment⟩ : (label : L₁ ⊕ L₂) × Sum.elim Com₁ Com₂ label))
          (eq_of_heq commitments))
    obtain ⟨_, values⟩ := Sigma.mk.inj whole
    obtain rfl := eq_of_heq values
    rfl
  obtain ⟨⟨⟩, own, opened, leftRun, reachedLeft, firstTable, firstChecked, firstAnswered⟩ :=
    (leftOpens answers (leftEntries payloads) (fun label => most (.inl label))
      (leftQueries asked) choose leftDistinct
      (fun query member => leftEntries_mem payloads
        (members _ (mem_leftQueries asked query member)))
      (fun label => (countP_leftQueries label asked).trans_le (within (.inl label))))
  obtain ⟨⟨⟩, later, second, rightRun, reachedRight, secondTable, secondChecked,
      secondAnswered⟩ :=
    (rightOpens answers (rightEntries payloads) (fun label => most (.inr label))
      (rightQueries asked) (fun later => choose (own ++ later)) rightDistinct
      (fun query member => rightEntries_mem payloads
        (members _ (mem_rightQueries asked query member)))
      (fun label => (countP_rightQueries label asked).trans_le (within (.inr label))))
  have speaks : (left.sum right).respond ((left.sum right).commitAll answers payloads) most
      (asked.map fun query =>
        ⟨query.1.1, ((left.sum right).commitOf answers query.1).1, query.2⟩) =
      (left.respond (left.commitAll answers (leftEntries payloads))
        (fun label => most (.inl label)) ((leftQueries asked).map fun query =>
          ⟨query.1.1, (left.commitOf answers query.1).1, query.2⟩) >>= fun _ =>
        right.respond (right.commitAll answers (rightEntries payloads))
          (fun label => most (.inr label)) ((rightQueries asked).map fun query =>
            ⟨query.1.1, (right.commitOf answers query.1).1, query.2⟩)) := by
    rw [← leftEntries_sum_commitAll left right answers payloads,
      ← rightEntries_sum_commitAll left right answers payloads,
      ← leftEntries_sum_recorded left right answers asked,
      ← rightEntries_sum_recorded left right answers asked]
    rfl
  have whole : Speaking.said (answering answers) (fun path type => some (choose path type))
      ((left.sum right).respond ((left.sum right).commitAll answers payloads) most
        (asked.map fun query =>
          ⟨query.1.1, ((left.sum right).commitOf answers query.1).1, query.2⟩)) [] =
      some ((), own ++ later) := by
    rw [speaks, Speaking.said_bind]
    refine (congrArg (· >>= _) leftRun).trans ?_
    have moved := (Speaking.said_shift (answering answers)
      (fun path type => some (choose path type)) _ own []).trans
      (congrArg (Functor.map fun out : Unit × Path Plain CoinType Coin =>
        (out.1, own ++ out.2)) rightRun)
    rw [List.append_nil] at moved
    exact moved
  rw [whole]
  refine Ends.some_iff.mpr ⟨(opened, second), ?_, joinTables firstTable secondTable, ?_, ?_⟩
  · change ((left.opening (leftEntries (payloads.map ((left.sum right).handleOf answers)))
        fun label => most (.inl label)).bind fun first =>
          (right.opening (rightEntries (payloads.map ((left.sum right).handleOf answers)))
            fun label => most (.inr label)).map fun second => (first, second)).advance
        (own ++ later) = _
    rw [leftEntries_sum_handles, rightEntries_sum_handles, Hearing.advance_append,
      Hearing.advance_bind_of_advance _ _ reachedLeft]
    simp only [Option.bind_some, Hearing.bind]
    rw [Hearing.advance_map, reachedRight]
    rfl
  · have checks : ∀ handles (opened : left.Opened × right.Opened),
        (left.sum right).check handles opened = (do
          let first ← left.check (leftEntries handles) opened.1
          let second ← right.check (rightEntries handles) opened.2
          pure (joinTables first second)) := fun _ _ => rfl
    rw [checks, leftEntries_sum_handles, rightEntries_sum_handles]
    simp [OptionT.run_bind, Option.elimM, simulateQ_bind, firstChecked, secondChecked]
  · rintro ⟨⟨label | label, payload⟩, position⟩ member
    · exact firstAnswered _ (leftQueries_mem asked member)
    · exact secondAnswered _ (rightQueries_mem asked member)

end SumProvider

end Sum

end

end Demonstrandum
