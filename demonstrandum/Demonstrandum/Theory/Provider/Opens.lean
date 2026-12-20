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
The payloads of the left labels are those of the left provider (`leftEntries`), and a query at a
name of a left label is a query of the left provider at the name's position among the left
entries (`leftNamed`, `leftEntries_getElem?`), and likewise on the right; the joined table
answers it from the left table there. The prover of the opening phase is the left prover and
then the right one, which says from the path of the left phase, with the coins chosen after
that path (`Speaking.said_bind`, `Speaking.said_shift`).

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

/-- **A provider whose tables answer within the handles answers within them lifted.** -/
theorem Provider.lift_answersWithin [DecidableEq Label] (logOf : QueryLog larger → QueryLog prim)
    {P : Provider prim Plain Label CoinType Coin Position Reply Com Payload}
    (within : P.AnswersWithin) :
    (P.lift larger logOf).AnswersWithin := by
  intro handles opened
  change AnswerTable.within handles <$> OptionT.mk (liftComp (P.check handles opened).run _) =
    OptionT.mk (liftComp (P.check handles opened).run _)
  conv_rhs => rw [← within handles opened]
  apply OptionT.ext
  simp only [OptionT.run_map, OptionT.run_mk, liftComp_map]

/-- **The law of the prover's side, lifted.** A provider that keeps the law keeps it lifted to a
larger primitive that holds its own. -/
theorem Provider.Opens.lift [DecidableEq Label] [DecidableEq CoinType]
    (logOf : QueryLog larger → QueryLog prim)
    {P : Provider prim Plain Label CoinType Coin Position Reply Com Payload} (opens : P.Opens) :
    (P.lift larger logOf).Opens := by
  intro answers payloads most asked choose members within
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
    (opens (restrictAnswers answers) payloads most asked choose members within)
  have restricted : (⟨fun asked => simulateQ (answering answers)
      (liftM (prim.query asked) : OracleComp larger _)⟩ : QueryImpl prim Option) =
      answering (restrictAnswers answers) := by
    congr 1
  have run := Speaking.said_through (fun plain : Plain => plain)
    (⟨fun asked => liftM (prim.query asked)⟩ : QueryImpl prim (OracleComp larger))
    (answering answers) (fun path type => some (choose path type))
    (P.respond (P.commitAll (restrictAnswers answers) payloads) most asked) []
  have unchanged : (fun out : Unit × Path Plain CoinType Coin => (out.1, out.2)) = id := rfl
  rw [restricted] at run
  simp only [Path.mapHeard_id] at run
  rw [unchanged, id_map] at run
  change Ends (P.opening (payloads.map ((P.lift larger logOf).handleOf answers)) most) _
    (Speaking.said (answering answers) _ (simulateQ (Speaking.through _ _)
      (P.respond ((P.lift larger logOf).commitAll answers payloads) most _)) [])
  rw [handles, committed, run, found]
  refine Ends.some_iff.mpr ⟨opened, reached, table, ?_, answered⟩
  change (simulateQ answers (liftComp (P.check _ opened).run larger)).run = some table
  rw [simulateQ_liftComp_restrict]
  exact checked

end Lift

section Sum

variable {L₁ L₂ : Type}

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

/-- **A name of a left label is a name among the left entries.** Where an entry of a left label
is at a name, it is at the name's position among the left entries: the number of left labels
before it. -/
theorem leftEntries_getElem? {Family : L₁ ⊕ L₂ → Type} {label : L₁} {value : Family (.inl label)} :
    (entries : List ((label : L₁ ⊕ L₂) × Family label)) → (name : Nat) →
      entries[name]? = some ⟨.inl label, value⟩ →
        (leftEntries entries)[leftIndex (entries.map Sigma.fst) name]? = some ⟨label, value⟩
  | [], _, found => by simp at found
  | ⟨.inl _, _⟩ :: _, 0, found => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq, Sum.inl.injEq] at found
    obtain ⟨rfl, same⟩ := found
    obtain rfl := eq_of_heq same
    simp [leftEntries, leftIndex]
  | ⟨.inr _, _⟩ :: _, 0, found => by simp at found
  | ⟨.inl _, _⟩ :: rest, name + 1, found => by
    have inner := leftEntries_getElem? rest name (by simpa using found)
    simpa [leftEntries, leftIndex, List.take_succ_cons, List.countP_cons] using inner
  | ⟨.inr _, _⟩ :: rest, name + 1, found => by
    have inner := leftEntries_getElem? rest name (by simpa using found)
    simpa [leftEntries, leftIndex, List.take_succ_cons, List.countP_cons] using inner

/-- **A name of a right label is a name among the right entries.** -/
theorem rightEntries_getElem? {Family : L₁ ⊕ L₂ → Type} {label : L₂} {value : Family (.inr label)} :
    (entries : List ((label : L₁ ⊕ L₂) × Family label)) → (name : Nat) →
      entries[name]? = some ⟨.inr label, value⟩ →
        (rightEntries entries)[rightIndex (entries.map Sigma.fst) name]? = some ⟨label, value⟩
  | [], _, found => by simp at found
  | ⟨.inr _, _⟩ :: _, 0, found => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq, Sum.inr.injEq] at found
    obtain ⟨rfl, same⟩ := found
    obtain rfl := eq_of_heq same
    simp [rightEntries, rightIndex]
  | ⟨.inl _, _⟩ :: _, 0, found => by simp at found
  | ⟨.inl _, _⟩ :: rest, name + 1, found => by
    have inner := rightEntries_getElem? rest name (by simpa using found)
    simpa [rightEntries, rightIndex, List.take_succ_cons, List.countP_cons] using inner
  | ⟨.inr _, _⟩ :: rest, name + 1, found => by
    have inner := rightEntries_getElem? rest name (by simpa using found)
    simpa [rightEntries, rightIndex, List.take_succ_cons, List.countP_cons] using inner

variable {Position : L₁ ⊕ L₂ → Type}

theorem mem_leftNamed (labels : List (L₁ ⊕ L₂)) :
    (asked : List ((label : L₁ ⊕ L₂) × Nat × Position label)) →
      (query : (label : L₁) × Nat × Position (.inl label)) → query ∈ leftNamed labels asked →
        ∃ name, (⟨.inl query.1, name, query.2.2⟩ : (label : L₁ ⊕ L₂) × Nat × Position label) ∈
          asked ∧ query.2.1 = leftIndex labels name
  | [], _, member => by simp [leftNamed] at member
  | ⟨.inl label, name, position⟩ :: rest, query, member => by
    simp only [leftNamed, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨name, List.mem_cons_self, rfl⟩
    · obtain ⟨other, inside, same⟩ := mem_leftNamed labels rest query member
      exact ⟨other, List.mem_cons_of_mem _ inside, same⟩
  | ⟨.inr _, _, _⟩ :: rest, query, member => by
    obtain ⟨other, inside, same⟩ := mem_leftNamed labels rest query member
    exact ⟨other, List.mem_cons_of_mem _ inside, same⟩

theorem mem_rightNamed (labels : List (L₁ ⊕ L₂)) :
    (asked : List ((label : L₁ ⊕ L₂) × Nat × Position label)) →
      (query : (label : L₂) × Nat × Position (.inr label)) → query ∈ rightNamed labels asked →
        ∃ name, (⟨.inr query.1, name, query.2.2⟩ : (label : L₁ ⊕ L₂) × Nat × Position label) ∈
          asked ∧ query.2.1 = rightIndex labels name
  | [], _, member => by simp [rightNamed] at member
  | ⟨.inl _, _, _⟩ :: rest, query, member => by
    obtain ⟨other, inside, same⟩ := mem_rightNamed labels rest query member
    exact ⟨other, List.mem_cons_of_mem _ inside, same⟩
  | ⟨.inr label, name, position⟩ :: rest, query, member => by
    simp only [rightNamed, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨name, List.mem_cons_self, rfl⟩
    · obtain ⟨other, inside, same⟩ := mem_rightNamed labels rest query member
      exact ⟨other, List.mem_cons_of_mem _ inside, same⟩

theorem leftNamed_mem (labels : List (L₁ ⊕ L₂)) {label : L₁} {name : Nat}
    {position : Position (.inl label)} :
    (asked : List ((label : L₁ ⊕ L₂) × Nat × Position label)) →
      (⟨.inl label, name, position⟩ : (label : L₁ ⊕ L₂) × Nat × Position label) ∈ asked →
      (⟨label, leftIndex labels name, position⟩ : (label : L₁) × Nat × Position (.inl label)) ∈
        leftNamed labels asked
  | [], member => by simp at member
  | ⟨.inl _, _, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp only [Sigma.mk.injEq, Sum.inl.injEq] at same
      obtain ⟨rfl, same⟩ := same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq same)
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (leftNamed_mem labels rest member)
  | ⟨.inr _, _, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp at same
    · exact leftNamed_mem labels rest member

theorem rightNamed_mem (labels : List (L₁ ⊕ L₂)) {label : L₂} {name : Nat}
    {position : Position (.inr label)} :
    (asked : List ((label : L₁ ⊕ L₂) × Nat × Position label)) →
      (⟨.inr label, name, position⟩ : (label : L₁ ⊕ L₂) × Nat × Position label) ∈ asked →
      (⟨label, rightIndex labels name, position⟩ : (label : L₂) × Nat × Position (.inr label)) ∈
        rightNamed labels asked
  | [], member => by simp at member
  | ⟨.inl _, _, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp at same
    · exact rightNamed_mem labels rest member
  | ⟨.inr _, _, _⟩ :: rest, member => by
    simp only [List.mem_cons] at member
    rcases member with same | member
    · simp only [Sigma.mk.injEq, Sum.inr.injEq] at same
      obtain ⟨rfl, same⟩ := same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq same)
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (rightNamed_mem labels rest member)

theorem countP_leftNamed [DecidableEq L₁] [DecidableEq L₂] (label : L₁)
    (labels : List (L₁ ⊕ L₂)) :
    (asked : List ((label : L₁ ⊕ L₂) × Nat × Position label)) →
      (leftNamed labels asked).countP (fun query => decide (query.1 = label)) =
        asked.countP fun query => decide (query.1 = .inl label)
  | [] => rfl
  | ⟨.inl _, _, _⟩ :: rest => by
    simp [leftNamed, List.countP_cons, countP_leftNamed label labels rest]
  | ⟨.inr _, _, _⟩ :: rest => by
    simp [leftNamed, countP_leftNamed label labels rest]

theorem countP_rightNamed [DecidableEq L₁] [DecidableEq L₂] (label : L₂)
    (labels : List (L₁ ⊕ L₂)) :
    (asked : List ((label : L₁ ⊕ L₂) × Nat × Position label)) →
      (rightNamed labels asked).countP (fun query => decide (query.1 = label)) =
        asked.countP fun query => decide (query.1 = .inr label)
  | [] => rfl
  | ⟨.inl _, _, _⟩ :: rest => by
    simp [rightNamed, countP_rightNamed label labels rest]
  | ⟨.inr _, _, _⟩ :: rest => by
    simp [rightNamed, List.countP_cons, countP_rightNamed label labels rest]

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

/-- What a sum committed to has the labels of the payloads. -/
theorem sum_commitAll_labels
    (payloads : List ((label : L₁ ⊕ L₂) × Sum.elim Payload₁ Payload₂ label)) :
    ((left.sum right).commitAll answers payloads).map Sigma.fst = payloads.map Sigma.fst := by
  simp [Provider.commitAll, Function.comp_def]

/-- The handles of payloads have the labels of the payloads. -/
theorem sum_handles_labels
    (payloads : List ((label : L₁ ⊕ L₂) × Sum.elim Payload₁ Payload₂ label)) :
    (payloads.map ((left.sum right).handleOf answers)).map Sigma.fst = payloads.map Sigma.fst := by
  simp [Provider.handleOf, Function.comp_def]

theorem sum_commitAll_handles
    (payloads : List ((label : L₁ ⊕ L₂) × Sum.elim Payload₁ Payload₂ label)) :
    ((left.sum right).commitAll answers payloads).map (fun entry =>
        (⟨entry.1, entry.2.1⟩ : (label : L₁ ⊕ L₂) × Sum.elim Com₁ Com₂ label)) =
      payloads.map ((left.sum right).handleOf answers) := by
  simp [Provider.commitAll, Provider.handleOf, Function.comp_def]

variable {left right} in
/-- **The law of the prover's side, of a sum.** Two providers over one primitive that keep the
law keep it as one: the left prover opens the payloads of the left labels at their queries, each
at its name among the left entries, and then the right prover the others, with the coins after
the left opening phase; the joined table answers a name of a left label from the left table at
the name's position among the left entries. -/
theorem Provider.Opens.sum [DecidableEq L₁] [DecidableEq L₂] (leftOpens : left.Opens)
    (rightOpens : right.Opens) : (left.sum right).Opens := by
  intro answers payloads most asked choose members within
  let labels := payloads.map Sigma.fst
  obtain ⟨⟨⟩, own, opened, leftRun, reachedLeft, firstTable, firstChecked, firstAnswered⟩ :=
    (leftOpens answers (leftEntries payloads) (fun label => most (.inl label))
      (leftNamed labels asked) choose
      (fun query member => by
        obtain ⟨name, inside, same⟩ := mem_leftNamed labels asked query member
        obtain ⟨payload, found⟩ := members _ inside
        exact ⟨payload, same ▸ leftEntries_getElem? payloads name found⟩)
      (fun label => (countP_leftNamed label labels asked).trans_le (within (.inl label))))
  obtain ⟨⟨⟩, later, second, rightRun, reachedRight, secondTable, secondChecked,
      secondAnswered⟩ :=
    (rightOpens answers (rightEntries payloads) (fun label => most (.inr label))
      (rightNamed labels asked) (fun later => choose (own ++ later))
      (fun query member => by
        obtain ⟨name, inside, same⟩ := mem_rightNamed labels asked query member
        obtain ⟨payload, found⟩ := members _ inside
        exact ⟨payload, same ▸ rightEntries_getElem? payloads name found⟩)
      (fun label => (countP_rightNamed label labels asked).trans_le (within (.inr label))))
  have speaks : (left.sum right).respond ((left.sum right).commitAll answers payloads) most
      asked =
      (left.respond (left.commitAll answers (leftEntries payloads))
        (fun label => most (.inl label)) (leftNamed labels asked) >>= fun _ =>
        right.respond (right.commitAll answers (rightEntries payloads))
          (fun label => most (.inr label)) (rightNamed labels asked)) := by
    rw [← leftEntries_sum_commitAll left right answers payloads,
      ← rightEntries_sum_commitAll left right answers payloads]
    change left.respond _ _ (leftNamed (((left.sum right).commitAll answers payloads).map
        Sigma.fst) asked) >>= (fun _ => right.respond _ _ (rightNamed
          (((left.sum right).commitAll answers payloads).map Sigma.fst) asked)) = _
    rw [sum_commitAll_labels]
    rfl
  have whole : Speaking.said (answering answers) (fun path type => some (choose path type))
      ((left.sum right).respond ((left.sum right).commitAll answers payloads) most asked) [] =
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
  refine Ends.some_iff.mpr ⟨(opened, second), ?_, joinNamed labels firstTable secondTable, ?_, ?_⟩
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
          pure (joinNamed (handles.map Sigma.fst) first second)) := fun _ _ => rfl
    rw [checks, leftEntries_sum_handles, rightEntries_sum_handles, sum_handles_labels]
    simp [OptionT.run_bind, Option.elimM, simulateQ_bind, firstChecked, secondChecked, labels]
  · rintro ⟨label | label, name, position⟩ member payload found
    · have labelAt : labels[name]? = some (.inl label) := by
        simp [labels, List.getElem?_map, found]
      change (match labels[name]? with
        | some (.inl _) => firstTable label (leftIndex labels name) position
        | _ => none) = some (left.read label payload position)
      rw [labelAt]
      exact firstAnswered _ (leftNamed_mem labels asked member) payload
        (leftEntries_getElem? payloads name found)
    · have labelAt : labels[name]? = some (.inr label) := by
        simp [labels, List.getElem?_map, found]
      change (match labels[name]? with
        | some (.inr _) => secondTable label (rightIndex labels name) position
        | _ => none) = some (right.read label payload position)
      rw [labelAt]
      exact secondAnswered _ (rightNamed_mem labels asked member) payload
        (rightEntries_getElem? payloads name found)

/-- The joined table of two tables that answer within the left and the right entries answers
within the handles: a left label is answered at a name only where the name holds a left label,
and then at its name among the left entries, which holds the same label. -/
theorem within_joinNamed [DecidableEq L₁] [DecidableEq L₂] {Com : L₁ ⊕ L₂ → Type}
    (handles : Handles (L₁ ⊕ L₂) Com)
    (first : AnswerTable L₁ (Name L₁) Position₁ Reply₁)
    (second : AnswerTable L₂ (Name L₂) Position₂ Reply₂) :
    AnswerTable.within handles (joinNamed (handles.map Sigma.fst)
        (AnswerTable.within (leftEntries handles) first)
        (AnswerTable.within (rightEntries handles) second)) =
      joinNamed (handles.map Sigma.fst) (AnswerTable.within (leftEntries handles) first)
        (AnswerTable.within (rightEntries handles) second) := by
  funext label name position
  have labelAt : (handles.map Sigma.fst)[name]? = handles[name]?.map Sigma.fst :=
    List.getElem?_map
  rcases found : handles[name]? with _ | ⟨other, value⟩
  · cases label <;>
      simp [AnswerTable.within, joinNamed, labelAt, found]
  · rcases label with label | label <;> rcases other with other | other
    · have inner := leftEntries_getElem? handles name found
      by_cases same : other = label
      · subst same
        simp [AnswerTable.within, joinNamed, labelAt, found, inner]
      · simp [AnswerTable.within, joinNamed, labelAt, found, same, inner]
    · simp [AnswerTable.within, joinNamed, labelAt, found]
    · simp [AnswerTable.within, joinNamed, labelAt, found]
    · have inner := rightEntries_getElem? handles name found
      by_cases same : other = label
      · subst same
        simp [AnswerTable.within, joinNamed, labelAt, found, inner]
      · simp [AnswerTable.within, joinNamed, labelAt, found, same, inner]

/-- **The sum of two providers whose tables answer within the handles answers within them.** -/
theorem Provider.sum_answersWithin [DecidableEq L₁] [DecidableEq L₂]
    (leftWithin : left.AnswersWithin) (rightWithin : right.AnswersWithin) :
    (left.sum right).AnswersWithin := by
  intro handles opened
  change AnswerTable.within handles <$> (do
      let first ← left.check (leftEntries handles) opened.1
      let second ← right.check (rightEntries handles) opened.2
      pure (joinNamed (handles.map Sigma.fst) first second)) =
    (do
      let first ← left.check (leftEntries handles) opened.1
      let second ← right.check (rightEntries handles) opened.2
      pure (joinNamed (handles.map Sigma.fst) first second))
  rw [← leftWithin (leftEntries handles) opened.1, ← rightWithin (rightEntries handles) opened.2]
  simp only [bind_map_left, map_bind, map_pure]
  refine bind_congr fun first => bind_congr fun second => ?_
  exact congrArg pure (within_joinNamed handles first second)

end SumProvider

end Sum

end

end Demonstrandum
