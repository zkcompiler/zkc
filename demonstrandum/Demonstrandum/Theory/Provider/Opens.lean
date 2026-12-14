module

public import Demonstrandum.Theory.Provider

/-!
# The law of the prover's side under the operations on providers

A provider that keeps the law of the prover's side (`Provider.Opens`) keeps it lifted to a
larger primitive that holds its own (`Provider.Opens.lift`): where the larger primitive answers
as one function, the provider's primitive answers as that function at the queries lifted into
it (`restrictAnswers`), and the lifted provider commits, opens and checks as the provider does
under those answers.

Two providers over one primitive that keep the law keep it as their sum (`Provider.Opens.sum`).
The payloads and the queries of the left labels are those of the left provider
(`leftEntries`, `leftQueries`), and likewise on the right; the left prover speaks until the
left opening phase ends, and the right one after it, with the coins chosen after the path of
the left phase. A run of a hearing process with its path (`Hearing.spokenPath`) carries the
step from one phase to the next: a process followed by another runs the other from the path
at which the first ended (`Hearing.spoken_bind_spokenPath`), two speakers that agree wherever
the process has not ended run it alike (`Hearing.spokenPath_congr`), and after that path the
process has ended (`Hearing.after_spokenPath`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

variable {CoinType : Type} {Coin : CoinType → Type}

public section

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
theorem Provider.Opens.lift [DecidableEq Label] (logOf : QueryLog larger → QueryLog prim)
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
  obtain ⟨opened, spoken, table, checked, answered⟩ :=
    opens (restrictAnswers answers) payloads most asked choose
      (fun first inFirst second inSecond same =>
        distinct first inFirst second inSecond (by rw [handles]; exact same)) members within
  refine ⟨opened, ?_, table, ?_, ?_⟩
  · rw [handles, committed, commits]
    exact spoken
  · rw [handles]
    change (simulateQ answers (liftComp (P.check _ opened).run larger)).run = some table
    rw [simulateQ_liftComp_restrict]
    exact checked
  · rw [commits]
    exact answered

end Lift

section Spoken

variable {Message Transcript Later : Type}

/-- A hearing process run with a speaker and a chooser of coins, with its path: the path so far
and then what the process heard and drew, at its end, and the transcript. -/
def Hearing.spokenPath (speak : Path Message CoinType Coin → Option Message)
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type) :
    Hearing Message CoinType Coin Transcript → Path Message CoinType Coin →
      Option (Path Message CoinType Coin × Transcript)
  | .done transcript, before => some (before, transcript)
  | .reject, _ => none
  | .hear next, before =>
    match speak before with
    | some message => (next message).spokenPath speak choose (before ++ [.heard message])
    | none => none
  | .coin type next, before =>
    (next (choose before type)).spokenPath speak choose
      (before ++ [.coin type (choose before type)])

variable (speak : Path Message CoinType Coin → Option Message)
  (choose : Path Message CoinType Coin → (type : CoinType) → Coin type)

/-- The run of a hearing process is its run with its path, without the path. -/
theorem Hearing.spoken_eq_spokenPath :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      hearing.spoken speak choose before = (hearing.spokenPath speak choose before).map Prod.snd
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.spoken, Hearing.spokenPath]
    cases speak before with
    | none => rfl
    | some message => exact Hearing.spoken_eq_spokenPath (next message) _
  | .coin type next, before => by
    simp only [Hearing.spoken, Hearing.spokenPath]
    exact Hearing.spoken_eq_spokenPath (next _) _

/-- A hearing process mapped, run with a speaker and a chooser, is the run mapped. -/
theorem Hearing.spoken_map (change : Transcript → Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      (hearing.map change).spoken speak choose before =
        (hearing.spoken speak choose before).map change
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.map, Hearing.spoken]
    cases speak before with
    | none => rfl
    | some message => exact Hearing.spoken_map change (next message) _
  | .coin type next, before => by
    simp only [Hearing.map, Hearing.spoken]
    exact Hearing.spoken_map change (next _) _

/-- A hearing process followed by another, run with a speaker and a chooser: the other one at
the transcript of the first, from the path at its end. -/
theorem Hearing.spoken_bind_spokenPath (after : Transcript → Hearing Message CoinType Coin Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      (hearing.bind after).spoken speak choose before =
        match hearing.spokenPath speak choose before with
        | some (path, transcript) => (after transcript).spoken speak choose path
        | none => none
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.bind, Hearing.spoken, Hearing.spokenPath]
    cases speak before with
    | none => rfl
    | some message => exact Hearing.spoken_bind_spokenPath after (next message) _
  | .coin type next, before => by
    simp only [Hearing.bind, Hearing.spoken, Hearing.spokenPath]
    exact Hearing.spoken_bind_spokenPath after (next _) _

/-- A run from a path is the run from the rest of it, with the speaker and the chooser told the
start. -/
theorem Hearing.spoken_shift (start : Path Message CoinType Coin) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      hearing.spoken speak choose (start ++ before) =
        hearing.spoken (fun path => speak (start ++ path)) (fun path => choose (start ++ path))
          before
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.spoken]
    cases speak (start ++ before) with
    | none => rfl
    | some message =>
      dsimp only
      rw [List.append_assoc]
      exact Hearing.spoken_shift start (next message) _
  | .coin type next, before => by
    simp only [Hearing.spoken]
    rw [List.append_assoc]
    exact Hearing.spoken_shift start (next _) _

variable [DecidableEq CoinType]

/-- Two speakers that agree wherever a hearing process has not ended run it alike. `root` is
the process from the start, and `hearing` the process after `before`. -/
theorem Hearing.spokenPath_congr (root : Hearing Message CoinType Coin Transcript)
    (other : Path Message CoinType Coin → Option Message)
    (agree : ∀ path, root.after path = none → speak path = other path) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      (∀ rest, root.after (before ++ rest) = hearing.after rest) →
        hearing.spokenPath speak choose before = hearing.spokenPath other choose before
  | .done _, _, _ => rfl
  | .reject, _, _ => rfl
  | .hear next, before, along => by
    have same : speak before = other before :=
      agree before (by simpa [Hearing.after] using along [])
    simp only [Hearing.spokenPath, same]
    cases other before with
    | none => rfl
    | some message =>
      exact Hearing.spokenPath_congr root other agree (next message) _ fun rest => by
        rw [List.append_assoc, along]
        simp [Hearing.after]
  | .coin type next, before, along => by
    simp only [Hearing.spokenPath]
    exact Hearing.spokenPath_congr root other agree (next _) _ fun rest => by
      rw [List.append_assoc, along]
      simp [Hearing.after]

/-- Where a run ends, the process ends after the path that it heard and drew, whatever comes
after. -/
theorem Hearing.after_spokenPath :
    (hearing : Hearing Message CoinType Coin Transcript) →
      (before path : Path Message CoinType Coin) → (transcript : Transcript) →
      hearing.spokenPath speak choose before = some (path, transcript) →
        ∃ own, path = before ++ own ∧ ∀ rest, hearing.after (own ++ rest) = some (transcript, rest)
  | .done _, before, path, transcript, ended => by
    simp only [Hearing.spokenPath, Option.some.injEq, Prod.mk.injEq] at ended
    obtain ⟨rfl, rfl⟩ := ended
    exact ⟨[], by simp, fun rest => by simp [Hearing.after]⟩
  | .reject, _, _, _, ended => by simp [Hearing.spokenPath] at ended
  | .hear next, before, path, transcript, ended => by
    simp only [Hearing.spokenPath] at ended
    cases said : speak before with
    | none => simp [said] at ended
    | some message =>
      simp only [said] at ended
      obtain ⟨own, rfl, ends⟩ := Hearing.after_spokenPath (next message) _ _ _ ended
      exact ⟨.heard message :: own, by simp, fun rest => by simpa [Hearing.after] using ends rest⟩
  | .coin type next, before, path, transcript, ended => by
    simp only [Hearing.spokenPath] at ended
    obtain ⟨own, rfl, ends⟩ := Hearing.after_spokenPath (next _) _ _ _ ended
    exact ⟨.coin type (choose before type) :: own, by simp,
      fun rest => by simpa [Hearing.after] using ends rest⟩

end Spoken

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
  obtain ⟨first, firstSpoken, firstTable, firstChecked, firstAnswered⟩ :=
    leftOpens answers (leftEntries payloads) (fun label => most (.inl label)) (leftQueries asked)
      choose leftDistinct
      (fun query member => leftEntries_mem payloads
        (members _ (mem_leftQueries asked query member)))
      (fun label => (countP_leftQueries label asked).trans_le (within (.inl label)))
  rw [Hearing.spoken_eq_spokenPath] at firstSpoken
  obtain ⟨⟨path, opened⟩, found, rfl⟩ := Option.map_eq_some_iff.mp firstSpoken
  obtain ⟨own, along, ends⟩ := Hearing.after_spokenPath _ choose _ [] path _ found
  rw [along, List.nil_append] at found
  obtain ⟨second, secondSpoken, secondTable, secondChecked, secondAnswered⟩ :=
    rightOpens answers (rightEntries payloads) (fun label => most (.inr label))
      (rightQueries asked) (fun later => choose (own ++ later)) rightDistinct
      (fun query member => rightEntries_mem payloads
        (members _ (mem_rightQueries asked query member)))
      (fun label => (countP_rightQueries label asked).trans_le (within (.inr label)))
  have speaks : (left.sum right).respond ((left.sum right).commitAll answers payloads) most
      (asked.map fun query =>
        ⟨query.1.1, ((left.sum right).commitOf answers query.1).1, query.2⟩) =
      fun later =>
        match (left.opening ((leftEntries payloads).map (left.handleOf answers))
            fun label => most (.inl label)).after later with
        | some (_, rest) => right.respond (right.commitAll answers (rightEntries payloads))
            (fun label => most (.inr label)) ((rightQueries asked).map fun query =>
              ⟨query.1.1, (right.commitOf answers query.1).1, query.2⟩) rest
        | none => left.respond (left.commitAll answers (leftEntries payloads))
            (fun label => most (.inl label)) ((leftQueries asked).map fun query =>
              ⟨query.1.1, (left.commitOf answers query.1).1, query.2⟩) later := by
    funext later
    rw [← leftEntries_sum_handles left right answers payloads,
      ← sum_commitAll_handles left right answers payloads,
      ← leftEntries_sum_commitAll left right answers payloads,
      ← rightEntries_sum_commitAll left right answers payloads,
      ← leftEntries_sum_recorded left right answers asked,
      ← rightEntries_sum_recorded left right answers asked]
    rfl
  refine ⟨(opened, second), ?_, joinTables firstTable secondTable, ?_, ?_⟩
  · change ((left.opening (leftEntries (payloads.map ((left.sum right).handleOf answers)))
        fun label => most (.inl label)).bind fun first =>
          (right.opening (rightEntries (payloads.map ((left.sum right).handleOf answers)))
            fun label => most (.inr label)).map fun second => (first, second)).spoken _ choose
        [] = _
    rw [leftEntries_sum_handles, rightEntries_sum_handles, speaks,
      Hearing.spoken_bind_spokenPath,
      Hearing.spokenPath_congr _ choose
        (left.opening ((leftEntries payloads).map (left.handleOf answers))
          fun label => most (.inl label)) _ (fun later ended => ?_) _ []
        (fun _ => rfl), found]
    · dsimp only
      rw [Hearing.spoken_map, ← List.append_nil own, Hearing.spoken_shift]
      simp only [ends]
      exact congrArg (Option.map fun second => (opened, second)) secondSpoken
    · simp only [ended]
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
