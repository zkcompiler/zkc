module

public import Demonstrandum.Theory.Provider.Compile
public import Demonstrandum.Theory.Provider.Opens
public import Demonstrandum.Theory.Commitment.Referee
public import Demonstrandum.Theory.Line.Route
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-!
# The log of a hash, and runs under the hash that logs its queries

For a hash of one range (`Query →ₒ Digest`), this module states the parts of a log (`Hashed.Apart`,
`Hashed.Closed`, `Hashed.Rooted`), the state of the hash in the game of a commitment
(`Hashed.State`: the cache, the log and the roots noted), the hash drawn as it is asked that logs
its queries (`Hashed.logged`), and runs of a program under it (`Hashed.Runs`): a run adds to the log
and notes nothing (`Hashed.Grows`), and a query adds its entry (`Hashed.Runs.query_logged`). A
search of a list at whose every item is the one value or nothing finds the value
(`findSome?_of_agree`).

What a commitment over the hash supplies for soundness, and the bound of its game, are at rules of
openings (`Demonstrandum.Opening.Hash.Sound`, `Demonstrandum.Opening.Hash.bounded`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- A search that finds one value at an item of a list, and at every other item that value or
nothing, finds that value. -/
theorem findSome?_of_agree {Item Value : Type} (pick : Item → Option Value) (value : Value)
    (item : Item) : (items : List Item) → item ∈ items → pick item = some value →
      (∀ other ∈ items, pick other = none ∨ pick other = some value) →
      items.findSome? pick = some value
  | [], member, _, _ => absurd member List.not_mem_nil
  | first :: rest, member, found, agree => by
    rcases agree first List.mem_cons_self with nothing | same
    · rw [List.findSome?_cons_of_isNone (by simp [nothing])]
      have later : item ∈ rest := by
        rcases List.mem_cons.mp member with here | there
        · subst here
          rw [found] at nothing
          cases nothing
        · exact there
      exact findSome?_of_agree pick value item rest later found fun other inside =>
        agree other (List.mem_cons_of_mem _ inside)
    · simp [same]

namespace Hashed

/-! ## Parts of the log of the hash -/

section Log

variable {Query Digest : Type}

/-- Two entries of a log with one answer have the same query. -/
def Apart (log : QueryLog (Query →ₒ Digest)) : Prop :=
  ∀ first ∈ log, ∀ second ∈ log, (first.2 : Digest) = second.2 → first.1 = second.1

/-- A part of a log holds every entry of the log that answers a digest taken by a query of the
part. -/
def Closed (children : Query → List Digest) (full part : QueryLog (Query →ₒ Digest)) : Prop :=
  ∀ node ∈ part, ∀ entry ∈ full, (entry.2 : Digest) ∈ children node.1 → entry ∈ part

/-- A part of a log holds every entry of the log that answers a digest. -/
def Rooted (root : Digest) (full part : QueryLog (Query →ₒ Digest)) : Prop :=
  ∀ entry ∈ full, (entry.2 : Digest) = root → entry ∈ part

end Log

/-! ## The state of the hash, and runs under the logged hash -/

/-- The state of the hash in the game of a commitment: the cache of the hash drawn as it is asked,
the log, and the roots noted with their logs. -/
abbrev State (Query Digest Label : Type) : Type :=
  CommitmentPackage.Trace (Query →ₒ Digest).QueryCache (Query →ₒ Digest) Label fun _ => Digest

/-- The hash drawn as it is asked, logging its queries, over its state in the game of a
commitment. -/
abbrev logged (Query Digest Label : Type) [DecidableEq Query] [SampleableType Digest] :
    QueryImpl (Query →ₒ Digest) (StateT (State Query Digest Label) ProbComp) :=
  CommitmentPackage.logged (Query →ₒ Digest).randomOracle

section Runs

variable {Query Digest Label : Type}

/-- A state of the hash after another, in a run that asks the hash and notes nothing: the log
holds the earlier log, the roots noted are those noted, and at most `count` entries are
added. -/
structure Grows (before after : State Query Digest Label) (count : Nat) : Prop where
  /-- The log holds the earlier log. -/
  logged : before.2.1 ⊆ after.2.1
  /-- The roots noted are those noted before. -/
  seen : after.2.2 = before.2.2
  /-- At most `count` entries are added. -/
  bound : after.2.1.length ≤ before.2.1.length + count

/-- A state grows to itself, by any count. -/
theorem Grows.refl (state : State Query Digest Label) (count : Nat) : Grows state state count :=
  ⟨fun _ member => member, rfl, Nat.le_add_right _ _⟩

/-- States that grow one after another grow by the sum. -/
theorem Grows.trans {before middle after : State Query Digest Label} {count more : Nat}
    (first : Grows before middle count) (second : Grows middle after more) :
    Grows before after (count + more) :=
  ⟨fun _ member => second.logged (first.logged member), second.seen.trans first.seen, by
    rw [← Nat.add_assoc]
    exact second.bound.trans (Nat.add_le_add_right first.bound _)⟩

variable [DecidableEq Query] [SampleableType Digest] {α β : Type}
  {before after : State Query Digest Label}

/-- A program over the hash, run under the logged hash from a state, may give a result and a
state. -/
def Runs (program : OracleComp (Query →ₒ Digest) α) (before : State Query Digest Label)
    (result : α) (after : State Query Digest Label) : Prop :=
  (result, after) ∈ support ((simulateQ (logged Query Digest Label) program).run before)

/-- A run of one program and then another passes a result and a state of the first. -/
theorem Runs.bind {program : OracleComp (Query →ₒ Digest) α}
    {next : α → OracleComp (Query →ₒ Digest) β} {result : β}
    (ran : Runs (program >>= next) before result after) :
    ∃ value middle, Runs program before value middle ∧ Runs (next value) middle result after := by
  simp only [Runs, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at ran
  obtain ⟨⟨value, middle⟩, first, second⟩ := ran
  exact ⟨value, middle, first, second⟩

/-- A program that gives a value gives it and leaves the state as it was. -/
theorem Runs.pure_eq {value result : α}
    (ran : Runs (pure value) before result after) : result = value ∧ after = before := by
  simpa only [Runs, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] using ran

/-- A query of the hash adds its entry to the log. -/
theorem Runs.query_logged {asked : Query} {reply : Digest}
    (ran : Runs (liftM ((Query →ₒ Digest).query asked)) before reply after) :
    Grows before after 1 ∧ ⟨asked, reply⟩ ∈ after.2.1 := by
  simp only [Runs, simulateQ_spec_query, logged, CommitmentPackage.logged,
    StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at ran
  obtain ⟨⟨_, _⟩, _, rfl, rfl⟩ := ran
  exact ⟨⟨List.subset_append_left _ _, rfl, by simp⟩,
    List.mem_append_right _ List.mem_cons_self⟩

/-- A run of one program that may fail and then another: the first fails, and so does the run,
or the run passes a result and a state of the first. -/
theorem Runs.some_bind {program : OptionT (OracleComp (Query →ₒ Digest)) α}
    {next : α → OptionT (OracleComp (Query →ₒ Digest)) β} {result : Option β}
    (ran : Runs (program >>= next).run before result after) :
    (Runs program.run before none after ∧ result = none) ∨
      ∃ value middle, Runs program.run before (some value) middle ∧
        Runs (next value).run middle result after := by
  simp only [OptionT.run_bind, Option.elimM] at ran
  obtain ⟨_ | value, middle, first, second⟩ := ran.bind
  · have ended : result = none ∧ after = middle := Runs.pure_eq second
    exact .inl ⟨ended.2.symm ▸ first, ended.1⟩
  · exact .inr ⟨value, middle, first, second⟩

end Runs

/-! ## The class of the queries that are counted -/

/-- Every query of the hash is counted, in one class. -/
def classes (Query : Type) (hashed : Key) : List (Key × (Query → Bool)) :=
  [(hashed, fun _ => true)]

end Hashed

end

end Demonstrandum
