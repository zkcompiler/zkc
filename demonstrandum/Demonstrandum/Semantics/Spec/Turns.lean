module

public import Demonstrandum.Semantics.Spec.Signature

/-!
# The rounds of a process, for a program

`rounds` and `search` (`Demonstrandum.Semantics.Spec.Value`) are over any monad, and what follows a
round goes on inside the monad's `bind`. A program that runs them on processes comes back to each
round once those after it are done, so its stack has a place for every round.

`turns` is `search` on processes (`search_eq_turns`), and looks at a round first. Where the round
performs no operation, its value is there, and going on is the last thing that is computed: the
stack of a program has nothing of such a round. Where a round performs one, the rest waits for the
reply, as it does in `search`. So the stack has a place for each round that asks a package, though
the reply is there at once, until all that runs under the package is done (`runMeaning`, in
`Demonstrandum.Semantics.Spec.Eval`). A loop to its bound is a search that finds nothing
(`loopTurns`), and carries the items of the rounds that are done beside its state
(`rounds_eq_loopTurns`).

This module gives nothing a meaning. The interpreter is defined by `rounds` and `search`, and
compiled code has `loopTurns` and `turns` in their places (`loopMeaning_eq` and `searchMeaning_eq`,
in `Demonstrandum.Semantics.Spec.Eval`).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {σ ρ ι : Type}

/-- The rounds that are left of a search, after those that are done. A round that performs no
operation and ends nothing is followed by a call of this function and by nothing else. The other
rounds are followed as in `searchFrom`, by a function that is written in another way: of two that
are equal the compiler makes one, and calls that one in both places. -/
def turns (body : Nat → σ → Process I (σ ⊕ ρ)) : (left done : Nat) → σ → Process I (σ ⊕ ρ)
  | 0, _, state => pure (.inl state)
  | left + 1, done, state =>
    let round := body done state
    match OracleComp.toFreeM round with
    | .pure (.inl next) => turns body left (done + 1) next
    | _ => round >>= Sum.elim (turns body left (done + 1)) fun result => pure (.inr result)

/-- The rounds of a loop to its bound: the state after the last one, and the items in order. -/
def loopTurns (count : Nat) (body : Nat → σ → Process I (σ × ι)) (start : σ) :
    Process I (σ × Array ι) :=
  (fun
    | .inl last => last
    | .inr found => found.elim) <$>
    turns (ρ := Empty) (fun round (state, gathered) =>
      (fun (next, item) => .inl (next, gathered.push item)) <$> body round state)
      count 0 (start, #[])

end

public section

section

variable {m : Type → Type} [Monad m] [LawfulMonad m] {σ ι : Type}

/-- The rounds that are left of a loop, after those whose items are collected, are a search that
finds nothing. -/
private theorem collectFrom_eq_searchFrom {count : Nat} (body : Nat → σ → m (σ × ι)) :
    (left : Nat) → (collected : Array ((_ : Fin count) × ι)) → (within : left ≤ count) →
    (size : collected.size = count - left) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) → (state : σ) →
    (fun result => (.inl (result.2, Array.ofFn result.1) : (σ × Array ι) ⊕ Empty)) <$>
        (collectFrom (m := StateT σ m) (β := fun _ => ι)
          (fun round => StateT.mk fun state => Prod.swap <$> body round.val state)
          collected left within size inOrder).run state =
      searchFrom (fun round (state, gathered) =>
          (fun (next, item) => .inl (next, gathered.push item)) <$> body round state)
        left (count - left) (state, collected.map Sigma.snd)
  | 0, collected, _, size, inOrder, state => by
    simp only [collectFrom, StateT.run_pure, map_pure, searchFrom]
    congr 3
    apply Array.ext
    · simp [size]
    · intro index _ _
      simp only [Array.getElem_ofFn, Array.getElem_map]
      exact eq_of_heq (eqRec_heq (φ := fun _ => ι) _ _)
  | left + 1, collected, within, size, inOrder, state => by
    simp only [collectFrom, searchFrom, StateT.run_bind, StateT.run_mk, map_bind, bind_map_left]
    congr 1
    funext passed
    refine (collectFrom_eq_searchFrom body left _ (by omega) _ _ _).trans ?_
    rw [show count - (left + 1) + 1 = count - left by omega, Array.map_push]
    rfl

end

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {σ ρ ι : Type}

private theorem searchFrom_eq_turns (body : Nat → σ → Process I (σ ⊕ ρ)) :
    (left done : Nat) → (state : σ) →
      searchFrom body left done state = turns body left done state
  | 0, _, _ => rfl
  | left + 1, done, state => by
    have follows : searchFrom body (left + 1) done state = body done state >>=
        Sum.elim (turns body left (done + 1)) fun result => pure (.inr result) :=
      congrArg (body done state >>= ·) <| funext fun
        | .inl next => searchFrom_eq_turns body left (done + 1) next
        | .inr _ => rfl
    rw [follows, turns]
    rcases body done state with ⟨_ | _⟩ | _ <;> rfl

/-- **A search is its turns.** -/
theorem search_eq_turns (count : Nat) (body : Nat → σ → Process I (σ ⊕ ρ)) (start : σ) :
    search count body start = turns body count 0 start :=
  searchFrom_eq_turns body count 0 start

/-- **The rounds of a loop are its turns**, with the items in an array. -/
theorem rounds_eq_loopTurns (count : Nat) (body : Nat → σ → Process I (σ × ι)) (start : σ) :
    (fun result => (result.1, Array.ofFn result.2)) <$>
        rounds count (ι := fun _ => ι) (fun round state => body round.val state) start =
      loopTurns count body start := by
  have all := (collectFrom_eq_searchFrom body count (Array.mkEmpty count) (Nat.le_refl _) (by simp)
    (fun index below => by simp at below) start).trans (searchFrom_eq_turns _ count _ _)
  simp only [Nat.sub_self, Array.mkEmpty_eq, Array.map_empty] at all
  rw [loopTurns, rounds, Functor.map_map, ← all, Functor.map_map]
  rfl

end

end Demonstrandum
