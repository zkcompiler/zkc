module

public import Demonstrandum.Semantics.Binders.Rules

/-!
# Rules of a search and of a value that may be absent

A search in code with binders carries a state through at most a bound of rounds and ends at the
first round that gives a result. A value that may be absent is a variant of the unit and of the
value. The rules here read both in typed terms, each proved once:

* a value that may be absent is read as an option (`optionOf`, `readOption`, `writeOption`), and
  a branch on it runs the arm of its reading (`Code.run_optional`);
* **a search whose every round is a step on typed states is the typed search**
  (`Code.run_search`), and what follows it reads the last state or the result
  (`searchOutcome`);
* **a search with no state whose every round is a pick is the first pick**
  (`Code.run_find`, `firstFound`): a law of such a search then reads a function of the positions
  below the bound, and neither the interpreter's rounds nor a position of a scope.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-! ## A value that may be absent -/

section Absent

variable {c : Carriers}

/-- The type of a value that may be absent: the unit, or the value. -/
@[expose] def optionOf (type : GroundTy) : GroundTy := .variant [.tuple [], type]

/-- The typed reading of a value that may be absent. -/
@[expose] def readOption {type : GroundTy} : El c (optionOf type) → Option (El c type)
  | .inl _ => none
  | .inr (.inl value) => some value

/-- A value that may be absent, from its typed reading. -/
@[expose] def writeOption {type : GroundTy} : Option (El c type) → El c (optionOf type)
  | none => .inl ()
  | some value => .inr (.inl value)

/-- A value that is absent is written as the first case, of the empty tuple. -/
theorem encode_writeOption_none (type : GroundTy) :
    encode c (optionOf type) (writeOption none) = .inject 0 (.tuple []) := rfl

/-- A value that is present is written as the second case, of the value. -/
theorem encode_writeOption_some {type : GroundTy} (value : El c type) :
    encode c (optionOf type) (writeOption (some value)) = .inject 1 (encode c type value) := rfl

/-- A value written from a reading reads back as it. -/
theorem readOption_writeOption {type : GroundTy} (value : Option (El c type)) :
    readOption (writeOption value) = value := by
  cases value <;> rfl

end Absent

/-! ## The first that is found -/

section First

/-- The first of the rounds from `round` on, `remaining` of them, that gives a result. -/
@[expose] def firstFoundFrom {ρ : Type} (pick : Nat → Option ρ) :
    (remaining round : Nat) → Option ρ
  | 0, _ => none
  | remaining + 1, round =>
    match pick round with
    | some result => some result
    | none => firstFoundFrom pick remaining (round + 1)

/-- The first position below a bound that gives a result. -/
@[expose] def firstFound {ρ : Type} (bound : Nat) (pick : Fin bound → Option ρ) : Option ρ :=
  firstFoundFrom (fun round => if below : round < bound then pick ⟨round, below⟩ else none)
    bound 0

/-- A result, or the state where there is none: what a round of a search gives. -/
@[expose] def foundOr {σ ρ : Type} (state : σ) : Option ρ → σ ⊕ ρ
  | none => .inl state
  | some result => .inr result

theorem searchFrom_pure {m : Type → Type} [Monad m] [LawfulMonad m] {σ ρ : Type}
    (pick : Nat → Option ρ) (state : σ) :
    ∀ remaining round,
      searchFrom (m := m) (fun round held => pure (foundOr held (pick round))) remaining round
          state =
        pure (foundOr state (firstFoundFrom pick remaining round)) := by
  intro remaining
  induction remaining with
  | zero => intro round; rfl
  | succ remaining ih =>
    intro round
    rw [searchFrom, pure_bind, firstFoundFrom]
    cases pick round with
    | none => exact ih (round + 1)
    | some result => rfl

/-- A search whose every round is a pick, and carries the state on where there is none, gives
the first pick or the state. -/
theorem search_pure {m : Type → Type} [Monad m] [LawfulMonad m] {σ ρ : Type} (bound : Nat)
    (pick : Fin bound → Option ρ) (state : σ) :
    search (m := m) bound (fun round held =>
        pure (foundOr held (if below : round < bound then pick ⟨round, below⟩ else none)))
      state = pure (foundOr state (firstFound bound pick)) :=
  searchFrom_pure _ state bound 0

end First

end

end Demonstrandum

namespace Quod.Datum.Binders

open Demonstrandum OracleSpec OracleComp

public section

/-! ## The run of a search -/

section Search

variable {v : Vocabulary} {I : Interpretation v}

/-- What a search gives, as the value that the code reads: the last state in the first case, or
the result in the second. -/
@[expose] def searchOutcome {σ ρ : Type} (write : σ → Val I.carrier) (emit : ρ → Val I.carrier) :
    σ ⊕ ρ → Val I.carrier
  | .inl next => .inject 0 (write next)
  | .inr result => .inject 1 (emit result)

theorem searchFrom_written {σ ρ : Type} (write : σ → Val I.carrier) (emit : ρ → Val I.carrier)
    (code : Nat → Val I.carrier → Process I (Val I.carrier ⊕ Val I.carrier))
    (step : Nat → σ → Process I (σ ⊕ ρ)) (bound : Nat)
    (each : ∀ round, round < bound → ∀ state,
      code round (write state) = Sum.map write emit <$> step round state) :
    ∀ (remaining round : Nat) (state : σ), round + remaining ≤ bound →
      searchFrom code remaining round (write state) =
        Sum.map write emit <$> searchFrom step remaining round state := by
  intro remaining
  induction remaining with
  | zero =>
    intro round state _
    simp only [searchFrom, map_pure, Sum.map_inl]
  | succ remaining ih =>
    intro round state within
    rw [searchFrom, searchFrom, each round (by omega) state, map_bind, bind_map_left]
    refine bind_congr fun result => ?_
    cases result with
    | inl next => exact ih (round + 1) next (by omega)
    | inr result => simp only [Sum.map_inr, map_pure]

variable (environment : Environment I) (naturals : List Nat)

/-- **The run of a search whose every round is a step on typed states is the typed search**,
and then what follows at what it gives. The rounds read the items of the sequences searched at
their round. -/
theorem Code.run_search {σ ρ : Type} (write : σ → Val I.carrier) (emit : ρ → Val I.carrier)
    (type : Ty) (bound : Size) (state : Ty) (over : List (Val I.carrier)) (result : Ty)
    (body : Val I.carrier → Round (Val I.carrier))
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) (count : Nat)
    (counted : sized naturals indices bound = .ok count)
    (items : Nat → List (Val I.carrier))
    (aligned : ∀ round, round < count → itemsAt over round = some (items round))
    (step : Nat → σ → Process I (σ ⊕ ρ))
    (each : ∀ round, round < count → ∀ carried,
      (body (write carried)).run I environment naturals (items round)
          (round :: (count - round - 1) :: indices) =
        step round carried >>= fun given => pure (searchOutcome write emit given))
    (initial : σ) :
    (Code.search type bound state (write initial) over result body rest).run I environment
        naturals indices =
      Demonstrandum.search count step initial >>= fun given =>
        (rest (searchOutcome write emit given)).run I environment naturals indices := by
  simp only [Code.run, searchMeaning, List.getElem?_cons_zero, inScope, counted, valuesAt_tail,
    except_bind_ok, except_pure_ok]
  unfold Demonstrandum.search
  rw [searchFrom_written write emit _ step count ?_ count 0 initial (by omega)]
  · rw [Functor.map_map, bind_map_left]
    refine bind_congr fun given => ?_
    cases given <;> rfl
  · intro round below carried
    simp only [aligned round below, each round below carried, bind_assoc, pure_bind]
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun given => ?_
    cases given <;> rfl

/-- **The run of a search with no state whose every round is a pick is what follows at the
first pick.** -/
theorem Code.run_find {found : GroundTy} (type : Ty) (bound : Size) (state : Ty)
    (over : List (Val I.carrier)) (result : Ty) (body : Val I.carrier → Round (Val I.carrier))
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) (count : Nat)
    (counted : sized naturals indices bound = .ok count)
    (items : Fin count → List (Val I.carrier))
    (aligned : ∀ round : Fin count, itemsAt over round.val = some (items round))
    (pick : Fin count → Option (El I.carrier found))
    (each : ∀ round : Fin count,
      (body (.tuple [])).run I environment naturals (items round)
          (round.val :: (count - round.val - 1) :: indices) =
        pure (encode I.carrier (optionOf found) (writeOption (pick round)))) :
    (Code.search type bound state (.tuple []) over result body rest).run I environment naturals
        indices =
      (rest (encode I.carrier (optionOf found) (writeOption (firstFound count pick)))).run I
        environment naturals indices := by
  have ran := Code.run_search environment naturals (fun _ : Unit => Val.tuple [])
    (encode I.carrier found) type bound state over result body rest indices count counted
    (fun round => if below : round < count then items ⟨round, below⟩ else [])
    (fun round below => by rw [dite_eq_left below]; exact aligned ⟨round, below⟩)
    (fun round held =>
      pure (foundOr held (if below : round < count then pick ⟨round, below⟩ else none)))
    (fun round below carried => by
      rw [dite_eq_left below, dite_eq_left below, pure_bind]
      refine (each ⟨round, below⟩).trans ?_
      cases pick ⟨round, below⟩ <;> rfl)
    ()
  refine ran.trans ?_
  rw [search_pure, pure_bind]
  cases firstFound count pick <;> rfl

end Search

/-! ## A branch on a value that may be absent -/

section Branches

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)
  (naturals : List Nat)

/-- The run of a branch on a value that may be absent: the arm of its reading, and then what
follows. -/
theorem Code.run_optional (type : Ty) {held : GroundTy} (subject : El I.carrier (optionOf held))
    (absent present : Val I.carrier → Code (Val I.carrier))
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) :
    (Code.cases type (encode I.carrier (optionOf held) subject) [absent, present] rest).run I
        environment naturals indices =
      (match readOption subject with
        | none => (absent (.tuple [])).run I environment naturals indices
        | some value =>
          (present (encode I.carrier held value)).run I environment naturals indices) >>=
        fun bound => (rest bound).run I environment naturals indices := by
  match subject with
  | .inl () => rfl
  | .inr (.inl value) => rfl

end Branches

end

end Quod.Datum.Binders
