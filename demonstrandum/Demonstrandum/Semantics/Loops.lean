module

public import Demonstrandum.Semantics.Spec.Eval

/-!
# Loops of any number of rounds

The interpreter's loop (`rounds`) passes a state through its rounds and gives an item of each. Here
is what holds of it, and of the sequences that it reads and gives, whatever their number is.

Two loops with states and items of other types do the same where a round of each does
(`rounds_alike`). `loops_alike` says it as two computations meet it: each loop stands in what goes
on with its result, and the states of the two are two forms of the same values, as are the items. So
a round is compared at values that are in both, of the types that they have before that round.

`rounds_values` says what a loop gives of which each round only gives a value, and `rounds_states`
what one gives of which each round goes from one of given states to the next. `loopMeaning_states`
is the second for a loop of code. A sequence that is given by its items is read as a value of its
type by `decode_ofFn`, `ofFn_eq_encode` says that it is such a value written, and `itemsAt_ofFn`
says what a loop reads of it at a round.
-/

namespace Demonstrandum

public section

/-- The second part of a pair is read at the first, also where the first is said in another way. -/
theorem second_constant {length : Nat} {B : Type} (pair : (_ : Fin length) × B)
    (position : Fin length) (first : pair.1 = position) :
    Eq.rec (motive := fun _ _ => B) pair.2 first = pair.2 := by
  subst first; rfl

/-- Two computations at every position, each in order and with a state, from what is collected of
the first positions: they do the same where they do at each position. `states` says which states
belong together after so many positions. -/
theorem collectFrom_alike {m : Type → Type} [Monad m] [LawfulMonad m] {σ τ B C α : Type}
    {length : Nat} (states : (done : Nat) → σ → τ → Prop) (items : Fin length → B → C → Prop)
    (one : Fin length → StateT σ m B) (other : Fin length → StateT τ m C)
    (step : ∀ round state state', states round.val state state' →
      ∀ {β : Type} (next : B × σ → m β) (next' : C × τ → m β),
        (∀ item item' after after', items round item item' →
          states (round.val + 1) after after' → next (item, after) = next' (item', after')) →
        (one round).run state >>= next = (other round).run state' >>= next')
    (next : (Fin length → B) × σ → m α) (next' : (Fin length → C) × τ → m α)
    (agree : ∀ all all' after after', (∀ round, items round (all round) (all' round)) →
      states length after after' → next (all, after) = next' (all', after')) :
    (remaining : Nat) →
    (collected : Array ((_ : Fin length) × B)) → (collected' : Array ((_ : Fin length) × C)) →
    (within : remaining ≤ length) →
    (size : collected.size = length - remaining) → (size' : collected'.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (inOrder' : ∀ (index : Nat) (below : index < collected'.size),
      (collected'[index]'below).1.val = index) →
    (∀ (index : Nat) (below : index < collected.size) (below' : index < collected'.size),
      items (collected[index]'below).1 (collected[index]'below).2 (collected'[index]'below').2) →
    (state : σ) → (state' : τ) → states (length - remaining) state state' →
    (collectFrom (β := fun _ => B) one collected remaining within size inOrder).run state >>= next =
      (collectFrom (β := fun _ => C) other collected' remaining within size' inOrder').run state'
        >>= next'
  | 0, collected, collected', within, size, size', inOrder, inOrder', held, state, state',
      start => by
    simp only [collectFrom, StateT.run_pure, pure_bind]
    refine agree _ _ _ _ (fun round => ?_) start
    have below : round.val < collected.size := by omega
    have below' : round.val < collected'.size := by omega
    have here := held round.val below below'
    rw [show (collected[round.val]'below).1 = round from Fin.ext (inOrder round.val below)] at here
    exact (second_constant _ round _).symm ▸ (second_constant _ round _).symm ▸ here
  | remaining + 1, collected, collected', within, size, size', inOrder, inOrder', held, state,
      state', start => by
    simp only [collectFrom, StateT.run_bind, bind_assoc]
    refine step _ state state' start _ _ fun item item' after after' same kept => ?_
    have kept : states (length - remaining) after after' := by
      rwa [show length - remaining = length - (remaining + 1) + 1 by omega]
    refine collectFrom_alike states items one other step next next' agree remaining _ _ _ _ _ _ _
      (fun index below below' => ?_) after after' kept
    rw [Array.getElem_push, Array.getElem_push]
    by_cases before : index < collected.size
    · rw [dite_eq_left before, dite_eq_left (by omega)]
      exact held index before (by omega)
    · rw [dite_eq_right before, dite_eq_right (by omega)]
      exact same

/-- **Two loops of which each round does the same do the same.** From states that belong together a
round of each is one whatever follows, where what follows agrees at states and items that belong
together. Then so are the loops. Which states belong together can be another thing after each round
(`states`), as where a sequence in them has another length. -/
theorem rounds_alike {m : Type → Type} [Monad m] [LawfulMonad m] {σ τ B C α : Type} {count : Nat}
    (states : (done : Nat) → σ → τ → Prop) (items : Fin count → B → C → Prop)
    (one : Fin count → σ → m (σ × B)) (other : Fin count → τ → m (τ × C))
    (step : ∀ round state state', states round.val state state' →
      ∀ {β : Type} (next : σ × B → m β) (next' : τ × C → m β),
        (∀ after after' item item', states (round.val + 1) after after' →
          items round item item' → next (after, item) = next' (after', item')) →
        one round state >>= next = other round state' >>= next')
    (state : σ) (state' : τ) (start : states 0 state state')
    (next : σ × (Fin count → B) → m α) (next' : τ × (Fin count → C) → m α)
    (agree : ∀ after after' all all', states count after after' →
      (∀ round, items round (all round) (all' round)) → next (after, all) = next' (after', all')) :
    rounds count (ι := fun _ => B) one state >>= next =
      rounds count (ι := fun _ => C) other state' >>= next' := by
  unfold rounds collect
  rw [bind_map_left, bind_map_left]
  refine collectFrom_alike states items _ _ (fun round state state' start β next next' agree => ?_)
    (fun out => next out.swap) (fun out => next' out.swap)
    (fun all all' after after' same kept => agree after after' all all' kept same)
    count _ _ _ _ _ _ _ (fun index below => by simp at below) state state'
    (by rwa [Nat.sub_self])
  simp only [StateT.run_mk, bind_map_left]
  exact step round state state' start _ _ fun after after' item item' kept same =>
    agree item item' after after' same kept

/-- What stands around a process and leaves each of its nodes in front goes on after it: it is what
follows the process. -/
theorem around_process {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (around : OracleComp spec α → OracleComp spec β)
    (leaves : ∀ (node : ι) (next : spec.Range node → OracleComp spec α),
      around (PFunctor.FreeM.liftBind node next) =
        PFunctor.FreeM.liftBind node fun reply => around (next reply))
    (process : OracleComp spec α) :
    around process = process >>= fun value => around (pure value) := by
  induction process using PFunctor.FreeM.rec with
  | pure value => rfl
  | liftBind node next held =>
    exact (leaves node next).trans (congrArg (PFunctor.FreeM.liftBind node) (funext held))

/-- **Two loops over the same values do the same.** Their states are two forms `code` and `text` of
the same values, and their items at each round two forms `item` and `item'`. The type of the values
can be another one after each round. Each loop stands in what goes on with its result (`around`,
`around'`), which leaves every node of the loop in front. In a round `next` and `next'` are what
follows. They agree at two forms of the same values, and there what follows the two loops agrees
too. -/
theorem loops_alike {vocabulary : Quod.Datum.Vocabulary} {I : Interpretation vocabulary}
    {σ σ' B C α : Type} {τ : Nat → Type} {count count' : Nat} {W : Fin count → Type}
    (same : count = count') (code : (done : Nat) → τ done → σ) (text : (done : Nat) → τ done → σ')
    (item : (round : Fin count) → W round → B) (item' : (round : Fin count) → W round → C)
    (one : Fin count → σ → Process I (σ × B)) (other : Fin count' → σ' → Process I (σ' × C))
    (around : Process I (σ × (Fin count → B)) → Process I α)
    (around' : Process I (σ' × (Fin count' → C)) → Process I α)
    (leaves : ∀ (node : _) (next : (signature I).Range node → Process I _),
      around (PFunctor.FreeM.liftBind node next) =
        PFunctor.FreeM.liftBind node fun reply => around (next reply))
    (leaves' : ∀ (node : _) (next : (signature I).Range node → Process I _),
      around' (PFunctor.FreeM.liftBind node next) =
        PFunctor.FreeM.liftBind node fun reply => around' (next reply))
    (step : ∀ (round : Fin count) (before : τ round.val) {β : Type} (next : σ × B → Process I β)
      (next' : σ' × C → Process I β),
      (∀ (after : τ (round.val + 1)) (given : W round), next (code _ after, item round given) =
        next' (text _ after, item' round given)) →
        one round (code _ before) >>= next = other (round.cast same) (text _ before) >>= next')
    {state : σ} {state' : σ'} (start : τ 0) (first : state = code 0 start)
    (first' : state' = text 0 start)
    (agree : ∀ (after : τ count) (all : (round : Fin count) → W round),
      around (pure (code count after, fun round => item round (all round))) =
        around' (pure (text count after, fun round =>
          item' (round.cast same.symm) (all (round.cast same.symm))))) :
    around (rounds count (ι := fun _ => B) one state) =
      around' (rounds count' (ι := fun _ => C) other state') := by
  subst same first first'
  rw [around_process around leaves, around_process around' leaves']
  refine rounds_alike
    (fun done state state' => ∃ value : τ done, state = code done value ∧ state' = text done value)
    (fun round one other => ∃ value, one = item round value ∧ other = item' round value) one other
    (fun round state state' same β next next' held => ?_) _ _ ⟨start, rfl, rfl⟩ _ _
    fun state state' all all' same given => ?_
  · obtain ⟨before, rfl, rfl⟩ := same
    exact step round before next next' fun after given =>
      held _ _ _ _ ⟨after, rfl, rfl⟩ ⟨given, rfl, rfl⟩
  · obtain ⟨after, rfl, rfl⟩ := same
    choose value is is' using given
    obtain rfl : all = fun round => item round (value round) := funext is
    obtain rfl : all' = fun round => item' round (value round) := funext is'
    exact agree after value

/-! ## What goes on after a process -/

section

variable {P : PFunctor.{0, 0}} {α β : Type} {process : P.FreeM α}

/-- After a process that gives a value, what follows goes on at the value. -/
theorem bind_of_value {value : α} (is : process = .pure value) (next : α → P.FreeM β) :
    process.bind next = next value := by subst is; rfl

/-- After a process that asks, what follows goes on after what it does at each answer. -/
theorem bind_of_question {question : P.A} {rest : P.B question → P.FreeM α}
    (is : process = .liftBind question rest) (next : α → P.FreeM β) :
    process.bind next = .liftBind question fun answer => (rest answer).bind next := by
  subst is; rfl

/-- A function of what a process gives, where it gives a value. -/
theorem map_of_value {value : α} (is : process = .pure value) (made : α → β) :
    PFunctor.FreeM.map made process = .pure (made value) := by subst is; rfl

/-- A function of what a process gives, where it asks. -/
theorem map_of_question {question : P.A} {rest : P.B question → P.FreeM α}
    (is : process = .liftBind question rest) (made : α → β) :
    PFunctor.FreeM.map made process =
      .liftBind question fun answer => PFunctor.FreeM.map made (rest answer) := by
  subst is; rfl

end

/-! ## Rounds and items that give a value -/

/-- The second part of a pair is read at the first, where it is the value there. -/
theorem second_there {length : Nat} {β : Fin length → Type} (value : (round : Fin length) → β round)
    (pair : (round : Fin length) × β round) (is : pair.2 = value pair.1) (round : Fin length)
    (first : pair.1 = round) : first ▸ pair.2 = value round := by
  subst first; exact is

/-- What is collected where each position gives its value: the values, whatever it is to give one.
What returns a value gives it, and so does what goes on from a value that is given. -/
theorem collectFrom_gives {m : Type → Type} [Monad m] (gives : {α : Type} → m α → α → Prop)
    (returned : ∀ {α : Type} (value : α), gives (pure value) value)
    (goesOn : ∀ {α β : Type} {first : m α} {next : α → m β} {value : α} {after : β},
      gives first value → gives (next value) after → gives (first >>= next) after)
    {length : Nat} {β : Fin length → Type} (each : (position : Fin length) → m (β position))
    (value : (position : Fin length) → β position)
    (given : ∀ position, gives (each position) (value position)) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).2 = value (collected[index]'below).1) →
    gives (collectFrom each collected remaining within size inOrder) value
  | 0, collected, within, size, inOrder, held => by
    simp only [collectFrom]
    convert returned value using 1
    congr 1
    funext position
    exact second_there value _ (held position.val (by omega)) position _
  | remaining + 1, collected, within, size, inOrder, held => by
    simp only [collectFrom]
    refine goesOn (given _) (collectFrom_gives gives returned goesOn each value given remaining
      _ _ _ _ fun index below => ?_)
    rw [Array.getElem_push]
    by_cases before : index < collected.size
    · rw [dite_eq_left before]; exact held index before
    · rw [dite_eq_right before]

/-- **A loop of which each round gives a value** and leaves the state in which the loop starts gives
the values. -/
theorem rounds_values {vocabulary : Quod.Datum.Vocabulary} {I : Interpretation vocabulary}
    {σ : Type} {count : Nat} {ι : Fin count → Type}
    (one : (round : Fin count) → σ → Process I (σ × ι round)) (start : σ)
    (value : (round : Fin count) → ι round)
    (only : ∀ round, one round start = pure (start, value round)) :
    rounds count one start = pure (start, value) := by
  have all := collectFrom_gives (m := StateT σ (Process I))
    (fun first value => first.run start = pure (value, start)) (fun _ => rfl)
    (fun one next => by rw [StateT.run_bind, one, pure_bind]; exact next)
    (fun round => StateT.mk fun state => Prod.swap <$> one round state) value
    (fun round => by simp [only]) count (Array.mkEmpty count) (Nat.le_refl _) (by simp)
    (fun index below => by simp at below) (fun index below => by simp at below)
  unfold rounds collect
  rw [all]
  simp

/-- **A loop of which each round goes from one of given states to the next** and gives an item: it
gives the state after the last round, and the items. A round is asked at the state before it
alone. -/
theorem rounds_states {vocabulary : Quod.Datum.Vocabulary} {I : Interpretation vocabulary}
    {σ ι : Type} {count : Nat} (one : Fin count → σ → Process I (σ × ι)) (state : Nat → σ)
    (item : Fin count → ι)
    (each : ∀ round : Fin count,
      one round (state round.val) = pure (state (round.val + 1), item round)) :
    rounds count (ι := fun _ => ι) one (state 0) = pure (state count, item) := by
  have all := rounds_alike (C := Unit) (fun done held (_ : Unit) => held = state done)
    (fun round given _ => given = item round) one (fun _ _ => pure ((), ()))
    (fun round held _ is _ _ _ agree => by
      rw [is, each, pure_bind, pure_bind]
      exact agree _ _ _ _ rfl rfl)
    (state 0) () rfl pure (fun _ => pure (state count, item)) fun after _ given _ is items => by
      rw [is, funext items]
  rw [bind_pure] at all
  rw [all, rounds_values _ () (fun _ => ()) fun _ => rfl, pure_bind]

/-- **A loop of code of which each round goes from one of given states to the next**: the value that
it carries after the last round, and the items of the rounds as a sequence. A round is given the
rounds before it, the rounds after it, the state before it and what is read of the sequences that
the loop goes over (`given`). -/
theorem loopMeaning_states {vocabulary : Quod.Datum.Vocabulary} {I : Interpretation vocabulary}
    {naturals indices : List Nat} {values read : List (Val I.carrier)} {bound : Quod.Datum.Size}
    {initial : Nat} {over : List Nat}
    {round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)}
    {count : Nat} (state : Nat → Val I.carrier) (given : Fin count → List (Val I.carrier))
    (item : Fin count → Val I.carrier) (start : values[initial]? = some (state 0))
    (counted : sized naturals indices bound = .ok count)
    (reads : valuesAt values over = some read)
    (here : ∀ index : Fin count, itemsAt read index.val = some (given index))
    (each : ∀ index : Fin count,
      round index.val (count - index.val - 1) (state index.val) (given index) =
        pure (.tuple [state (index.val + 1), item index])) :
    loopMeaning naturals indices values bound initial over round =
      pure (.tuple [state count, .sequence (Array.ofFn item)]) := by
  dsimp only [loopMeaning, loopRounds]
  rw [start, counted, reads]
  refine (congrArg (Functor.map _) (rounds_states _ state item fun index => ?_)).trans rfl
  rw [here]
  exact (congrArg (· >>= _) (each index)).trans rfl

/-- **A sequence that is given by its items is read** as a sequence of a type where each item is
read as one, whatever its length is. -/
theorem decode_ofFn {carrier : Carriers} {count length : Nat} (same : length = count)
    (type : Fin length → Quod.Datum.GroundTy) (item : Fin count → Val carrier)
    (value : (position : Fin length) → El carrier (type position))
    (each : ∀ position, decode carrier (type position) (item (position.cast same)) =
      some (value position)) :
    decode carrier (.sequence length type) (.sequence (Array.ofFn item)) = some value := by
  subst same
  change (if size : (Array.ofFn item).size = length then collect length fun position =>
      decode carrier (type position)
        ((Array.ofFn item)[position.val]'(Nat.lt_of_lt_of_eq position.isLt size.symm))
    else none) = some value
  rw [dite_eq_left Array.size_ofFn]
  exact collectFrom_gives (fun first value => first = some value) (fun _ => rfl)
    (fun one next => by rw [one]; exact next) _ value
    (fun position => by rw [Array.getElem_ofFn]; exact each position) _ _ _ _ _
    fun index below => by simp at below

/-- **A sequence whose items are written at their types** is one that is written at its type,
whatever its length is. -/
theorem ofFn_eq_encode {carrier : Carriers} {count length : Nat} (same : length = count)
    (type : Fin length → Quod.Datum.GroundTy) (item : Fin count → Val carrier)
    (value : (position : Fin length) → El carrier (type position))
    (each : ∀ position, item (position.cast same) =
      encode carrier (type position) (value position)) :
    .sequence (Array.ofFn item) = encode carrier (.sequence length type) value := by
  subst same
  exact congrArg (fun item => Val.sequence (Array.ofFn item)) (funext each)

/-- Values are read one after the other. -/
theorem decodeAll_cons {carrier : Carriers} {type : Quod.Datum.GroundTy}
    {types : List Quod.Datum.GroundTy} {value : Val carrier} {values : List (Val carrier)}
    {first : El carrier type} {others : ElAll carrier types}
    (one : decode carrier type value = some first)
    (rest : decodeAll carrier types values = some others) :
    decodeAll carrier (type :: types) (value :: values) = some (first, others) := by
  change (match decode carrier type value, decodeAll carrier types values with
    | some first, some others => some (first, others)
    | _, _ => none) = _
  rw [one, rest]

/-- Values are written one after the other. -/
theorem cons_eq_encodeAll {carrier : Carriers} {type : Quod.Datum.GroundTy}
    {types : List Quod.Datum.GroundTy} {value : Val carrier} {values : List (Val carrier)}
    {first : El carrier type} {others : ElAll carrier types}
    (one : value = encode carrier type first) (rest : values = encodeAll carrier types others) :
    value :: values = encodeAll carrier (type :: types) (first, others) := by
  rw [one, rest]; rfl

/-- **What a loop reads at a round** of sequences of which the first is given by its items. The
position can be written in another way. -/
theorem itemsAt_ofFn {carrier : Carriers} {count : Nat} (item : Fin count → Val carrier)
    (others : List (Val carrier)) {position place : Nat} (same : position = place)
    (below : place < count) :
    itemsAt (.sequence (Array.ofFn item) :: others) position =
      (itemsAt others position).map (item ⟨place, below⟩ :: ·) := by
  subst same
  simp only [itemsAt, List.mapM_cons, Array.getElem?_ofFn, below, dite_true]
  generalize List.mapM (m := Option) _ others = rest
  cases rest <;> rfl

end

end Demonstrandum
