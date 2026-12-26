module

public import Demonstrandum.Semantics.Binders.Adequate
public import Demonstrandum.Semantics.Value
public import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Format
public import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Types.Size

/-!
# Rules of the run of code with binders

A law of a unit whose code is written with binders is proved on the run of the code at values
written from typed values, one construct after another. Each rule here reads one construct or
one kind of value and is proved once:

* the run of a construct is its equation (`Code.run_ret`, `Code.run_compute`, `Code.run_op`,
  `Code.run_call`, `Code.run_exit`, `Code.run_branch`, `Code.run_natural`), and a round at its
  items is its code (`Round.run_item`, `Round.run_code`);
* a call of a slot that holds a meaning, at static sizes that have values, is the meaning at
  the sizes and the arguments (`callAt_known`), and a body under a package that is installed
  is the body run under the package's handler from the state, as the last state and the
  body's value (`Code.run_under`, `underAt_known`);
* the arm at a chosen natural of arms generated from a list and a last arm is the arm of the
  item at the natural, or the last (`Code.runArm_generated`);
* code that binds a variable for each item of a list is the steps of the items in order and
  then what follows at their values (`Code.run_each`);
* a typed value is read through named readers (`natOf`, `itemsOf`, `firstOf`, `restOf`,
  `itemAt`), so that a law is typed without unfolding the type of typed values;
* the core's read of a typed sequence of one type of item at a static position is its item
  (`apply_sequenceGet`), and so is its read at a position below the length that is a value of
  the run (`apply_sequenceItem_typed`);
* a branch on a variant at its first or its second case is that arm at the payload
  (`Code.run_cases_first`, `Code.run_cases_second`);
* an operation whose node is read off the values is that node, performed
  (`performAt_known`), and the operation that hears a value of a type is the hearing at the
  ground type: the node performed where it is admitted there, and a fault where it is not
  (`receiveAt`, `heardOf`, `hearAt`, `performAt_receive`); as many hearings at one ground
  type as a list has items are the hearing of that many values, written in order
  (`hearVector`, `mapM_hearAt`);
* steps that each give a value give the values in order (`mapM_pure_of_mem`);
* **a loop whose every round is a typed step at the round's item of a list is the rounds of
  the step over the list** (`Code.run_loop`, `roundsOver`), over any sequences whose items at
  a round are known; over one typed sequence the list is its items (`Code.run_loop_over`). A
  law of a loop is then an induction over a list, and reads neither the interpreter's rounds
  nor a position. Rounds that keep a state of one value and only act are the acts over the
  list in order (`roundsOver_forM`).

A proof rewrites by the rules of the constructs and of the values that its code uses, with
`simp only`, and by the lemmas that its unit adds.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-! ## Steps of `Except` -/

theorem except_bind_ok {ε α β : Type} (value : α) (next : α → Except ε β) :
    (Except.ok value >>= next) = next value := rfl

/-- The same at the function that the monad's bind is. -/
theorem exceptBind_ok {ε α β : Type} (value : α) (next : α → Except ε β) :
    (Except.ok value).bind next = next value := rfl

theorem except_pure_ok {ε α : Type} (value : α) : (pure value : Except ε α) = .ok value := rfl

theorem except_map_ok {ε α β : Type} (value : α) (change : α → β) :
    (change <$> (Except.ok value : Except ε α)) = .ok (change value) := rfl

/-- Steps over a list that each give a value give the values in order. -/
theorem mapM_pure_of_mem {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (step : α → m β) (value : α → β) :
    ∀ list : List α, (∀ item ∈ list, step item = pure (value item)) →
      list.mapM step = pure (list.map value)
  | [], _ => by simp
  | first :: rest, known => by
    simp only [List.mapM_cons, known first List.mem_cons_self, pure_bind,
      mapM_pure_of_mem step value rest fun item inside =>
        known item (List.mem_cons_of_mem _ inside),
      List.map_cons]

/-! ## Values written from typed values

Typed values are read through these, so that what a unit says is typed without unfolding
`El`. -/

section Written

variable {c : Carriers}

/-- The natural of a typed natural. -/
@[expose] def natOf (value : El c .nat) : Nat := value

/-- The items of a typed tuple. -/
@[expose] def itemsOf {types : List GroundTy} (value : El c (.tuple types)) : ElAll c types :=
  value

/-- The first of typed items. -/
@[expose] def firstOf {type : GroundTy} {rest : List GroundTy}
    (value : ElAll c (type :: rest)) : El c type := value.1

/-- The typed items after the first. -/
@[expose] def restOf {type : GroundTy} {rest : List GroundTy}
    (value : ElAll c (type :: rest)) : ElAll c rest := value.2

/-- The item of a typed sequence at a position. -/
@[expose] def itemAt {length : Nat} {item : Fin length → GroundTy}
    (value : El c (.sequence length item)) (position : Fin length) : El c (item position) :=
  value position

theorem encode_nat (value : El c .nat) : encode c .nat value = .nat (natOf value) := rfl

theorem encode_tuple (types : List GroundTy) (value : El c (.tuple types)) :
    encode c (.tuple types) value = .tuple (encodeAll c types (itemsOf value)) := rfl

theorem encodeAll_cons (type : GroundTy) (rest : List GroundTy)
    (value : ElAll c (type :: rest)) :
    encodeAll c (type :: rest) value =
      encode c type (firstOf value) :: encodeAll c rest (restOf value) :=
  rfl

theorem encodeAll_nil (value : ElAll c []) : encodeAll c [] value = [] := rfl

/-- The items at a round of sequences, the first written from a typed sequence. -/
theorem itemsAt_written (length : Nat) (item : Fin length → GroundTy)
    (value : El c (.sequence length item)) (others : List (Val c)) (round : Fin length) :
    itemsAt (encode c (.sequence length item) value :: others) round.val =
      (itemsAt others round.val).map (encode c (item round) (itemAt value round) :: ·) := by
  have here : (Array.ofFn fun position => encode c (item position) (value position))[round.val]? =
      some (encode c (item round) (value round)) := by
    simp [round.isLt]
  unfold itemsAt
  rw [List.mapM_cons]
  show (((Array.ofFn fun position => encode c (item position) (value position))[round.val]? :
    Option _) >>= fun first => _) = _
  rw [here]
  generalize (List.mapM _ others : Option (List (Val c))) = found
  cases found <;> rfl

/-- The items at a round of one typed sequence. -/
theorem itemsAt_one (length : Nat) (item : Fin length → GroundTy)
    (value : El c (.sequence length item)) (round : Fin length) :
    itemsAt [encode c (.sequence length item) value] round.val =
      some [encode c (item round) (itemAt value round)] := by
  rw [itemsAt_written]
  rfl

/-- The items at a round of two typed sequences. -/
theorem itemsAt_two (length : Nat) (item other : Fin length → GroundTy)
    (value : El c (.sequence length item)) (second : El c (.sequence length other))
    (round : Fin length) :
    itemsAt [encode c (.sequence length item) value, encode c (.sequence length other) second]
        round.val =
      some [encode c (item round) (itemAt value round),
        encode c (other round) (itemAt second round)] := by
  rw [itemsAt_written, itemsAt_written]
  rfl

end Written

/-! ## Naturals -/

theorem strict_literal (naturals indices : List Nat) (value : Nat) :
    strict naturals indices (.literal value) = .ok value := by
  simp [strict, NatExpr.eval?]

/-! ## The format of a value at a family that is a parameter -/

/-- The write of a format at a family that is the parameter at a position, where the
environment's family there is a ground type at no argument. -/
theorem apply_formatWrite_parameter {v : Vocabulary} (I : Interpretation v) (profile : Nat)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat)
    (position : Nat) (type : GroundTy)
    (family : families.getD position (fun _ => .tuple []) [] = type) (value : El I.carrier type) :
    I.apply Core.formatWrite.key
        ⟨[profile], [Ty.family naturals families indices (.parameter position [])]⟩
        [encode I.carrier type value] =
      .ok (.bytes ⟨(writeValue I.formats profile type value).toArray⟩) := by
  subst family
  exact I.apply_formatWrite profile _ value

/-! ## The read of a sequence at a static position -/

section Get

variable {v : Vocabulary} (I : Interpretation v)

/-- The length that the declaration of the read gives a sequence with a position and the items
after it. -/
private def splitLength (position after : Nat) : Nat :=
  (((Size.parameter 0).add (.parameter 1)).add (.literal 1)).eval [position, after] []

private theorem splitLength_eq (position after : Nat) :
    splitLength position after = position + after + 1 := by
  change Size.eval [position, after] [] (.mk [.mk 1 [] (.mk []), .mk 1 [.parameter 0] (.mk []),
    .mk 1 [.parameter 1] (.mk [])]) = _
  simp only [Size.eval, Term.evalAll, Term.eval, Atom.evalAll, Atom.eval, List.getD_cons_zero,
    List.getD_cons_succ, Nat.mul_one, Nat.one_mul, Nat.add_zero]
  omega

private theorem apply_sequenceGet_split (type : GroundTy) (position after : Nat)
    (value : El I.carrier (.sequence (splitLength position after) fun _ => type)) :
    I.apply Core.sequenceGet.key ⟨[position, after], [fun _ => type]⟩
        [encode I.carrier (.sequence (splitLength position after) fun _ => type) value] =
      .ok (encode I.carrier type (value ⟨position, by rw [splitLength_eq]; omega⟩)) := by
  let ground := GroundTy.sequence (splitLength position after) (fun _ => type)
  let statics : Statics := ⟨[position, after], [fun _ => type]⟩
  let declared := statics.declared Core.sequenceGet.statics rfl
  let arguments : ElAll I.carrier [ground] := (value, ())
  change (inScope (decodeAll I.carrier [ground] (encodeAll I.carrier [ground] arguments))).bind
    ((sequenceGet I.carrier).finish declared) = _
  rw [decodeAll_encodeAll]
  rfl

/-- **The read of a typed sequence of one type of item at a static position is its item.** The
cast of the function's meaning is paid here, once. -/
theorem apply_sequenceGet (type : GroundTy) {length : Nat} (position : Fin length)
    (value : El I.carrier (.sequence length fun _ => type)) :
    I.apply Core.sequenceGet.key ⟨[position.val, length - 1 - position.val], [fun _ => type]⟩
        [encode I.carrier (.sequence length fun _ => type) value] =
      .ok (encode I.carrier type (itemAt value position)) := by
  rcases position with ⟨position, below⟩
  generalize after : length - 1 - position = rest
  have split : length = splitLength position rest := by rw [splitLength_eq]; omega
  subst split
  exact apply_sequenceGet_split I type position rest value

/-- **The core's item of a typed sequence of one type at a position below its length**, the
position written as a natural. The type of the item is a static argument, a family of arity zero:
the read is at any family, and the item has the type that the family gives at no argument. -/
theorem apply_sequenceItem_family (family : List Nat → GroundTy)
    (count : Nat) (value : El I.carrier (.sequence count fun _ => family []))
    (position : Fin count) :
    I.apply Core.sequenceItem.key ⟨[count], [family]⟩
        [encode I.carrier (.sequence count fun _ => family []) value, .nat position.val] =
      .ok (encode I.carrier (family []) (itemAt value position)) := by
  have length : (Size.parameter 0).eval [count] [] = count := by
    rw [Size.eval_parameter]; rfl
  have typed : I.typed? Core.sequenceItem.key =
      some ⟨Core.sequenceItem, sequenceItem I.carrier⟩ := rfl
  have below : position.val < (Size.parameter 0).eval [count] [] := by
    rw [length]; exact position.isLt
  let recast : El I.carrier
      (.sequence ((Size.parameter 0).eval [count] []) fun _ => family []) :=
    fun place => value (Fin.cast length place)
  have written : encode I.carrier (.sequence count fun _ => family []) value =
      encode I.carrier (.sequence ((Size.parameter 0).eval [count] []) fun _ => family [])
        recast := by
    show Val.sequence _ = Val.sequence _
    congr 1
    apply Array.ext
    · simp [length]
    · intro place _ _
      simp [recast]
  rw [written]
  unfold Interpretation.apply
  rw [typed]
  dsimp only
  unfold FunctionMeaning.call
  split
  · have decoded : decodeAll I.carrier
        (Ty.evalAll [count] [family] [] Core.sequenceItem.parameters)
        [encode I.carrier (.sequence ((Size.parameter 0).eval [count] []) fun _ => family [])
          recast, .nat position.val] = some (recast, ⟨position.val, below⟩, ()) :=
      decodeAll_encodeAll I.carrier
        [.sequence ((Size.parameter 0).eval [count] []) fun _ => family [],
          .bounded ((Size.parameter 0).eval [count] [])] (recast, ⟨position.val, below⟩, ())
    dsimp only
    erw [decoded]
    rfl
  · rename_i apart
    exact absurd rfl apart

/-- The core's item of a typed sequence, at the family that gives one ground type. -/
theorem apply_sequenceItem_typed (type : GroundTy)
    (count : Nat) (value : El I.carrier (.sequence count fun _ => type)) (position : Fin count) :
    I.apply Core.sequenceItem.key ⟨[count], [fun _ => type]⟩
        [encode I.carrier (.sequence count fun _ => type) value, .nat position.val] =
      .ok (encode I.carrier type (itemAt value position)) :=
  apply_sequenceItem_family I (fun _ => type) count value position

end Get

/-! ## The rounds of a step over the items of a list -/

/-- The rounds of a step over the items of a list, each at its position counted from a first
one: the last state and the values of the rounds, in order. -/
@[expose] def roundsOver {m : Type → Type} [Monad m] {σ α β : Type}
    (step : Nat → α → σ → m (σ × β)) : Nat → List α → σ → m (σ × List β)
  | _, [], state => pure (state, [])
  | round, item :: rest, state =>
    step round item state >>= fun out =>
      (fun after => (after.1, out.2 :: after.2)) <$> roundsOver step (round + 1) rest out.1

/-- A body at each round of a range, the state passed on, where the body at a written state is
a step at the round's item of a list, written: the rounds of the step over the items from the
round, written. -/
theorem mapM_range'_roundsOver {m : Type → Type} [Monad m] [LawfulMonad m] {σ τ α β γ : Type}
    (write : σ → τ) (emit : β → γ) (items : List α) (step : Nat → α → σ → m (σ × β))
    (body : Nat → τ → m (τ × γ))
    (each : ∀ round (below : round < items.length) state,
      body round (write state) = Prod.map write emit <$> step round items[round] state) :
    ∀ (count start : Nat) (state : σ), start + count = items.length →
      Prod.swap <$> ((List.range' start count).mapM fun round =>
          (StateT.mk fun carried => Prod.swap <$> body round carried : StateT τ m γ)).run
          (write state) =
        Prod.map write (List.map emit) <$> roundsOver step start (items.drop start) state := by
  intro count
  induction count with
  | zero =>
    intro start state ended
    rw [show items.drop start = [] from List.drop_eq_nil_of_le (by omega)]
    simp [roundsOver]
  | succ count ih =>
    intro start state ended
    have below : start < items.length := by omega
    rw [List.drop_eq_getElem_cons below, List.range'_succ, List.mapM_cons]
    simp only [StateT.run_bind, StateT.run_mk, map_bind, each start below state, roundsOver,
      bind_map_left, Prod.swap_prod_mk, StateT.run_map, Functor.map_map, bind_pure_comp]
    refine bind_congr fun out => ?_
    have next := ih (start + 1) out.1 (by omega)
    refine Eq.trans ?_ ((congrArg
      (Functor.map fun after : τ × List γ => (after.1, emit out.2 :: after.2)) next).trans ?_)
    · rw [Functor.map_map]
      rfl
    · rw [Functor.map_map]
      rfl

/-- **What follows the interpreter's loop and reads the values of its rounds as a list**, where
the body at a written state is a step at the round's item of a list, written, follows the
rounds of the step over the items. -/
theorem rounds_over {m : Type → Type} [Monad m] [LawfulMonad m] {σ τ α β γ δ : Type}
    (write : σ → τ) (emit : β → γ) (items : List α) (step : Nat → α → σ → m (σ × β))
    (body : Nat → τ → m (τ × γ))
    (each : ∀ round (below : round < items.length) state,
      body round (write state) = Prod.map write emit <$> step round items[round] state)
    (count : Nat) (sized : items.length = count) (initial : σ) (next : τ × List γ → m δ) :
    (rounds count (ι := fun _ => γ) (fun round carried => body round.val carried)
        (write initial) >>= fun result => next (result.1, List.ofFn result.2)) =
      roundsOver step 0 items initial >>= fun result =>
        next (write result.1, result.2.map emit) := by
  subst sized
  have listed := mapM_range'_roundsOver write emit items step body each items.length 0 initial
    (by omega)
  rw [List.drop_zero] at listed
  rw [← bind_map_left (fun result : τ × ((_ : Fin items.length) → γ) =>
      (result.1, List.ofFn result.2)), rounds_eq_mapM, listed, bind_map_left]
  rfl

/-- **Rounds that keep their state and only act are the acts over the items in order**, before
what follows and reads neither the state nor the values of the rounds. -/
theorem roundsOver_forM {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    (act : α → m PUnit) (out : β) (next : m γ) :
    ∀ (items : List α) (start : Nat),
      (roundsOver (fun _ item (state : PUnit) => (fun _ => (state, out)) <$> act item)
          start items ⟨⟩ >>= fun _ => next) =
        (items.forM act >>= fun _ => next)
  | [], _ => by simp [roundsOver]
  | item :: rest, start => by
    have later := roundsOver_forM act out next rest (start + 1)
    simp only [roundsOver, List.forM_eq_forM, List.forM_cons, bind_assoc,
      map_eq_bind_pure_comp, Function.comp, pure_bind] at later ⊢
    exact bind_congr fun _ => later

end

end Demonstrandum

namespace Quod.Datum.Binders

open Demonstrandum OracleSpec OracleComp

public section

/-! ## The run of a construct

A loop is read by its rule below, never by its meaning. -/

section Constructs

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)
  (naturals : List Nat)

theorem Code.run_ret (value : Val I.carrier) (indices : List Nat) :
    (Code.ret value).run I environment naturals indices = pure value := rfl

theorem Code.run_compute (type : Ty) (value : Expression (Val I.carrier))
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) :
    (Code.compute type value rest).run I environment naturals indices =
      orEnd (value.value I environment naturals indices) >>= fun bound =>
        (rest bound).run I environment naturals indices := rfl

theorem Code.run_op (type : Ty) (key : OperationKey) (statics : StaticArgs)
    (arguments : List (Val I.carrier)) (rest : Val I.carrier → Code (Val I.carrier))
    (indices : List Nat) :
    (Code.op type key statics arguments rest).run I environment naturals indices =
      performAt I environment naturals indices key statics arguments >>= fun bound =>
        (rest bound).run I environment naturals indices := rfl

theorem Code.run_call (type : Ty) (slot : Nat) (static : List Size)
    (arguments : List (Val I.carrier)) (rest : Val I.carrier → Code (Val I.carrier))
    (indices : List Nat) :
    (Code.call type slot static arguments rest).run I environment naturals indices =
      callAt I environment naturals indices slot static arguments >>= fun bound =>
        (rest bound).run I environment naturals indices := by
  rw [Code.run]

/-- **A call of a slot that holds a meaning, at static sizes that have values, is the meaning
at the sizes and the arguments.** -/
theorem callAt_known (indices : List Nat) (slot : Nat) (static : List Size)
    (arguments : List (Val I.carrier)) (callee : Meaning I) (sizes : List Nat)
    (found : environment.slots[slot]? = some callee)
    (counted : static.mapM (sized naturals indices) = .ok sizes) :
    callAt I environment naturals indices slot static arguments = callee sizes arguments := by
  unfold callAt
  simp only [found, counted, inScope, except_bind_ok, except_pure_ok]

theorem Code.run_under (type : Ty) (body : Code (Val I.carrier)) (package : Nat)
    (static : List Size) (arguments : List (Val I.carrier)) (state : Val I.carrier)
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) :
    (Code.under type body package static arguments state rest).run I environment naturals
        indices =
      underAt I environment naturals indices package static arguments state
          (body.run I environment naturals indices) >>= fun bound =>
        (rest bound).run I environment naturals indices := by
  rw [Code.run]

/-- **A body under a package that is installed, at static sizes that have values, is the body
run under the package's handler from the state and an empty table**: its value and the last
state. -/
theorem underAt_known (indices : List Nat) (package : Nat) (static : List Size)
    (arguments : List (Val I.carrier)) (state : Val I.carrier)
    (body : Process I (Val I.carrier)) (install : PackageMeaning I) (sizes : List Nat)
    (handler : QueryImpl.Stateful (signature I) (Demonstrandum.operations I) (PackageState I))
    (found : environment.packages[package]? = some install)
    (counted : static.mapM (sized naturals indices) = .ok sizes)
    (installed : install sizes arguments = .ok handler) :
    underAt I environment naturals indices package static arguments state body =
      (fun result => Val.tuple [result.1, result.2.1]) <$>
        (simulateQ (underPackage I handler) body).run (state, []) := by
  unfold underAt
  simp only [found, counted, installed, inScope, except_bind_ok, except_pure_ok]

theorem Code.run_branch (type : Ty) (subject : Bool) (no yes : Code (Val I.carrier))
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) :
    (Code.branch type (.bool subject) no yes rest).run I environment naturals indices =
      (if subject then yes.run I environment naturals indices
        else no.run I environment naturals indices) >>= fun bound =>
        (rest bound).run I environment naturals indices := by
  cases subject <;> rfl

/-- The run of a branch on a variant at its first case is the first arm at the payload. -/
theorem Code.run_cases_first (type : Ty) (payload : Val I.carrier)
    (first : Val I.carrier → Code (Val I.carrier))
    (others : List (Val I.carrier → Code (Val I.carrier)))
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) :
    (Code.cases type (.inject 0 payload) (first :: others) rest).run I environment naturals
        indices =
      (first payload).run I environment naturals indices >>= fun bound =>
        (rest bound).run I environment naturals indices := rfl

/-- The run of a branch on a variant at its second case is the second arm at the payload. -/
theorem Code.run_cases_second (type : Ty) (payload : Val I.carrier)
    (first second : Val I.carrier → Code (Val I.carrier))
    (others : List (Val I.carrier → Code (Val I.carrier)))
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) :
    (Code.cases type (.inject 1 payload) (first :: second :: others) rest).run I environment
        naturals indices =
      (second payload).run I environment naturals indices >>= fun bound =>
        (rest bound).run I environment naturals indices := rfl

theorem Round.run_item (next : Val I.carrier → Round (Val I.carrier)) (first : Val I.carrier)
    (others : List (Val I.carrier)) (indices : List Nat) :
    (Round.item next).run I environment naturals (first :: others) indices =
      (next first).run I environment naturals others indices := rfl

theorem Round.run_code (round : Code (Val I.carrier)) (indices : List Nat) :
    (Round.code round).run I environment naturals [] indices =
      round.run I environment naturals indices := rfl

/-- **The run of code that binds a variable for each item of a list**, where the run of the
statement of an item is a step and then what follows at the step's value: the steps of the
items in order, and then what follows all of them at the values. -/
theorem Code.run_each {ι : Type}
    (statement : ι → (Val I.carrier → Code (Val I.carrier)) → Code (Val I.carrier))
    (step : ι → Process I (Val I.carrier)) (indices : List Nat)
    (formed : ∀ item rest, (statement item rest).run I environment naturals indices =
      step item >>= fun bound => (rest bound).run I environment naturals indices) :
    ∀ (items : List ι) (rest : List (Val I.carrier) → Code (Val I.carrier)),
      (Code.each statement items rest).run I environment naturals indices =
        items.mapM step >>= fun bounds => (rest bounds).run I environment naturals indices
  | [], rest => by simp [Code.each]
  | first :: others, rest => by
    simp only [Code.each, formed, List.mapM_cons, bind_assoc, pure_bind]
    refine bind_congr fun bound => ?_
    exact Code.run_each statement step indices formed others _

/-- The run of an exit is the exit: what follows it is not run. -/
theorem Code.run_exit (which : Exit) (rest : Val I.carrier → Code (Val I.carrier))
    (indices : List Nat) :
    (Code.exit which rest).run I environment naturals indices =
      Demonstrandum.exit (Ending.ofExit which) := by
  simp only [Code.run, exit_bind]

theorem Code.run_natural (type : Ty) (chosen : Nat) (arms : List (Code (Val I.carrier)))
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) :
    (Code.natural type (.nat chosen) arms rest).run I environment naturals indices =
      Code.runArm I environment naturals arms (min chosen (arms.length - 1)) indices >>=
        fun bound => (rest bound).run I environment naturals indices := rfl

/-- The arm at a chosen natural of arms generated from the items of a list, and a last arm:
the arm of the item at the natural, or the last arm past the list. -/
theorem Code.runArm_generated {β : Type} (arm : β → Code (Val I.carrier)) (list : List β)
    (last : Code (Val I.carrier)) (indices : List Nat) (chosen : Nat) :
    Code.runArm I environment naturals (list.map arm ++ [last])
        (min chosen ((list.map arm ++ [last]).length - 1)) indices =
      match list[chosen]? with
      | some index => (arm index).run I environment naturals indices
      | none => last.run I environment naturals indices := by
  induction list generalizing chosen with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.length_singleton, Nat.sub_self, Nat.min_zero,
      List.getElem?_nil]
    rfl
  | cons head tail ih =>
    cases chosen with
    | zero => rfl
    | succ chosen =>
      have step := ih chosen
      simp only [List.map_cons, List.cons_append, List.length_cons, List.length_append,
        List.length_map, List.length_nil, Nat.zero_add, Nat.add_sub_cancel,
        List.getElem?_cons_succ] at step ⊢
      rw [show min (chosen + 1) (tail.length + 1) = min chosen tail.length + 1 by omega]
      exact step

end Constructs

/-! ## The code that rejects -/

section Rejected

variable {v : Vocabulary} (I : Interpretation v) (environment : Environment I)
  (naturals indices : List Nat)

/-- The code that rejects is related to itself at any values. -/
theorem rejected_related {α : Type} (type : Ty) (values : List α) :
    Code.Related values (rejected type) (rejected type) :=
  .exit fun _ => .cases (Names.latest _ _) .nil fun _ => .ret (Names.latest _ _)

/-- The run of the code that rejects is the rejection. -/
theorem rejected_run (type : Ty) :
    (rejected type (V := Val I.carrier)).run I environment naturals indices =
      Demonstrandum.exit .reject := by
  simp only [rejected, Code.run_exit, Ending.ofExit]

end Rejected

/-! ## An operation whose node is read off the values -/

section Operation

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)
  (naturals : List Nat)

/-- **An operation at values whose node is known is that node, performed.** -/
theorem performAt_known (indices : List Nat) (key : OperationKey) (statics : StaticArgs)
    (arguments : List (Val I.carrier)) (sizes : List Nat) (operation : Operation I)
    (counted : statics.naturals.mapM (sized naturals indices) = .ok sizes)
    (read : Operation.ofValues I key sizes
      (statics.families.map (·.eval naturals environment.families indices)) arguments =
        .ok operation) :
    performAt I environment naturals indices key statics arguments =
      encode I.carrier _ <$> perform operation := by
  unfold performAt
  rw [counted, exceptBind_ok, read]

/-- The same at no static argument. -/
theorem performAt_noStatics (indices : List Nat) (key : OperationKey)
    (arguments : List (Val I.carrier)) (operation : Operation I)
    (read : Operation.ofValues I key [] [] arguments = .ok operation) :
    performAt I environment naturals indices key ⟨[], []⟩ arguments =
      encode I.carrier _ <$> perform operation :=
  performAt_known environment naturals indices key ⟨[], []⟩ arguments [] operation rfl read

variable (I) in
/-- The operation that hears a value of a ground type. -/
@[expose] def receiveAt (ground : GroundTy)
    (admitted : admits v Core.receive [] [ground] = true) : Operation I :=
  ⟨Core.receive, [], [ground], admitted, ()⟩

variable (I) in
/-- What that operation hears, at the ground type: its reply's type is the ground type. -/
@[expose] def heardOf {ground : GroundTy} (admitted : admits v Core.receive [] [ground] = true)
    (heard : El I.carrier (receiveAt I ground admitted).reply) : El I.carrier ground := heard

variable (I) in
/-- **To hear a value of a ground type**: the node that hears it, performed, and what follows
at what it hears; a fault where the node is not admitted at the type, as the interpreter has
it. -/
@[expose] def hearAt {α : Type} (ground : GroundTy)
    (next : El I.carrier ground → Process I α) : Process I α :=
  if admitted : admits v Core.receive [] [ground] = true then
    perform (receiveAt I ground admitted) >>= fun heard => next (heardOf I admitted heard)
  else exit .fault

/-- Where the node is admitted, to hear a value is the node performed. -/
theorem hearAt_admitted {α : Type} {ground : GroundTy}
    (admitted : admits v Core.receive [] [ground] = true)
    (next : El I.carrier ground → Process I α) :
    hearAt I ground next =
      perform (receiveAt I ground admitted) >>= fun heard => next (heardOf I admitted heard) := by
  simp only [hearAt, admitted, ↓reduceDIte]

/-- Where the node is not admitted, to hear a value is a fault. -/
theorem hearAt_refused {α : Type} {ground : GroundTy}
    (refused : ¬ admits v Core.receive [] [ground] = true)
    (next : El I.carrier ground → Process I α) : hearAt I ground next = exit .fault := by
  simp only [hearAt, refused, Bool.false_eq_true, ↓reduceDIte]

/-- What follows a hearing follows what the hearing gives. -/
theorem hearAt_bind {α β : Type} (ground : GroundTy)
    (next : El I.carrier ground → Process I α) (rest : α → Process I β) :
    hearAt I ground next >>= rest = hearAt I ground fun heard => next heard >>= rest := by
  by_cases admitted : admits v Core.receive [] [ground] = true
  · rw [hearAt_admitted admitted, hearAt_admitted admitted, bind_assoc]
  · rw [hearAt_refused admitted, hearAt_refused admitted, exit_bind]

/-- A function over a hearing is over what the hearing gives. -/
theorem map_hearAt {α β : Type} (ground : GroundTy)
    (next : El I.carrier ground → Process I α) (f : α → β) :
    f <$> hearAt I ground next = hearAt I ground fun heard => f <$> next heard := by
  by_cases admitted : admits v Core.receive [] [ground] = true
  · rw [hearAt_admitted admitted, hearAt_admitted admitted, map_bind]
  · rw [hearAt_refused admitted, hearAt_refused admitted, map_eq_bind_pure_comp, exit_bind]

/-- **The operation that hears a value of a type is the hearing at the type's ground type**,
and its value is what is heard, written at the ground type. -/
theorem performAt_receive (indices : List Nat) (type : Ty) (ground : GroundTy)
    (evaluated : type.eval naturals environment.families indices = ground) :
    performAt I environment naturals indices Core.receive.key ⟨[], [type]⟩ [] =
      hearAt I ground fun heard => pure (encode I.carrier ground heard) := by
  have found : v.operationInScope? Core.receive.key = some Core.receive := rfl
  by_cases admitted : admits v Core.receive [] [ground] = true
  · rw [hearAt_admitted admitted]
    refine (performAt_known environment naturals indices _ _ _ [] (receiveAt I ground admitted)
      rfl ?_).trans (map_eq_bind_pure_comp _ _ _)
    simp only [List.map_cons, List.map_nil, evaluated]
    unfold Operation.ofValues
    simp only [found, admitted, ↓reduceDIte]
    rfl
  · rw [hearAt_refused admitted]
    unfold performAt
    simp only [List.mapM_nil, List.map_cons, List.map_nil, evaluated]
    unfold Operation.ofValues
    simp only [found, pure, Except.pure, Except.bind, admitted, Bool.false_eq_true, ↓reduceDIte]

variable (I) in
/-- **To hear as many values of a ground type as a count**, in order: the values by their
place. -/
@[expose] def hearVector (ground : GroundTy) :
    (count : Nat) → Process I (Fin count → El I.carrier ground)
  | 0 => pure fun place => place.elim0
  | count + 1 => hearAt I ground fun first =>
      (fun rest => (Fin.cases first rest : Fin (count + 1) → El I.carrier ground)) <$>
        hearVector ground count

omit environment naturals in
/-- As many hearings at a ground type as a list has items, each giving what it hears written,
are the hearing of that many values, written in order. -/
theorem mapM_hearAt_length {ι : Type} (ground : GroundTy) : ∀ items : List ι,
    items.mapM (fun _ => hearAt I ground fun heard => pure (encode I.carrier ground heard)) =
      (fun vector : Fin items.length → El I.carrier ground =>
        List.ofFn fun place => encode I.carrier ground (vector place)) <$>
        hearVector I ground items.length
  | [] => by
    simp only [List.mapM_nil, List.length_nil, hearVector, map_pure, List.ofFn_zero]
  | first :: rest => by
    rw [List.mapM_cons, List.length_cons, hearVector, hearAt_bind, map_hearAt]
    refine congrArg (hearAt I ground) (funext fun heard => ?_)
    rw [pure_bind, mapM_hearAt_length ground rest]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
    refine bind_congr fun vector => ?_
    simp only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ]

omit environment naturals in
/-- **As many hearings at a ground type as a count**, over a list of that length, each giving
what it hears written, are the hearing of that many values, written in order. -/
theorem mapM_hearAt {ι : Type} (ground : GroundTy) (count : Nat) (items : List ι)
    (long : items.length = count) :
    items.mapM (fun _ => hearAt I ground fun heard => pure (encode I.carrier ground heard)) =
      (fun vector : Fin count → El I.carrier ground =>
        List.ofFn fun place => encode I.carrier ground (vector place)) <$>
        hearVector I ground count := by
  subst long
  exact mapM_hearAt_length ground items

end Operation

/-! ## A loop over typed sequences -/

section Loop

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)
  (naturals : List Nat)

/-- **The run of a loop whose every round is a typed step at the round and its item of a list
is the rounds of the step over the list**, from round zero, over sequences whose items at each
round are known: the last state and the values of the rounds, written, go to what follows the
loop. -/
theorem Code.run_loop {σ α β : Type} (write : σ → Val I.carrier) (emit : β → Val I.carrier)
    (type : Ty) (bound : Size) (state : Ty) (over : List (Val I.carrier)) (item : Ty)
    (round : Val I.carrier → Round (Val I.carrier))
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) (count : Nat)
    (counted : sized naturals indices bound = .ok count)
    (list : List α) (long : list.length = count)
    (items : Nat → List (Val I.carrier))
    (aligned : ∀ index, index < count → itemsAt over index = some (items index))
    (step : Nat → α → σ → Process I (σ × β))
    (each : ∀ (index : Nat) (below : index < list.length) carried,
      (round (write carried)).run I environment naturals (items index)
          (index :: (count - index - 1) :: indices) =
        step index list[index] carried >>= fun result =>
          pure (.tuple [write result.1, emit result.2]))
    (initial : σ) :
    (Code.loop type bound state (write initial) over item round rest).run I environment
        naturals indices =
      roundsOver step 0 list initial >>= fun result =>
        (rest (.tuple [write result.1, .sequence (result.2.map emit).toArray])).run I
          environment naturals indices := by
  simp only [Code.run, loopMeaning, List.getElem?_cons_zero, inScope, counted, valuesAt_tail,
    except_bind_ok, except_pure_ok]
  rw [bind_map_left]
  simp only [← List.toArray_ofFn]
  refine (rounds_over write emit list step
    (fun index carried =>
      match itemsAt over index with
      | some found =>
        (round carried).run I environment naturals found
            (index :: (count - index - 1) :: indices) >>= fun
          | .tuple [next, item] => pure (next, item)
          | _ => Demonstrandum.exit .fault
      | none => Demonstrandum.exit .fault) ?_ count long initial
    (fun out => (rest (.tuple [out.1, .sequence out.2.toArray])).run I environment naturals
      indices)).trans ?_
  · intro index below carried
    have stepped := each index below carried
    simp only [aligned index (long ▸ below), stepped, bind_assoc, pure_bind]
    rw [map_eq_bind_pure_comp]
    rfl
  · rfl

/-- The same over one typed sequence: the list is the list of its items. -/
theorem Code.run_loop_over {σ β : Type} {itemType : GroundTy} (write : σ → Val I.carrier)
    (emit : β → Val I.carrier) (type : Ty) (bound : Size) (state : Ty) (item : Ty)
    (round : Val I.carrier → Round (Val I.carrier))
    (rest : Val I.carrier → Code (Val I.carrier)) (indices : List Nat) (count : Nat)
    (counted : sized naturals indices bound = .ok count)
    (sequence : El I.carrier (.sequence count fun _ => itemType))
    (step : Nat → El I.carrier itemType → σ → Process I (σ × β))
    (each : ∀ (index : Fin count) carried,
      (round (write carried)).run I environment naturals
          [encode I.carrier itemType (itemAt sequence index)]
          (index.val :: (count - index.val - 1) :: indices) =
        step index.val (itemAt sequence index) carried >>= fun result =>
          pure (.tuple [write result.1, emit result.2]))
    (initial : σ) :
    (Code.loop type bound state (write initial)
        [encode I.carrier (.sequence count fun _ => itemType) sequence] item round rest).run I
        environment naturals indices =
      roundsOver step 0 (List.ofFn (itemAt sequence)) initial >>= fun result =>
        (rest (.tuple [write result.1, .sequence (result.2.map emit).toArray])).run I
          environment naturals indices :=
  Code.run_loop environment naturals write emit type bound state _ item round rest indices count
    counted (List.ofFn (itemAt sequence)) List.length_ofFn
    (fun index => if below : index < count
      then [encode I.carrier itemType (itemAt sequence ⟨index, below⟩)] else [])
    (fun index below => by
      simp only [below, ↓reduceDIte]
      exact itemsAt_one count (fun _ => itemType) sequence ⟨index, below⟩)
    step
    (fun index below carried => by
      rw [List.length_ofFn] at below
      simp only [below, ↓reduceDIte, List.getElem_ofFn]
      exact each ⟨index, below⟩ carried)
    initial

end Loop

end

end Quod.Datum.Binders
