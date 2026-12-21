module

public import QuodLibrary.Provider.Answers

/-!
# The law of the provider's receipt

The receipt of a provider hears a commitment and replies the handle that the count of the state
names, with the commitment stored at the count and the next count; at a count past the bound it
hears the commitment and rejects. This module says that of the code, at every commitment and at
every count of handles and of openings.

**The typed step** (`stateReceived`) is the state after a receipt as a function of a typed state
and the commitment heard: the next count, the commitments with the one heard at the count
(`storedAt`), and the openings as they were. The state of no handle (`stateStart`) is written as
the value that the hearing starts the receipt from (`encode_stateStart`).

**The law** (`receiveCode_run`, `receiveBody_receives`): the interpreter at the receipt's body, at
a typed state, is the hearing of a value of the commitment's ground type (`hearAt`: the node
that hears it, and a fault where that node is not admitted at the type), and then what a receipt
gives of what it heard (`received`): the state after the receipt, written, with the handle that
the count names, or a rejection at a count past the bound. It takes no premise. It is proved of
the run of the code by the rules of the constructs and the law of the store's put
(`putCode_run`), whose sequence is the commitments with the one heard at the count. So the state
that follows a typed state is a typed state.

**The count** (`Counted`): a state counts its handles where its count is at most the bound and
it holds a commitment exactly at the positions below the count. The state of no handle does
(`counted_start`), and the state after a receipt at a count below the bound does where the state
before did (`Counted.received`); the handle that such a receipt names then holds the commitment
heard (`storedAt_at`).

SKELETON: real. That the node of the receipt is admitted at the commitment's type is not
shown; the law says the fault where it is not. What a state that counts its handles and holds
their openings reads as in the theory is in `QuodLibrary.Provider.StateAsTheory`.
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp

public section

/-! ## The typed step -/

section Typed

variable {c : Carriers} {comG itemG : GroundTy} {more : List GroundTy} {handles openings : Nat}

/-- The state of no handle: the count zero, no commitment and no openings. -/
@[expose] def stateStart : El c (stateG comG itemG more handles openings) :=
  ((0 : Nat), fun _ => writeOption none, fun _ => writeOption none, ())

/-- The commitments with one heard stored at a count. -/
@[expose] def storedAt (commitments : El c (commitmentsG comG handles)) (count : Nat)
    (heard : El c comG) : El c (commitmentsG comG handles) :=
  fun position =>
    if position.val = count then writeOption (some heard) else itemAt commitments position

/-- **The state after a receipt**: the next count, the commitment heard stored at the count, and
the openings as they were. -/
@[expose] def stateReceived (state : El c (stateG comG itemG more handles openings))
    (heard : El c comG) : El c (stateG comG itemG more handles openings) :=
  ((natOf (firstOf (itemsOf state)) + 1 : Nat),
    storedAt (firstOf (restOf (itemsOf state))) (natOf (firstOf (itemsOf state))) heard,
    firstOf (restOf (restOf (itemsOf state))), ())

/-- The commitments with one stored at a count hold it at the count. -/
theorem storedAt_at (commitments : El c (commitmentsG comG handles)) (count : Fin handles)
    (heard : El c comG) :
    readOption (itemAt (storedAt commitments count.val heard) count) = some heard := by
  simp only [itemAt, storedAt, ↓reduceIte, readOption_writeOption]

/-- The commitments with one stored at a count hold what they held at every other position. -/
theorem storedAt_other (commitments : El c (commitmentsG comG handles)) (count : Nat)
    (heard : El c comG) (position : Fin handles) (other : position.val ≠ count) :
    itemAt (storedAt commitments count heard) position = itemAt commitments position := by
  simp only [itemAt, storedAt, other, ↓reduceIte]

/-- **A state counts its handles**: its count is at most the bound, and it holds a commitment
exactly at the positions below the count. -/
@[expose] def Counted (state : El c (stateG comG itemG more handles openings)) : Prop :=
  natOf (firstOf (itemsOf state)) ≤ handles ∧
    ∀ position : Fin handles,
      (readOption (itemAt (firstOf (restOf (itemsOf state))) position)).isSome = true ↔
        position.val < natOf (firstOf (itemsOf state))

/-- The state of no handle counts its handles. -/
theorem counted_start :
    Counted (stateStart : El c (stateG comG itemG more handles openings)) :=
  ⟨Nat.zero_le _, fun position => by
    simp only [stateStart, itemsOf, firstOf, restOf, natOf, itemAt, readOption_writeOption,
      Option.isSome_none, Bool.false_eq_true, Nat.not_lt_zero]⟩

/-- **The state after a receipt at a count below the bound counts its handles**, where the
state before did. -/
theorem Counted.received {state : El c (stateG comG itemG more handles openings)}
    (counted : Counted state) (below : natOf (firstOf (itemsOf state)) < handles)
    (heard : El c comG) : Counted (stateReceived state heard) := by
  refine ⟨below, fun position => ?_⟩
  have kept := counted.2 position
  by_cases here : position.val = natOf (firstOf (itemsOf state))
  · have held : readOption (itemAt (firstOf (restOf (itemsOf (stateReceived state heard))))
        position) = some heard := by
      show readOption (if position.val = natOf (firstOf (itemsOf state)) then _ else _) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true here), readOption_writeOption]
    rw [held]
    show (some heard).isSome = true ↔ position.val < natOf (firstOf (itemsOf state)) + 1
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · have same : itemAt (firstOf (restOf (itemsOf (stateReceived state heard)))) position =
        itemAt (firstOf (restOf (itemsOf state))) position :=
      storedAt_other _ _ heard position here
    rw [same, kept]
    show position.val < _ ↔ position.val < natOf (firstOf (itemsOf state)) + 1
    omega

end Typed

/-! ## The law of the code -/

section Law

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  {handles openings : Nat}

/-- **The state of no handle is written as the value that the hearing starts from**: the count
zero, and at every handle no commitment and no openings. -/
theorem encode_stateStart :
    encode I.carrier (stateG comG itemG more handles openings) stateStart =
      .tuple [.nat 0, .sequence (List.replicate handles (.inject 0 (.tuple []))).toArray,
        .sequence (List.replicate handles (.inject 0 (.tuple []))).toArray] := by
  have absent : ∀ type : GroundTy,
      (Array.ofFn fun _ : Fin handles =>
        encode I.carrier (optionOf type) (writeOption none)) =
        (List.replicate handles (Val.inject 0 (.tuple []))).toArray := fun type =>
    Array.ext (by simp) fun position _ _ => by
      simp only [Array.getElem_ofFn, List.getElem_toArray, List.getElem_replicate,
        encode_writeOption_none]
  show Val.tuple [.nat 0, .sequence (Array.ofFn fun _ : Fin handles =>
      encode I.carrier (optionOf comG) (writeOption none)),
    .sequence (Array.ofFn fun _ : Fin handles =>
      encode I.carrier (optionOf (.sequence openings fun _ => openedG itemG more))
        (writeOption none))] = _
  rw [absent, absent]

variable (environment : Environment I) (naturals indices : List Nat) (com : Ty)
  (evaluated : ∀ naturals families indices, com.eval naturals families indices = comG)

include evaluated

/-- The type of a commitment or none, at every static environment. -/
theorem commitmentSlot_eval (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) :
    (commitmentSlot com).eval naturals families indices = optionOf comG := by
  simp only [commitmentSlot, Ty.eval, Ty.evalAll, Core.unit, evaluated, optionOf]

omit evaluated in
/-- **What a receipt gives of the commitment heard**, at a typed state: the state after the
receipt and the handle that the count names, or a rejection at a count past the bound. -/
@[expose] def received (key : Key) (state : El I.carrier (stateG comG itemG more handles openings))
    (heard : El I.carrier comG) : Process I (Val I.carrier) :=
  if natOf (firstOf (itemsOf state)) < handles then
    pure (.tuple [encode I.carrier _ (stateReceived state heard),
      .handle key [] [] (natOf (firstOf (itemsOf state)))])
  else exit .reject

/-- **The run of the receipt's code at a typed state**: it hears a commitment, and then gives
the state after the receipt and the handle that the count names, or rejects at a count past the
bound. -/
theorem receiveCode_run (opening : Ty) (kind : KindDecl)
    (state : El I.carrier (stateG comG itemG more handles openings)) :
    (receiveCode com opening handles openings kind (encode I.carrier _ state)).run I environment
        naturals indices =
      hearAt I comG fun heard => received kind.key state heard := by
  unfold receiveCode received
  simp only [Code.run_compute, Expression.value, projectAt, inScope, orEnd, pure_bind,
    List.getElem?_cons_zero, List.getElem?_cons_succ, encode_tuple, encodeAll_cons, encode_nat]
  rw [Code.run_op, performAt_receive environment naturals indices com comG (evaluated _ _ _),
    hearAt_bind]
  refine congrArg (hearAt I comG) (funext fun heard => ?_)
  rw [pure_bind, Code.run_compute]
  simp only [Expression.value, orEnd, pure_bind, ← encode_writeOption_some]
  rw [putCode_run environment naturals (commitmentSlot com) (.literal handles) handles
    (commitmentSlot_eval com evaluated) (fun _ => sized_literal _ _ _) indices
    (firstOf (restOf (itemsOf state))) (natOf (firstOf (itemsOf state)))
    (writeOption (some heard))]
  by_cases below : natOf (firstOf (itemsOf state)) < handles
  · simp only [below, ↓reduceIte, Code.run_compute, Code.run_ret, Expression.value, projectAt,
      inScope, orEnd, pure_bind, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rfl
  · simp only [below, ↓reduceIte]

/-- **The interpreter at the receipt's body, at a typed state, hears a commitment and gives what
a receipt gives of it.** -/
theorem receiveBody_receives (opening : Ty) (kind : KindDecl)
    (state : El I.carrier (stateG comG itemG more handles openings)) :
    evalBody I environment naturals (receiveBody com opening handles openings kind) indices
        [encode I.carrier _ state] =
      hearAt I comG fun heard => received kind.key state heard :=
  (receiveBody_run I environment naturals indices com opening handles openings kind _).trans
    (receiveCode_run environment naturals indices com evaluated opening kind state)

end Law

end

end QuodLibrary.Provider
