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
a typed state, is the node that hears a value of the commitment's ground type (`receiveAt`), and
then what a receipt gives of what it heard (`received`): the state after the receipt, written,
with the handle that the count names, or a rejection at a count past the bound. It is proved of
the run of the code by the rules of the constructs; the commitments are rebuilt from the slots
other than the count (`otherPositions_rank`, `stored_written`). So the state that follows a
typed state is a typed state.

**The count** (`Counted`): a state counts its handles where its count is at most the bound and
it holds a commitment exactly at the positions below the count. The state of no handle does
(`counted_start`), and the state after a receipt at a count below the bound does where the state
before did (`Counted.received`); the handle that such a receipt names then holds the commitment
heard (`storedAt_at`).

At a share of a commitment (`CommitmentShare.receiveBody_receives`) the ground type is the
share's.

SKELETON: real. Owed and not stated here: that the node of the receipt is admitted at the
commitment's type, which the law takes as a premise; and what a state that counts its handles
reads as in the theory. Both are parts of the law of a provider's code
(`QuodLibrary.Provider.providerCodeLaw`).
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp

public section

/-! ## The positions other than the count -/

/-- The positions other than a count below the bound: those before it and those after it. -/
theorem otherPositions_eq {handles count : Nat} (below : count < handles) :
    otherPositions handles count =
      List.range' 0 count ++ List.range' (count + 1) (handles - count - 1) := by
  have split : List.range handles =
      List.range' 0 count ++ (count :: List.range' (count + 1) (handles - count - 1)) := by
    have joined := List.range'_append (s := 0) (m := count) (n := handles - count) (step := 1)
    simp only [Nat.zero_add, Nat.one_mul] at joined
    rw [List.range_eq_range', ← List.range'_succ,
      show handles - count - 1 + 1 = handles - count by omega, joined]
    congr 1
    omega
  unfold otherPositions
  rw [split, List.filter_append, List.filter_cons]
  have before : (List.range' 0 count).filter (· != count) = List.range' 0 count :=
    List.filter_eq_self.mpr fun position inside => by
      have := (List.mem_range'_1.mp inside).2
      simp only [bne_iff_ne, ne_eq]
      omega
  have after : (List.range' (count + 1) (handles - count - 1)).filter (· != count) =
      List.range' (count + 1) (handles - count - 1) :=
    List.filter_eq_self.mpr fun position inside => by
      have := (List.mem_range'_1.mp inside).1
      simp only [bne_iff_ne, ne_eq]
      omega
  simp [before, after]

/-- **A position other than the count is found at its rank among the others.** -/
theorem otherPositions_rank {handles count position : Nat} (below : count < handles)
    (inside : position < handles) (other : position ≠ count) :
    (otherPositions handles count)[otherRank count position]? = some position := by
  rw [otherPositions_eq below]
  unfold otherRank
  by_cases before : position < count
  · simp only [before, ↓reduceIte]
    rw [List.getElem?_append_left (by simpa using before)]
    simp [before]
  · simp only [before, ↓reduceIte]
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_range']
    rw [List.getElem?_range' (by omega)]
    congr 1
    omega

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

/-- The value of a slot of the commitments at a position, and the empty tuple past them. -/
@[expose] def slotValue (commitments : El I.carrier (commitmentsG comG handles))
    (position : Nat) : Val I.carrier :=
  if below : position < handles then
    encode I.carrier (optionOf comG) (itemAt commitments ⟨position, below⟩)
  else .tuple []

/-- **The commitments written with one heard at a count** are the commitments with it stored
there: at the count the one heard, and at every other position the slot kept, found at its rank
among the others. -/
theorem stored_written (commitments : El I.carrier (commitmentsG comG handles))
    (count : Fin handles) (heard : El I.carrier comG) :
    Val.sequence ((List.range handles).map fun position =>
        if position = count.val then Val.inject 1 (encode I.carrier comG heard)
        else (((otherPositions handles count.val).map (slotValue commitments)).getD
          (otherRank count.val position) (.inject 1 (encode I.carrier comG heard)))).toArray =
      encode I.carrier (commitmentsG comG handles) (storedAt commitments count.val heard) := by
  show _ = Val.sequence (Array.ofFn fun position =>
    encode I.carrier (optionOf comG) (storedAt commitments count.val heard position))
  congr 1
  apply Array.ext
  · simp
  · intro position inList inArray
    have inside : position < handles := by simpa using inList
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Array.getElem_ofFn,
      storedAt]
    by_cases here : position = count.val
    · simp only [here, ↓reduceIte, encode_writeOption_some]
    · have ranked := otherPositions_rank count.isLt inside here
      simp only [here, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, ranked,
        Option.map_some, Option.getD_some, slotValue, inside, ↓reduceDIte]

variable (environment : Environment I) (naturals indices : List Nat) (com : Ty)
  (evaluated : ∀ naturals families indices, com.eval naturals families indices = comG)
  (admitted : admits v Core.receive [] [comG] = true)

include evaluated

/-- The read of a slot of the commitments at a position below the bound is the slot. -/
theorem slot_read (commitments : El I.carrier (commitmentsG comG handles)) (position : Nat)
    (below : position < handles) :
    orEnd ((Expression.function Core.sequenceGet.key
        ⟨[.literal position, .literal (handles - 1 - position)], [commitmentSlot com]⟩
        [encode I.carrier _ commitments]).value I environment naturals indices) =
      (pure (slotValue commitments position) : Process I (Val I.carrier)) := by
  simp only [Expression.value, List.mapM_cons, List.mapM_nil, List.map_nil, List.map_cons,
    sized_literal, except_bind_ok, exceptBind_ok, except_pure_ok,
    commitmentSlot_family naturals indices com evaluated,
    apply_sequenceGet I _ ⟨position, below⟩ commitments, slotValue, below, ↓reduceDIte, orEnd]

/-- **The arm of the receipt at a count below the bound** hears a commitment and gives the
count after it, the commitments with the one heard stored at the count and the openings, and
the handle that the count names. -/
theorem receiveArm_run (count : Fin handles) (kind : KindDecl) (written : Ty)
    (commitments : El I.carrier (commitmentsG comG handles)) (table : Val I.carrier) :
    (receiveArm com handles count.val kind written table (encode I.carrier _ commitments)
        (.nat count.val)).run I environment naturals indices =
      perform (receiveAt I comG admitted) >>= fun heard =>
        pure (.tuple [.tuple [.nat (count.val + 1),
          encode I.carrier _ (storedAt commitments count.val (heardOf I admitted heard)), table],
          .handle kind.key [] [] count.val]) := by
  unfold receiveArm
  rw [Code.run_op, performAt_receive environment naturals indices com comG (evaluated _ _ _)
    admitted]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun heard => ?_
  rw [Code.run_compute]
  simp only [Expression.value, orEnd, pure_bind]
  rw [Code.run_each environment naturals _
    (fun position => orEnd ((Expression.function Core.sequenceGet.key
      ⟨[.literal position, .literal (handles - 1 - position)], [commitmentSlot com]⟩
      [encode I.carrier _ commitments]).value I environment naturals indices))
    indices (fun _ _ => rfl),
    mapM_pure_of_mem _ (slotValue commitments) _ fun position inside =>
      slot_read environment naturals indices com evaluated commitments position
        (by
          have := (List.mem_filter.mp inside).1
          simpa using this)]
  simp only [pure_bind, Code.run_compute, Code.run_ret, Expression.value, orEnd, List.mapM_nil,
    stored_written commitments count (heardOf I admitted heard), strict_literal]
  rfl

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
      perform (receiveAt I comG admitted) >>= fun heard =>
        received kind.key state (heardOf I admitted heard) := by
  unfold receiveCode received
  simp only [Code.run_ret, Code.run_compute, Code.run_natural, Expression.value, projectAt,
    inScope, orEnd, pure_bind, bind_pure, List.getElem?_cons_zero, List.getElem?_cons_succ,
    encode_tuple, encodeAll_cons, encode_nat, Code.runArm_generated]
  by_cases below : natOf (firstOf (itemsOf state)) < handles
  · simp only [List.getElem?_range below, below, ↓reduceIte]
    exact receiveArm_run environment naturals indices com evaluated admitted
      ⟨natOf (firstOf (itemsOf state)), below⟩ kind _ _ _
  · have outside : (List.range handles)[natOf (firstOf (itemsOf state))]? = none :=
      List.getElem?_eq_none (by simpa using below)
    simp only [outside, below, ↓reduceIte, receivePast, Code.run_op,
      performAt_receive environment naturals indices com comG (evaluated _ _ _) admitted,
      bind_assoc, pure_bind, rejected_run]

/-- **The interpreter at the receipt's body, at a typed state, hears a commitment and gives what
a receipt gives of it.** -/
theorem receiveBody_receives (opening : Ty) (kind : KindDecl)
    (state : El I.carrier (stateG comG itemG more handles openings)) :
    evalBody I environment naturals (receiveBody com opening handles openings kind) indices
        [encode I.carrier _ state] =
      perform (receiveAt I comG admitted) >>= fun heard =>
        received kind.key state (heardOf I admitted heard) :=
  (receiveBody_run I environment naturals indices com opening handles openings kind _).trans
    (receiveCode_run environment naturals indices com evaluated admitted opening kind state)

end Law

/-! ## At a share of a commitment -/

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [DecidableEq D] [SampleableType D]
  {a : ProviderTable v X Seed A D} {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The law of the receipt at a share of a commitment**: the interpreter at the receipt's body
over the commitment's code, at a typed state, hears a commitment of the share's ground type and
gives what a receipt gives of it. -/
theorem CommitmentShare.receiveBody_receives (share : CommitmentShare a code C label)
    (environment : Environment a.library.interpretation) (naturals indices : List Nat)
    (admitted : admits v Core.receive [] [share.comG] = true) (handles openings : Nat)
    (kind : KindDecl)
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings)) :
    evalBody a.library.interpretation environment naturals
        (receiveBody code.com code.opening handles openings kind) indices
        [encode a.library.interpretation.carrier _ state] =
      perform (receiveAt a.library.interpretation share.comG admitted) >>= fun heard =>
        received kind.key state (heardOf a.library.interpretation admitted heard) :=
  Provider.receiveBody_receives environment naturals indices code.com share.com_eval admitted
    code.opening kind state

end Share

end

end QuodLibrary.Provider
