module

public import QuodLibrary.Provider.Compiled
public import QuodLibrary.Provider.Handlers
public import QuodLibrary.Provider.Wrapper
public import Demonstrandum.Bridge.Line.LineReader
public import Demonstrandum.Bridge.World.Safety

/-!
# The hearing under the receipt, on typed states

The verifier in hand hears through the line a hearing of code: the stage's hearer run under the
provider's receipt from the state of no handle, and then, for each handle that the receipt
made, as many openings as a handle has, which it files by handle beside the commitments. This
module says what that code means: a hearing that is typed, and gives the stage's transcript
with a typed state of one shape.

**The openings heard, filed** (`openedRow`, `openedTable`). The openings are heard in the order
of the handles, a handle's openings together. Filed, the openings of each handle below the
count are the handle's, and a handle past the count has none; the code's table of them is that
typed table written (`row_written`, `table_written`). The arm of the code at a count hears that
many values at the opening's ground type and gives the table (`openingsArm_run`).

**A state filled by a hearing** (`Filled`) counts its handles and holds openings exactly at the
handles below the count: with the commitments, which a receipt keeps exactly below the count
(`Counted`), every handle below the count has a commitment and its openings, and no handle past
it has either. The state that a run under the receipt ends at, with the openings heard filed,
is one (`stateFilled`, `Counted.filled`).

**The hearing on typed states** (`typedHearing`) is the hearer under the receipt on typed
states from the state of no handle, and then the hearing of as many openings as the count
times the openings of a handle, with the state filled. **The law of the code**
(`providerHearingCode_run`): in an environment whose first slot is the stage's hearer and whose
first package is installed as a handler that the typed receipt simulates, the run of the
hearing's code at a claim is the typed hearing, with what it gives written: the transcript and
the state. So every value that the hearing of code gives is a transcript with a filled state
written, and nothing is said of a path or of what a run can reach.

**At a share of a commitment** (`CommitmentShare.hearing_meaning`) that is the meaning of the
hearing under the receipt (`hearingUnder`), which the verifier in hand gives the line's reader
as its hearing: where the interpretation's vocabulary holds the description's, the naturals are
as many as the description's, and the receipt is installed.

**The names of the transcript** (`typedHearing_named`). Every handle of the transcript that the
typed hearing gives names a handle below the count of the state that it gives with it
(`Named`), at every reply: where the hearer, at every bound, asks and returns only names below
the bound if it is answered only names below it, and the typed hearing asks nothing but to draw
and to hear in public. The receipt replies the handle that the count names and then counts one
more, and what is drawn or heard in public is of data, which holds no handle
(`typedReceipt_step`); so by induction on the hearer, with the bound free, the transcript at
each end holds only names below the count there (`receipt_known`). The first condition is that
of a checked hearer that makes no handle, and the second is what the check of the hearing
under the receipt gives. **The named hearing** (`namedHearing`) is the typed hearing with that
fact beside each value that it gives, and the typed hearing is its values
(`namedHearing_val`), so that what replays one replays the other.

**The read-back** (`readBack`, `heardBack_written`). What the typed hearing gives, written, is
read back by the reader of the compiled interaction (`heardBack`) as the transcript with, for
each handle below the count in order, its commitment read at the label, and the plain value of
each of its openings: where the transcript names only handles that the state counts, at
readers of a commitment and of an opening that read what a typed one encodes to. A filled
state has a commitment and its openings at every handle below the count (`comMade`,
`rowMade`), so the read-back is a function of the value and never nothing.

SKELETON: real. Owed and not stated here: what the stage's decision with its queries answered
from a filled state, and the walk of the state's checks, read as at the transcript read back,
which is a part of the law of a provider's code (`QuodLibrary.Provider.providerCodeLaw`).
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp

public section

/-! ## The openings heard, filed -/

section Table

variable {c : Carriers} {itemG : GroundTy} {more : List GroundTy} {handles openings : Nat}

/-- The openings of a handle made lie within the openings heard. -/
theorem row_below {count openings handle place : Nat} (made : handle < count)
    (inside : place < openings) : handle * openings + place < count * openings := by
  have bound := Nat.mul_le_mul_right openings (Nat.succ_le_of_lt made)
  rw [Nat.succ_mul] at bound
  omega

/-- The openings of a handle, of the openings heard in the order of the handles. -/
@[expose] def openedRow (count : Nat)
    (heard : Fin (count * openings) → El c (openedG itemG more)) (handle : Fin count) :
    El c (.sequence openings fun _ => openedG itemG more) :=
  fun place => heard ⟨handle.val * openings + place.val, row_below handle.isLt place.isLt⟩

/-- **The openings of the handles**, of the openings heard where `count` handles were made: of
each handle below the count its openings, and none past it. -/
@[expose] def openedTable (count : Nat)
    (heard : Fin (count * openings) → El c (openedG itemG more)) :
    El c (tableG itemG more handles openings) :=
  fun handle =>
    if made : handle.val < count then
      writeOption (some (openedRow count heard ⟨handle.val, made⟩))
    else writeOption none

/-- The openings of a handle, taken from the openings heard as the code takes them, are its
typed openings written. -/
theorem row_written (count : Nat) (heard : Fin (count * openings) → El c (openedG itemG more))
    (handle : Fin count) :
    Val.sequence (((List.ofFn fun place => encode c (openedG itemG more)
        (heard place)).drop (handle.val * openings)).take openings).toArray =
      encode c (.sequence openings fun _ => openedG itemG more)
        (openedRow count heard handle) := by
  show _ = Val.sequence (Array.ofFn fun place : Fin openings =>
    encode c (openedG itemG more) (openedRow count heard handle place))
  congr 1
  have long : count * openings - handle.val * openings ≥ openings := by
    have bound := Nat.mul_le_mul_right openings (Nat.succ_le_of_lt handle.isLt)
    rw [Nat.succ_mul] at bound
    omega
  apply Array.ext
  · simp only [List.size_toArray, List.length_take, List.length_drop, List.length_ofFn,
      Array.size_ofFn]
    omega
  · intro place left right
    simp only [List.getElem_toArray, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      Array.getElem_ofFn]
    rfl

/-- **The code's table of the openings heard is the typed table written**: at each handle, the
openings that the code took for it where the handle is below the count, and none past it. -/
theorem table_written (count : Nat)
    (heard : Fin (count * openings) → El c (openedG itemG more)) :
    Val.sequence ((List.range handles).map fun handle =>
        (((List.range count).map fun row => Val.sequence (((List.ofFn fun place =>
          encode c (openedG itemG more) (heard place)).drop (row * openings)).take
            openings).toArray).map fun row => Val.inject 1 row).getD handle
          (Val.inject 0 (Val.tuple []))).toArray =
      encode c (tableG itemG more handles openings) (openedTable count heard) := by
  show _ = Val.sequence (Array.ofFn fun handle : Fin handles =>
    encode c (optionOf (.sequence openings fun _ => openedG itemG more))
      (openedTable count heard handle))
  congr 1
  apply Array.ext
  · simp only [List.size_toArray, List.length_map, List.length_range, Array.size_ofFn]
  · intro handle left right
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Array.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_map, openedTable]
    by_cases made : handle < count
    · simp only [List.getElem?_range made, Option.map_some, Option.getD_some, made, ↓reduceDIte,
        encode_writeOption_some]
      exact congrArg (Val.inject 1) (row_written count heard ⟨handle, made⟩)
    · have outside : (List.range count)[handle]? = none :=
        List.getElem?_eq_none (by simpa using made)
      simp only [outside, Option.map_none, Option.getD_none, made, ↓reduceDIte,
        encode_writeOption_none]

end Table

/-! ## A state filled by a hearing -/

section Filled

variable {c : Carriers} {comG itemG : GroundTy} {more : List GroundTy} {handles openings : Nat}

/-- **A state filled by a hearing**: it counts its handles, and it holds openings exactly at
the handles below the count. -/
@[expose] def Filled (state : El c (stateG comG itemG more handles openings)) : Prop :=
  Counted state ∧
    ∀ handle : Fin handles,
      (readOption (itemAt (firstOf (restOf (restOf (itemsOf state)))) handle)).isSome = true ↔
        handle.val < natOf (firstOf (itemsOf state))

/-- The state with the openings heard filed for the handles made. -/
@[expose] def stateFilled (state : El c (stateG comG itemG more handles openings))
    (heard : Fin (natOf (firstOf (itemsOf state)) * openings) → El c (openedG itemG more)) :
    El c (stateG comG itemG more handles openings) :=
  (natOf (firstOf (itemsOf state)), firstOf (restOf (itemsOf state)),
    openedTable (natOf (firstOf (itemsOf state))) heard, ())

/-- A state that counts its handles, with the openings heard filed, is filled. -/
theorem Counted.filled {state : El c (stateG comG itemG more handles openings)}
    (counted : Counted state)
    (heard : Fin (natOf (firstOf (itemsOf state)) * openings) → El c (openedG itemG more)) :
    Filled (stateFilled state heard) := by
  refine ⟨counted, fun handle => ?_⟩
  show (readOption (openedTable (natOf (firstOf (itemsOf state))) heard handle)).isSome =
    true ↔ handle.val < natOf (firstOf (itemsOf state))
  unfold openedTable
  by_cases made : handle.val < natOf (firstOf (itemsOf state))
  · simp only [made, ↓reduceDIte, readOption_writeOption, Option.isSome_some]
  · simp only [made, ↓reduceDIte, readOption_writeOption, Option.isSome_none,
      Bool.false_eq_true]

end Filled

/-! ## The hearing on typed states and the law of the code -/

section Hearing

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  {handles openings : Nat}

/-- **The hearing on typed states**, at a kind and a hearer: the hearer under the receipt on
typed states from the state of no handle, and then as many openings as the count times the
openings of a handle, heard at the opening's ground type; it gives the hearer's transcript and
the state filled with the openings heard. -/
@[expose] def typedHearing (key : Key) (hearer : Process I (Val I.carrier)) :
    Process I (Val I.carrier ×
      {state : El I.carrier (stateG comG itemG more handles openings) // Filled state}) :=
  (simulateQ (typedReceipt key) hearer).run ⟨stateStart, counted_start⟩ >>= fun result =>
    (fun heard => (result.1, (⟨stateFilled result.2.val heard, result.2.property.filled heard⟩ :
        {state : El I.carrier (stateG comG itemG more handles openings) // Filled state}))) <$>
      hearVector I (openedG itemG more) (natOf (firstOf (itemsOf result.2.val)) * openings)

/-- What the hearing gives, written: the transcript and the state. -/
@[expose] def heardWritten
    (heard : Val I.carrier ×
      {state : El I.carrier (stateG comG itemG more handles openings) // Filled state}) :
    Val I.carrier :=
  .tuple [heard.1, encode I.carrier (stateG comG itemG more handles openings) heard.2.val]

variable (environment : Environment I) (naturals : List Nat)

/-- **The arm of the hearing's code at a count** hears as many openings as the count times the
openings of a handle, at the opening's ground type, and gives the typed table of them
written. -/
theorem openingsArm_run (indices : List Nat) (opening : Ty)
    (opened : ∀ naturals families indices,
      opening.eval naturals families indices = openedG itemG more) (count : Nat) :
    (openingsArm opening handles openings count).run I environment naturals indices =
      (fun heard : Fin (count * openings) → El I.carrier (openedG itemG more) =>
          encode I.carrier (tableG itemG more handles openings) (openedTable count heard)) <$>
        hearVector I (openedG itemG more) (count * openings) := by
  unfold openingsArm
  rw [Code.run_each environment naturals _
    (fun _ => hearAt I (openedG itemG more) fun heard =>
      pure (encode I.carrier (openedG itemG more) heard)) indices
    (fun _ rest => by
      rw [Code.run_op, performAt_receive environment naturals indices opening _ (opened _ _ _)]),
    mapM_hearAt _ (count * openings) _ List.length_range, bind_map_left]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun heard => ?_
  rw [Code.run_each environment naturals
    (fun handle => Code.compute (opening.sequence (.literal openings))
      (.sequence (((List.ofFn fun place =>
        encode I.carrier (openedG itemG more) (heard place)).drop (handle * openings)).take
          openings)))
    (fun handle => pure (Val.sequence (((List.ofFn fun place =>
      encode I.carrier (openedG itemG more) (heard place)).drop (handle * openings)).take
        openings).toArray))
    indices (fun _ _ => rfl),
    mapM_pure_of_mem _ (fun handle => Val.sequence (((List.ofFn fun place =>
      encode I.carrier (openedG itemG more) (heard place)).drop (handle * openings)).take
        openings).toArray) _ fun _ _ => rfl, pure_bind]
  rw [Code.run_each environment naturals
    (fun row => Code.compute (openingsSlot opening openings) (.inject 1 row))
    (fun row => pure (Val.inject 1 row)) indices (fun _ _ => rfl),
    mapM_pure_of_mem _ (fun row => Val.inject 1 row) _ fun _ _ => rfl, pure_bind]
  simp only [Code.run_compute, Code.run_ret, Expression.value, orEnd, pure_bind]
  exact congrArg pure (table_written count heard)

/-- **The run of the hearing's code is the hearing on typed states, written.** In an
environment whose first slot is the stage's hearer and whose first package is installed as a
handler that the typed receipt simulates, at a claim: the hearer under the typed receipt from
the state of no handle, then the openings of the handles made, and the transcript with the
filled state written. -/
theorem providerHearingCode_run (com opening : Ty)
    (opened : ∀ naturals families indices,
      opening.eval naturals families indices = openedG itemG more) (key : Key)
    (hearer : Meaning I) (slot : environment.slots[0]? = some hearer)
    (install : PackageMeaning I) (package : environment.packages[0]? = some install)
    (handler : QueryImpl.Stateful (signature I) (Demonstrandum.operations I) (Val I.carrier))
    (installed : install [] [] = .ok handler)
    (law : Simulates (underPackage I handler) (typedReceipt (comG := comG) key)
      (fun state => encode I.carrier (stateG comG itemG more handles openings) state.val))
    (transcript : Ty) (claim : Val I.carrier) :
    (providerHearingCode naturals.length transcript com opening handles openings claim).run I
        environment naturals [] =
      heardWritten <$> typedHearing (comG := comG) (itemG := itemG) (more := more)
        (handles := handles) (openings := openings) key (hearer naturals [claim]) := by
  have start : (simulateQ (underPackage I handler) (hearer naturals [claim])).run
      (encode I.carrier (stateG comG itemG more handles openings) stateStart) =
        Prod.map id (fun state => encode I.carrier (stateG comG itemG more handles openings)
          state.val) <$>
          (simulateQ (typedReceipt key) (hearer naturals [claim])).run
            ⟨stateStart, counted_start⟩ :=
    (law.run (hearer naturals [claim]) ⟨stateStart, counted_start⟩).symm
  unfold providerHearingCode
  simp only [Code.run_compute, Expression.value, orEnd, pure_bind, strict_literal,
    except_map_ok, Code.run_under, Code.run_call, Code.run_ret]
  rw [callAt_known environment naturals [] 0 _ _ hearer naturals slot
      (sized_parameters naturals),
    underAt_known environment naturals [] 0 [] [] _ _ install [] handler package rfl installed,
    bind_pure, ← encode_stateStart (I := I) (comG := comG) (itemG := itemG) (more := more),
    start]
  unfold typedHearing
  simp only [Functor.map_map, bind_map_left, map_bind]
  refine bind_congr fun result => ?_
  have reached : (List.range (handles + 1))[natOf (firstOf (itemsOf result.2.val))]? =
      some (natOf (firstOf (itemsOf result.2.val))) :=
    List.getElem?_range (Nat.lt_succ_of_le result.2.property.1)
  simp only [Prod.map, id, projectAt, inScope, List.getElem?_cons_zero, List.getElem?_cons_succ,
    encode_tuple, encodeAll_cons, encode_nat, pure_bind, Code.run_natural,
    Code.runArm_generated, reached, openingsArm_run environment naturals [] opening opened,
    bind_map_left]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun heard => ?_
  simp only [Code.run_compute, Code.run_ret, Expression.value, orEnd, pure_bind]
  rfl

end Hearing

/-! ## The names of the transcript -/

section Names

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  {handles openings : Nat}

/-- A name below a bound, at every label. -/
@[expose] def NameBelow (bound : Nat) : OracleLabel → Nat → Prop := fun _ name => name < bound

/-- **A step of the typed receipt keeps the names below the count.** At every reply, the state
after an operation counts at least what it counted, and the answer holds only names below
every bound from the count after: the kind's receipt answers the handle that the count names
and counts one more, and every other operation, where the step asks nothing but to draw and to
hear in public, answers a value of data and keeps the state. -/
theorem typedReceipt_step (key : Key) (operation : Operation I)
    (state : {state : El I.carrier (stateG comG itemG more handles openings) // Counted state})
    (only : Effects.Only [Core.coin.key, Core.receive.key]
      ((typedReceipt key (.inl operation)).run state))
    (answer : (signature I).Range (.inl operation) ×
      {state : El I.carrier (stateG comG itemG more handles openings) // Counted state})
    (reached : answer ∈ support ((typedReceipt key (.inl operation)).run state)) :
    natOf (firstOf (itemsOf state.val)) ≤ natOf (firstOf (itemsOf answer.2.val)) ∧
      ∀ bound, natOf (firstOf (itemsOf answer.2.val)) ≤ bound →
        Provenance.Known (NameBelow bound) (encode I.carrier operation.reply answer.1) := by
  by_cases receives : operation.declaration.key = .ofKind key .receive
  · simp only [typedReceipt, StateT.run_mk, receives, ↓reduceIte] at reached
    by_cases admitted : admits v Core.receive [] [comG] = true
    · rw [hearAt_admitted admitted, mem_support_bind_iff] at reached
      obtain ⟨heard, -, reached⟩ := reached
      by_cases below : natOf (firstOf (itemsOf state.val)) < handles
      · simp only [below, ↓reduceDIte] at reached
        cases found : decode I.carrier operation.reply
            (.handle key [] [] (natOf (firstOf (itemsOf state.val)))) with
        | none =>
          rw [found] at reached
          simp only [inScope, orEnd, map_eq_bind_pure_comp, exit_bind, support_exit,
            Set.mem_empty_iff_false] at reached
        | some reply =>
          rw [found] at reached
          obtain ⟨given, inside, rfl⟩ := mem_support_map_peel _ _ reached
          have same : given = reply := eq_of_mem_support_pure _ inside
          subst same
          exact ⟨Nat.le_succ _, fun bound within =>
            Provenance.decoded _ _ found fun _ => within⟩
      · simp only [below, ↓reduceDIte, support_exit, Set.mem_empty_iff_false] at reached
    · rw [hearAt_refused admitted, support_exit] at reached
      exact reached.elim
  · simp only [typedReceipt, StateT.run_mk, receives, ↓reduceIte] at reached only
    obtain ⟨reply, -, rfl⟩ := mem_support_map_peel _ _ reached
    have listed := only.of_map.1
    have data : operation.reply.isData = true := Execution.ordinaryReply operation (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with coin | receive
      · rw [coin]; rfl
      · rw [receive]; rfl)
    exact ⟨Nat.le_refl _, fun bound _ => Provenance.data _ data reply⟩

/-- **A run under the typed receipt returns only names below the count that it ends at**, at
every reply: where the process, at every bound from the count of the state that the run starts
from, asks and returns only names below the bound if it is answered only names below it, and
the run asks nothing but to draw and to hear in public. The bound is free through the
induction: at a receipt the handle that the count names is below every bound from the count
after, and at an end the bound is the count there. -/
theorem receipt_known (key : Key) (process : Process I (Val I.carrier)) :
    ∀ state : {state : El I.carrier (stateG comG itemG more handles openings) // Counted state},
      (∀ bound, natOf (firstOf (itemsOf state.val)) ≤ bound →
        Provenance.Complies (NameBelow bound) (Provenance.Known (NameBelow bound)) process) →
      Effects.Only [Core.coin.key, Core.receive.key]
        ((simulateQ (typedReceipt key) process).run state) →
      ∀ result ∈ support ((simulateQ (typedReceipt key) process).run state),
        Provenance.Known (NameBelow (natOf (firstOf (itemsOf result.2.val)))) result.1 := by
  induction process using OracleComp.inductionOn with
  | pure said =>
    intro state keeps _ result reached
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst reached
    exact keeps _ (Nat.le_refl _)
  | query_bind node next ih =>
    intro state keeps only result reached
    cases node with
    | inl operation =>
      rw [simulateQ_run_query_bind] at reached only
      rw [mem_support_bind_iff] at reached
      obtain ⟨answer, stepped, reached⟩ := reached
      obtain ⟨grew, known⟩ := typedReceipt_step key operation state only.first answer stepped
      exact ih answer.1 answer.2
        (fun bound within => (keeps bound (Nat.le_trans grew within)).2 answer.1
          (known bound within))
        (only.after stepped) result reached
    | inr which =>
      rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨answer, -, -⟩ := reached
      exact nomatch answer.1

/-- What a hearing on typed states gives names only handles that its state counts: every handle
of the transcript names one below the count. It is what the read-back of the hearing asks of
the transcript (`heardBack`). -/
@[expose] def Named (heard : Val I.carrier ×
    {state : El I.carrier (stateG comG itemG more handles openings) // Filled state}) : Prop :=
  namesBelow (natOf (firstOf (itemsOf heard.2.val))) heard.1 = true

/-- **The hearing on typed states names only handles that its state counts**, at every reply:
where the hearer, at every bound, asks and returns only names below the bound if it is answered
only names below it, and the hearing asks nothing but to draw and to hear in public. -/
theorem typedHearing_named (key : Key) (hearer : Process I (Val I.carrier))
    (keeps : ∀ bound,
      Provenance.Complies (NameBelow bound) (Provenance.Known (NameBelow bound)) hearer)
    (only : Effects.Only [Core.coin.key, Core.receive.key]
      (typedHearing (comG := comG) (itemG := itemG) (more := more) (handles := handles)
        (openings := openings) key hearer)) :
    ∀ heard ∈ support (typedHearing (comG := comG) (itemG := itemG) (more := more)
      (handles := handles) (openings := openings) key hearer), Named heard := by
  intro heard reached
  unfold typedHearing at reached only
  rw [mem_support_bind_iff] at reached
  obtain ⟨result, ran, reached⟩ := reached
  obtain ⟨_, -, rfl⟩ := mem_support_map_peel _ _ reached
  exact namesBelow_of_known _ (fun _ _ within => within) _
    (receipt_known key hearer _ (fun bound _ => keeps bound) only.first result ran)

/-- **The named hearing**: the hearing on typed states with, beside each value that it gives,
that the transcript names only handles that the state counts. -/
@[expose] def namedHearing (key : Key) (hearer : Process I (Val I.carrier))
    (named : ∀ heard ∈ support (typedHearing (comG := comG) (itemG := itemG) (more := more)
      (handles := handles) (openings := openings) key hearer), Named heard) :
    Process I {heard : Val I.carrier ×
      {state : El I.carrier (stateG comG itemG more handles openings) // Filled state} //
        Named heard} :=
  (fun heard => ⟨heard.1, named heard.1 heard.2⟩) <$>
    MonadAttach.attach (typedHearing key hearer)

/-- The hearing on typed states is the values of the named hearing. -/
theorem namedHearing_val (key : Key) (hearer : Process I (Val I.carrier))
    (named : ∀ heard ∈ support (typedHearing (comG := comG) (itemG := itemG) (more := more)
      (handles := handles) (openings := openings) key hearer), Named heard) :
    Subtype.val <$> namedHearing key hearer named = typedHearing key hearer := by
  rw [namedHearing, Functor.map_map]
  exact WeaklyLawfulMonadAttach.map_attach

end Names

/-! ## The read-back of what the hearing gives -/

/-- Values at places that each read as some value read, in order, as those values. -/
theorem mapM_ofFn {α β : Type} (read : α → Option β) :
    ∀ {count : Nat} (items : Fin count → α) (values : Fin count → β),
      (∀ place, read (items place) = some (values place)) →
      (List.ofFn items).mapM read = some (List.ofFn values)
  | 0, _, _, _ => rfl
  | count + 1, items, values, reads => by
    rw [List.ofFn_succ, List.mapM_cons, List.ofFn_succ, reads 0,
      mapM_ofFn read (fun place => items place.succ) (fun place => values place.succ)
        (fun place => reads place.succ)]
    rfl

/-- The first values at places, where each of them reads as some value, read in order as those
values. -/
theorem mapM_take_ofFn {α β : Type} (read : α → Option β) :
    ∀ (count length : Nat) (items : Fin length → α) (within : count ≤ length)
      (values : Fin count → β),
      (∀ place : Fin count, read (items (Fin.castLE within place)) = some (values place)) →
      ((List.ofFn items).take count).mapM read = some (List.ofFn values)
  | 0, _, _, _, _, _ => rfl
  | count + 1, 0, _, within, _, _ => absurd within (Nat.not_succ_le_zero count)
  | count + 1, length + 1, items, within, values, reads => by
    rw [List.ofFn_succ, List.take_succ_cons, List.mapM_cons, List.ofFn_succ]
    have first := reads 0
    have rest := mapM_take_ofFn read count length (fun place => items place.succ)
      (Nat.le_of_succ_le_succ within) (fun place => values place.succ)
      (fun place => reads place.succ)
    rw [show items 0 = items (Fin.castLE within 0) from rfl, first, rest]
    rfl

section Back

variable {v : Vocabulary} {I : Interpretation v} {D : Type} {comG itemG : GroundTy}
  {more : List GroundTy} {handles openings : Nat}

/-- The slot of a handle among the commitments, written, reads as the commitment that it holds,
read: at a reader that reads what a typed commitment encodes to. -/
theorem comOf_encode (comBack : Val I.carrier → Option D) (readCom : El I.carrier comG → D)
    (law : ∀ com, comBack (encode I.carrier comG com) = some (readCom com))
    (slot : El I.carrier (optionOf comG)) :
    comOf I comBack (encode I.carrier (optionOf comG) slot) = (readOption slot).map readCom := by
  rcases slot with _ | value | impossible
  · rfl
  · exact law value
  · exact nomatch impossible

/-- The slot of a handle among the openings, written, reads as the openings that it holds, each
written. -/
theorem openedOf_encode
    (slot : El I.carrier (optionOf (.sequence openings fun _ => openedG itemG more))) :
    openedOf I (encode I.carrier _ slot) = (readOption slot).map fun row =>
      List.ofFn fun place => encode I.carrier (openedG itemG more) (itemAt row place) := by
  rcases slot with _ | row | impossible
  · rfl
  · exact congrArg some Array.toList_ofFn
  · exact nomatch impossible

/-- The commitment of a handle below the count of a filled state. -/
@[expose] def comMade (state : El I.carrier (stateG comG itemG more handles openings))
    (filled : Filled state) (handle : Fin (natOf (firstOf (itemsOf state)))) :
    El I.carrier comG :=
  (readOption (itemAt (firstOf (restOf (itemsOf state)))
    (Fin.castLE filled.1.1 handle))).get ((filled.1.2 _).mpr handle.isLt)

/-- The openings of a handle below the count of a filled state. -/
@[expose] def rowMade (state : El I.carrier (stateG comG itemG more handles openings))
    (filled : Filled state) (handle : Fin (natOf (firstOf (itemsOf state)))) :
    El I.carrier (.sequence openings fun _ => openedG itemG more) :=
  (readOption (itemAt (firstOf (restOf (restOf (itemsOf state))))
    (Fin.castLE filled.1.1 handle))).get ((filled.2 _).mpr handle.isLt)

/-- **What the hearing on typed states gives, read back**: the transcript, the handles made at
a label with their commitments read, in order, and the plain value of each opening of each. -/
@[expose] def readBack (readCom : El I.carrier comG → D)
    (readOpened : El I.carrier (openedG itemG more) → List UInt8) (label : OracleLabel)
    (heard : Val I.carrier ×
      {state : El I.carrier (stateG comG itemG more handles openings) // Filled state}) :
    (Val I.carrier × Handles OracleLabel fun _ => D) × List (List (List UInt8)) :=
  ((heard.1, List.ofFn fun handle =>
      (⟨label, readCom (comMade heard.2.val heard.2.property handle)⟩ : (_ : OracleLabel) × D)),
    List.ofFn fun handle => List.ofFn fun place =>
      readOpened (itemAt (rowMade heard.2.val heard.2.property handle) place))

/-- The read-back at written parts: a transcript that names only handles below a count, the
count, and commitments and openings written that hold a commitment and openings at every handle
below the count. -/
theorem heardBack_parts (comBack : Val I.carrier → Option D)
    (openedBack : Val I.carrier → Option (List UInt8)) (label : OracleLabel)
    (readCom : El I.carrier comG → D)
    (readOpened : El I.carrier (openedG itemG more) → List UInt8)
    (comLaw : ∀ com, comBack (encode I.carrier comG com) = some (readCom com))
    (openedLaw : ∀ opening,
      openedBack (encode I.carrier (openedG itemG more) opening) = some (readOpened opening))
    (said : Val I.carrier) (count : Nat)
    (commitments : Fin handles → El I.carrier (optionOf comG))
    (table : Fin handles →
      El I.carrier (optionOf (.sequence openings fun _ => openedG itemG more)))
    (within : count ≤ handles) (below : namesBelow count said = true)
    (coms : Fin count → El I.carrier comG)
    (rows : Fin count → El I.carrier (.sequence openings fun _ => openedG itemG more))
    (comsAt : ∀ handle, readOption (commitments (Fin.castLE within handle)) = some (coms handle))
    (rowsAt : ∀ handle, readOption (table (Fin.castLE within handle)) = some (rows handle)) :
    heardBack I comBack openedBack label
        (.tuple [said, .tuple [.nat count,
          .sequence (Array.ofFn fun position =>
            encode I.carrier (optionOf comG) (commitments position)),
          .sequence (Array.ofFn fun position => encode I.carrier
            (optionOf (.sequence openings fun _ => openedG itemG more)) (table position))]]) =
      some ((said, List.ofFn fun handle =>
          (⟨label, readCom (coms handle)⟩ : (_ : OracleLabel) × D)),
        List.ofFn fun handle => List.ofFn fun place =>
          readOpened (itemAt (rows handle) place)) := by
  simp only [heardBack, below, Array.size_ofFn, within, decide_true, Bool.and_self, ↓reduceIte,
    Array.toList_ofFn]
  rw [mapM_take_ofFn (comOf I comBack) count handles _ within
      (fun handle => readCom (coms handle))
      (fun handle => (comOf_encode comBack readCom comLaw _).trans
        (congrArg (Option.map readCom) (comsAt handle))),
    mapM_take_ofFn (openedOf I) count handles _ within
      (fun handle => List.ofFn fun place => encode I.carrier (openedG itemG more)
        (itemAt (rows handle) place))
      (fun handle => (openedOf_encode _).trans (congrArg (Option.map _) (rowsAt handle)))]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [mapM_ofFn (fun openings => List.mapM openedBack openings) _
    (fun handle => List.ofFn fun place => readOpened (itemAt (rows handle) place))
    (fun handle => mapM_ofFn openedBack _ _ fun place => openedLaw _)]
  simp only [Option.bind_some, List.map_ofFn]
  rfl

/-- **What the hearing on typed states gives, written, reads back as its read-back**, where
the transcript names only handles that the state counts: at readers of a commitment and of an
opening that read what a typed one encodes to. -/
theorem heardBack_written (comBack : Val I.carrier → Option D)
    (openedBack : Val I.carrier → Option (List UInt8)) (label : OracleLabel)
    (readCom : El I.carrier comG → D)
    (readOpened : El I.carrier (openedG itemG more) → List UInt8)
    (comLaw : ∀ com, comBack (encode I.carrier comG com) = some (readCom com))
    (openedLaw : ∀ opening,
      openedBack (encode I.carrier (openedG itemG more) opening) = some (readOpened opening))
    (heard : Val I.carrier ×
      {state : El I.carrier (stateG comG itemG more handles openings) // Filled state})
    (named : Named heard) :
    heardBack I comBack openedBack label (heardWritten heard) =
      some (readBack readCom readOpened label heard) := by
  obtain ⟨said, ⟨⟨count, commitments, table, _⟩, filled⟩⟩ := heard
  exact heardBack_parts comBack openedBack label readCom readOpened comLaw openedLaw said
    (natOf count) commitments table filled.1.1 named _ _
    (fun _ => (Option.some_get _).symm) (fun _ => (Option.some_get _).symm)

end Back

/-! ## At a share of a commitment -/

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [DecidableEq D] [SampleableType D]
  {a : ProviderTable v X Seed A D} {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The hearing under the receipt is the hearing on typed states, written**, at a share of a
commitment: the stage's hearer under the typed receipt from the state of no handle, then the
openings of the handles made, and the transcript with the filled state written. -/
theorem CommitmentShare.hearing_meaning {kind : KindDecl}
    (share : CommitmentShare a code C label) (vocabulary : Vocabulary)
    (signature : DescriptionSignature) (hearer : Resolved) (handles openings : Nat)
    (held : v.holds vocabulary = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals)
    {handler : QueryImpl.Stateful (Demonstrandum.signature a.library.interpretation)
      (Demonstrandum.operations a.library.interpretation)
      (Val a.library.interpretation.carrier)}
    (installed : packageMeaning a.library.interpretation
      (receiptOf code vocabulary handles openings kind) [] [] = .ok handler)
    (claim : Val a.library.interpretation.carrier) :
    meaning a.library.interpretation
        (hearingUnder code vocabulary signature hearer
          (receiptOf code vocabulary handles openings kind) handles openings)
        naturals [claim] =
      heardWritten <$> typedHearing (comG := share.comG) (itemG := share.itemG)
        (more := share.more) (handles := handles) (openings := openings) kind.key
        (meaning a.library.interpretation hearer naturals [claim]) := by
  rw [hearingUnder, meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, List.map_nil, eval,
    providerHearing, held, counted, List.length_cons, List.length_nil, beq_self_eq_true,
    Bool.and_self, List.reverse_cons, List.reverse_nil, List.nil_append]
  refine (providerHearing_run a.library.interpretation _ naturals [] vocabulary
    signature.naturals signature.claim signature.transcript hearer.signature
    (receiptOf code vocabulary handles openings kind).signature code.com code.opening handles
    openings claim).trans ?_
  rw [← counted]
  exact providerHearingCode_run _ naturals code.com code.opening share.opening_eval kind.key
    (meaning a.library.interpretation hearer) rfl _ rfl handler installed
    (share.receiptSimulates vocabulary handles openings kind installed) _ claim

end Share

end

end QuodLibrary.Provider
