module

public import DemonstrandumTests.Support.Layers.Laws
public import Demonstrandum.Source.Follows.Ideal
public import DemonstrandumTests.Support.Claims
public import Demonstrandum.Source.Follows.Loop
public import Demonstrandum.Source.Follows.Messages
public import Demonstrandum.Source.Ties
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Positions
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Frame

/-!
# A loop of committed rounds, and a decision after it that asks each

At a count of rounds that is a natural of the description, every round hears an oracle message
and draws a position; after the loop one more position is drawn, and the decision asks the
message of every round at the sum of the round's position and the last. The steps follow their
part by the rules, at the payloads heard (`layered_follows`): a state of the loop is the table of
the messages heard, a round adds its message (`round_follows`), and after the loop the table
holds a message at the handle of every round of the sequence (`rounds_kept`), which is what the
check asks (`zeros_judges`).

At the root the ideal decision of the description, which the theory reads by position at the
end, accepts exactly where every round's message is zero at its position (`layered_ideal`), at
every count.
-/

namespace DemonstrandumTests.Source.Follows.Layered

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Layers

@[expose] public section

variable {I : Interpretation vocabulary} {Plain : Type} {Salt Payload : OracleLabel → Type}
  (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-! ## The check -/

/-- The check in hand. -/
def zerosR : Resolved := .mk zeros 0 [] [] [] []

/-- The body of the check's loop. -/
def zeroBody : Body := .mk [
  .compute handle (.project 1 0),
  .compute position (.project 2 1),
  .compute doubled
    (.function Core.boundedAdd.key ⟨[.literal length, .literal length], []⟩ [0, 5]),
  .compute (.tuple [.bounded (.literal 2), position])
    (.function Core.boundedSplit.key ⟨[.literal 2, .literal length], []⟩ [0]),
  .compute position (.project 0 1),
  .op .nat query ⟨[], []⟩ [4, 0],
  .compute .nat (.natural (.literal 0)),
  .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [1, 0]),
  .branch .bool .boolean 8 [.mk [] 8, .mk [] 0],
  .compute unit (.tuple []),
  .compute (.tuple [.bool, unit]) (.tuple [1, 0])] 0

/-- The item of a round on the wire: its handle and its position. -/
def item (name : Nat) (place : Fin length) : Val I.carrier :=
  .tuple [.handle layer.key [] [] name, .nat place.val]

/-- **A round of the check** asks the round's message at the sum of its position and the last. -/
theorem zero_round (naturals indices : List Nat) (rest : List (Val I.carrier)) (state : Bool)
    (name : El I.carrier handleType) (place shift : Fin length) (first : Val I.carrier) :
    evalBody I ⟨[], [], []⟩ naturals zeroBody indices
        (.bool state :: .tuple [encode I.carrier handleType name, .nat place.val] :: first ::
          .nat shift.val :: rest) =
      perform (queryNode name (place + shift)) >>= fun answer =>
        pure (.tuple [.bool (state && decide (answerNat answer = 0)), .tuple []]) := by
  have lengths : List.mapM (sized naturals indices) [Size.literal length, Size.literal length] =
      (Except.ok [length, length] : Except Ending (List Nat)) := by
    simp only [List.mapM_cons, List.mapM_nil, sized_literal]
    rfl
  have halves : List.mapM (sized naturals indices) [Size.literal 2, Size.literal length] =
      (Except.ok [2, length] : Except Ending (List Nat)) := by
    simp only [List.mapM_cons, List.mapM_nil, sized_literal]
    rfl
  simp only [zeroBody, evalBody_mk, evalStatements_cons, evalStatement_compute, evalExpression,
    lengths, valuesAt, List.getElem?_cons_succ, List.getElem?_cons_zero, inScope, List.map_nil,
    Quod.Datum.Bytes.ok_bind, orEnd, pure_bind]
  rw [I.apply_boundedAdd length length place shift]
  simp only [pure_bind, halves, Quod.Datum.Bytes.ok_bind]
  rw [I.apply_boundedSplit 2 length ⟨place.val + shift.val, by omega⟩]
  simp only [pure_bind, evalStatement_op]
  unfold evalOperation
  simp only [DemonstrandumTests.Layers.query, List.mapM_nil, valuesAt, List.getElem?_cons_succ,
    List.getElem?_cons_zero, inScope, Quod.Datum.Bytes.ok_bind, List.map_nil, pure_bind]
  rw [show ((place.val + shift.val) % length) = (place + shift).val from rfl, query_built]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  refine congrArg (perform (queryNode name (place + shift)) >>= ·) (funext fun answer => ?_)
  have encoded : encode I.carrier (queryNode name (place + shift)).reply answer =
      .nat (answerNat answer) := rfl
  have zero : (strict naturals indices (NatExpr.literal 0) >>= pure ∘ Val.nat :
      Except Ending (Val I.carrier)) = .ok (.nat 0) := rfl
  have equals : I.apply Core.dataEq.key
      ⟨[], List.map (Ty.family naturals [] indices) [Ty.nat]⟩
        [.nat (answerNat answer), .nat 0] = .ok (.bool (decide (answerNat answer = 0))) :=
    equal_law I (answerNat answer) 0
  simp only [encoded, zero, Quod.Datum.Bytes.ok_bind, pure_bind, equals]
  rw [evalStatement_branch_boolean _ _ _ _ _ _ _ _ state rfl]
  cases state with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, evalArm_zero, evalBody_mk, evalStatements_nil,
      inScope, orEnd, List.getElem?_cons_succ, List.getElem?_cons_zero, pure_bind,
      Bool.false_and]
    rfl
  | true =>
    simp only [↓reduceIte, evalArm_succ, evalArm_zero, evalBody_mk, evalStatements_nil,
      inScope, orEnd, List.getElem?_cons_zero, pure_bind, Bool.true_and]
    rfl

/-- What the check asks of an item of the sequence: its handle names a message that is kept, and
the message is zero at the sum of the item's position and the last. -/
def ZeroAt (table : Handles OracleLabel (Salted Salt Payload)) (shift : Fin length)
    (value : Val I.carrier) : Prop :=
  ∃ name payload place, value = item name place ∧ Handles.Holds table layerLabel name payload ∧
    answerNat (payloads layerLabel payload (positionAt (place + shift))) = 0

variable (I) in
/-- An item of a round that is kept: its handle names a message of the table. -/
def Kept (table : Handles OracleLabel (Salted Salt Payload)) (value : Val I.carrier) : Prop :=
  ∃ name payload place, value = item name place ∧ Handles.Holds table layerLabel name payload

theorem zeroAt_iff {table : Handles OracleLabel (Salted Salt Payload)} {name : Nat}
    {payload : Payload layerLabel} (place shift : Fin length)
    (holds : Handles.Holds table layerLabel name payload) :
    ZeroAt payloads table shift (item name place) ↔
      answerNat (payloads layerLabel payload (positionAt (place + shift))) = 0 := by
  refine ⟨?_, fun zero => ⟨name, payload, place, rfl, holds, zero⟩⟩
  rintro ⟨name', payload', place', same, holds', zero⟩
  simp only [item, Val.tuple.injEq, List.cons.injEq, Val.handle.injEq, Val.nat.injEq, true_and,
    and_true] at same
  obtain ⟨rfl, places⟩ := same
  obtain rfl : place = place' := Fin.ext places
  obtain rfl := holds.unique holds'
  exact zero

/-- One round of the check's loop over the sequence of the items. -/
def checkRound (naturals : List Nat) (items : List (Val I.carrier)) (shift : Fin length)
    (count turn : Nat) (carried : Val I.carrier) : Process I (Val I.carrier × Val I.carrier) :=
  match itemsAt [.sequence items.toArray] turn with
  | some read =>
    evalBody I ⟨[], [], []⟩ naturals zeroBody [turn, count - turn - 1]
        (carried :: read.reverse ++ [.bool true, .nat shift.val, .sequence items.toArray]) >>= fun
      | .tuple [next, item] => pure (next, item)
      | _ => exit .fault
  | none => exit .fault

/-- **The rounds of the check judge the items from one on**, where every item is kept: they end
with whether the state was true and every item from there is zero. -/
theorem zero_rounds (table : Handles OracleLabel (Salted Salt Payload)) (naturals : List Nat)
    (items : List (Val I.carrier)) (shift : Fin length) (count : Nat)
    (kept : ∀ value ∈ items, Kept I table value) :
    (left turn : Nat) → (state : Bool) → (pre rest : List (Val I.carrier)) →
    pre.length = turn → rest.length = left → items = pre ++ rest →
    ∃ passed given, roundsFrom (fun turn carried =>
          judgedBy I ((payloadsHeard Plain Salt payloads).answers table)
            (checkRound naturals items shift count turn carried)) left turn (.bool state) =
        pure (.bool passed, given) ∧
      (passed = true ↔ state = true ∧ ∀ value ∈ rest, ZeroAt payloads table shift value)
  | 0, _, state, _, rest, _, lengthRest, _ => by
    obtain rfl := List.length_eq_zero_iff.mp lengthRest
    exact ⟨state, [], rfl, by simp⟩
  | left + 1, turn, state, pre, rest, lengthPre, lengthRest, whole => by
    obtain ⟨value, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one lengthRest
    obtain ⟨name, payload, place, rfl, holds⟩ := kept value (by rw [whole]; simp)
    have here : items.toArray[turn]? = some (item name place) := by
      simp [whole, ← lengthPre]
    obtain ⟨passed, given, ended, judged⟩ := zero_rounds table naturals items shift count kept
      left (turn + 1) (state && decide (answerNat (payloads layerLabel payload
        (positionAt (place + shift))) = 0)) (pre ++ [item name place]) rest (by simp [lengthPre])
      (by simpa using lengthRest) (by rw [whole]; simp)
    have step : judgedBy I ((payloadsHeard Plain Salt payloads).answers table)
        (checkRound naturals items shift count turn (.bool state)) =
        pure (.bool (state && decide (answerNat (payloads layerLabel payload
          (positionAt (place + shift))) = 0)), .tuple []) := by
      have read : itemsAt [(.sequence items.toArray : Val I.carrier)] turn =
          some [item name place] := by
        simp [itemsAt, here]
      simp only [checkRound, read, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]
      rw [show item name place = .tuple [encode I.carrier handleType ⟨name⟩, .nat place.val]
        from rfl, zero_round naturals _ _ state ⟨name⟩ place shift (.bool true), bind_assoc,
        judgedBy_queryNode (known := (payloadsHeard Plain Salt payloads).answers table) ⟨name⟩
          (place + shift) (holds.answers payloads (positionAt (place + shift)))]
      simp only [pure_bind, judgedBy_pure]
    refine ⟨passed, .tuple [] :: given, ?_, ?_⟩
    · simp only [roundsFrom, step, pure_bind, ended, map_pure]
    · rw [judged, List.forall_mem_cons, zeroAt_iff payloads place shift holds]
      simp [and_assoc]

/-- The one natural of the description, in scope. -/
theorem sized_count (count : Nat) (indices : List Nat) :
    sized [count] indices (Size.parameter 0) = .ok count := by
  simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]

/-- A slot called at the description's natural and at values in scope is its meaning there. -/
theorem callMeaning_at (environment : Environment I) (count : Nat) (values : List (Val I.carrier))
    (callee : List Nat → List (Val I.carrier) → Process I (Val I.carrier))
    (slot : environment.slots[0]? = some callee) (arguments : List Nat)
    (found : List (Val I.carrier)) (at_ : valuesAt values arguments = some found) :
    callMeaning environment [count] [] values 0 [.parameter 0] arguments =
      callee [count] found := by
  unfold callMeaning
  rw [show List.mapM (sized [count] []) [Size.parameter 0] = .ok [count] by
    rw [List.mapM_cons, sized_count]; rfl]
  simp only [slot, at_, inScope, Quod.Datum.Bytes.ok_bind]
  rfl

/-- **The check** at a count and a sequence is its rounds from a true state, and then the last
state. -/
theorem zeros_meaning (count : Nat) (items : List (Val I.carrier)) (shift : Fin length) :
    meaning I zerosR [count] [.sequence items.toArray, .nat shift.val] =
      roundsFrom (checkRound [count] items shift count) count 0 (.bool true) >>= fun out =>
        pure out.1 := by
  unfold zerosR
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  have holds : vocabulary.holds zeros.vocabulary = true := by decide +kernel
  rw [ite_eq_left_iff.mpr (fun no => absurd (by rw [holds]; rfl) no)]
  have counted := sized_count count []
  rw [← rounds_bind count (checkRound [count] items shift count) (.bool true)
    fun out => pure out.1]
  rw [show zeros.body = .mk [.compute .bool (.boolean true),
      .loop (.tuple [.bool, .sequence unit (.parameter 0)]) (.parameter 0) .bool 0 [2] unit
        zeroBody,
      .compute .bool (.project 0 0)] 0 from rfl]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_compute, evalExpression,
    evalStatement_loop, loopMeaning, loopRounds, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.getElem?_cons_zero, inScope, counted, valuesAt,
    List.getElem?_cons_succ, Quod.Datum.Bytes.ok_bind, orEnd, pure_bind, map_eq_bind_pure_comp]
  rw [show (pure (Val.bool true, count, [Val.sequence items.toArray]) :
      Except Ending (Val I.carrier × Nat × List (Val I.carrier))) =
        .ok (Val.bool true, count, [Val.sequence items.toArray]) from rfl]
  simp only [bind_assoc, Function.comp_apply, pure_bind, List.getElem?_cons_zero, inScope, orEnd,
    evalStatements_nil]
  refine congrArg (fun body => rounds count body (Val.bool true) >>= fun out => pure out.1)
    (funext fun turn => funext fun carried => ?_)
  unfold checkRound
  cases itemsAt [(Val.sequence items.toArray : Val I.carrier)] turn.val with
  | none => rfl
  | some read =>
    refine congrArg (evalBody I _ _ zeroBody _ _ >>= ·) (funext fun value => ?_)
    split
    · rfl
    · rename_i different
      split
      · exact (different _ _ rfl).elim
      · rfl

/-- **The check judges every round's message**, at a table that keeps the message of every item
of the sequence. -/
theorem zeros_judges (count : Nat) (items : List (Val I.carrier)) (shift : Fin length)
    (table : Handles OracleLabel (Salted Salt Payload)) (counted : items.length = count)
    (kept : ∀ value ∈ items, Kept I table value) :
    Judges (judgedBy I ((payloadsHeard Plain Salt payloads).answers table)
        (meaning I zerosR [count] [.sequence items.toArray, .nat shift.val] >>= checked))
      (∀ value ∈ items, ZeroAt payloads table shift value) () := by
  obtain ⟨passed, given, ended, judged⟩ := zero_rounds (Plain := Plain) payloads table [count]
    items shift count kept count 0 true [] items rfl counted rfl
  rw [zeros_meaning, bind_assoc, judgedBy_bind,
    roundsFrom_map (fun {_} => judgedBy I ((payloadsHeard Plain Salt payloads).answers table))
      (fun _ => judgedBy_pure _) (fun x f => judgedBy_bind x f), ended]
  simp only [pure_bind]
  exact (checked_judges _ _).congr (judged.trans (by simp))

/-! ## A round -/

/-- The state of the loop: no carried value, and the table of the messages heard. -/
def heardState : Frame I (Handles OracleLabel (Salted Salt Payload))
    (Handles OracleLabel (Salted Salt Payload)) :=
  ⟨fun _ => [], fun _ => [], id⟩

/-- The frame of a round: the claim with the table at the start of the round. -/
abbrev AtRound (I : Interpretation vocabulary) (Salt Payload : OracleLabel → Type) :=
  Entry I Salt Payload × Handles OracleLabel (Salted Salt Payload)

/-- The frame after a round: with the handle and the position. -/
abbrev AfterRound (I : Interpretation vocabulary) (Salt Payload : OracleLabel → Type) :=
  (AtRound I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload

variable (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))

/-- **The part of a round**: a message, and a position. -/
def roundPart : Part I (Heard Plain OracleLabel (Salted Salt Payload)) (AtRound I Salt Payload)
    (Entry I Salt Payload × Entry I Salt Payload) (AfterRound I Salt Payload) :=
  (valuePart fun frame => (payloadsHeard Plain Salt payloads).hearing frame.2
      (nodeHearing read handleNode)).seq (fun frame heard => (frame, heard)) <|
    valuePart fun frame => (payloadsHeard Plain Salt payloads).hearing frame.2.2
      (nodeHearing read positionNode)

/-- The frame that a round leaves. -/
abbrev roundNext (frame : AtRound I Salt Payload)
    (heard : Entry I Salt Payload × Entry I Salt Payload) : AfterRound I Salt Payload :=
  ((frame, heard.1), heard.2)

/-- The fields of a round: the handle and the position. -/
abbrev roundFields (_ : AtRound I Salt Payload)
    (heard : Entry I Salt Payload × Entry I Salt Payload) : List (Val I.carrier) :=
  [heard.1.1] ++ [heard.2.1]

/-- The claim of the next round: the table that the round leaves. -/
abbrev roundKeep (after : AfterRound I Salt Payload) : AtRound I Salt Payload :=
  (after.1.1.1, after.2.2)

/-- **The steps of the loop's body follow the round's part**, at every site and frame. -/
theorem round_follows (site : Site I (Heard Plain OracleLabel (Name OracleLabel))
      (Heard Plain OracleLabel (Salted Salt Payload)) (Handles OracleLabel (Salted Salt Payload)))
    (reads : site.read = read) (keeps : site.keeping = payloadsHeard Plain Salt payloads)
    (frame : AtRound I Salt Payload) :
    FollowsAt site (start.carried heardState) (start.carried heardState).with.with
      [.hearHandle layer.key ⟨[], []⟩, .draw position]
      [.hearHandle layer.key ⟨[], []⟩, .given position]
      (roundPart payloads read) roundNext roundFields frame := by
  subst reads
  have part : roundPart payloads site.read = (valuePart fun frame => site.keeping.hearing frame.2
      (nodeHearing site.read handleNode)).seq (fun frame heard => (frame, heard))
        (valuePart fun frame => site.keeping.hearing frame.2.2
          (nodeHearing site.read positionNode)) := by
    rw [keeps]; rfl
  rw [part]
  exact FollowsAt.seq (others := [.draw position]) (readers := [.given position])
    (after := fun (frame : AtRound I Salt Payload × Entry I Salt Payload)
      (rest : Entry I Salt Payload) => (frame, rest)) (more := fun _ rest => [rest.1])
    (FollowsAt.hearHandle site (start.carried heardState) layer.key ⟨[], []⟩ handleNode
      (handle_at _ _ _) _)
    fun _ _ _ => FollowsAt.draw site (start.carried heardState).with position positionNode
      (position_at _ _ _) _

/-! ## What the loop keeps -/

/-- What a round heard: a salt, a payload and a position. -/
abbrev Heards (Salt Payload : OracleLabel → Type) :=
  List (Salt layerLabel × Payload layerLabel × Fin length)

/-- The table of rounds heard. -/
def tableOf (heard : Heards Salt Payload) : Handles OracleLabel (Salted Salt Payload) :=
  heard.map fun one => ⟨layerLabel, one.1, one.2.1⟩

variable (I) in
/-- The items on the wire of rounds heard after a table of `held` messages: each names its own
message, by its place. -/
def itemsOf (held : Nat) (heard : Heards Salt Payload) : List (Val I.carrier) :=
  heard.mapIdx fun index one => item (held + index) one.2.2

/-- The invariant of the loop: the table is the one at the start with a message a round, and the
items are the rounds' handles and positions. -/
def RoundsHeard (first : Handles OracleLabel (Salted Salt Payload)) (turn : Nat)
    (table : Handles OracleLabel (Salted Salt Payload)) (items : List (Val I.carrier)) : Prop :=
  ∃ heard : Heards Salt Payload, heard.length = turn ∧ table = first ++ tableOf heard ∧
    items = itemsOf I first.length heard

/-- A round adds its message and its item. -/
theorem round_keeps (handles : HearsHandles read)
    (first : Handles OracleLabel (Salted Salt Payload)) (turn : Nat) (claim : Entry I Salt Payload)
    (table : Handles OracleLabel (Salted Salt Payload)) (items : List (Val I.carrier))
    (holds : RoundsHeard first turn table items)
    {path : Path (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf vocabulary)
      (CoinOf I)}
    {transcript : Entry I Salt Payload × Entry I Salt Payload}
    (reached : ((roundPart payloads read).hearing (claim, table)).advance path =
      some (.done transcript)) :
    ∃ after, roundKeep (roundNext (claim, table) transcript) = (claim, after) ∧
      RoundsHeard first (turn + 1) after
        (items ++ [.tuple (roundFields (claim, table) transcript)]) := by
  have ends : Hearing.InStep (fun heard other => heard = other ∧ ∃ salt payload,
        ∃ place : Fin length,
          heard = ((.handle layer.key [] [] table.length, table ++ [⟨layerLabel, salt, payload⟩]),
            (.nat place.val, table ++ [⟨layerLabel, salt, payload⟩])))
      ((roundPart payloads read).hearing (claim, table))
      ((roundPart payloads read).hearing (claim, table)) := by
    refine (handle_heard handles payloads layerLabel handleNode rfl rfl table).bind ?_
    rintro _ _ ⟨rfl, salt, payload, rfl⟩
    refine (coin_drawn read (payloadsHeard Plain Salt payloads) positionNode rfl _).map ?_
    rintro _ _ ⟨rfl, place, rfl⟩
    exact ⟨rfl, salt, payload, place, rfl⟩
  obtain ⟨_, _, rfl, salt, payload, place, rfl⟩ := ends.endAt _ reached
  obtain ⟨heard, counted, rfl, rfl⟩ := holds
  refine ⟨_, rfl, heard ++ [(salt, payload, place)], by simp [counted], ?_, ?_⟩
  · simp [tableOf]
  · simp [itemsOf, item, tableOf]

/-- Every item of the rounds heard is kept: its handle names its own round's message. -/
theorem rounds_kept (first : Handles OracleLabel (Salted Salt Payload))
    (heard : Heards Salt Payload) :
    ∀ value ∈ itemsOf I first.length heard, Kept I (first ++ tableOf heard) value := by
  intro value among
  obtain ⟨index, inside, rfl⟩ := List.mem_mapIdx.mp among
  exact ⟨_, heard[index].2.1, _, rfl, heard[index].1, by simp [tableOf, inside]⟩

/-- Every item of the rounds heard is zero at the sum of its position and the last exactly where
every round's own message is. -/
theorem rounds_zero (first : Handles OracleLabel (Salted Salt Payload))
    (heard : Heards Salt Payload) (shift : Fin length) :
    (∀ value ∈ itemsOf I first.length heard,
        ZeroAt payloads (first ++ tableOf heard) shift value) ↔
      ∀ one ∈ heard, answerNat (payloads layerLabel one.2.1 (positionAt (one.2.2 + shift))) =
        0 := by
  have held : ∀ (index : Nat) (inside : index < heard.length),
      Handles.Holds (first ++ tableOf heard) layerLabel (first.length + index)
        heard[index].2.1 := fun index inside =>
    ⟨heard[index].1, by simp [tableOf, inside]⟩
  constructor
  · intro all one among
    obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp among
    exact (zeroAt_iff payloads _ shift (held index inside)).mp
      (all _ (List.mem_mapIdx.mpr ⟨index, inside, rfl⟩))
  · intro all value among
    obtain ⟨index, inside, rfl⟩ := List.mem_mapIdx.mp among
    exact (zeroAt_iff payloads _ shift (held index inside)).mpr
      (all _ (List.getElem_mem inside))

/-! ## The description -/

/-- What the check says of a sequence and a position at a table: every item is zero. -/
def AllZero (sequence place : Val I.carrier) (table : Handles OracleLabel (Salted Salt Payload)) :
    Prop :=
  ∃ items shift, sequence = .sequence (Array.mk items) ∧
    place = .nat (Fin.val (n := length) shift) ∧
    ∀ value ∈ items, ZeroAt payloads table shift value

theorem allZero_iff (items : List (Val I.carrier)) (shift : Fin length)
    (table : Handles OracleLabel (Salted Salt Payload)) :
    AllZero payloads (.sequence items.toArray) (.nat shift.val) table ↔
      ∀ value ∈ items, ZeroAt payloads table shift value := by
  refine ⟨?_, fun all => ⟨items, shift, rfl, rfl, all⟩⟩
  rintro ⟨items', shift', sequences, places, all⟩
  cases sequences
  obtain rfl : shift = shift' := Fin.ext (Val.nat.inj places)
  exact all

/-- The frame after the loop: the claim, the table that the loop leaves, and the sequence. -/
abbrev AfterLoop (I : Interpretation vocabulary) (Salt Payload : OracleLabel → Type) :=
  AtRound I Salt Payload × Val I.carrier

/-- The part of the loop. -/
abbrev layersPart (count : Nat) : Part I (Heard Plain OracleLabel (Salted Salt Payload))
    (Entry I Salt Payload) (Rounds (Entry I Salt Payload × Entry I Salt Payload) count)
    (AfterLoop I Salt Payload) :=
  loopPart (fun _ => roundPart payloads read) (fun _ => roundNext) (fun _ => roundFields)
    roundKeep Prod.snd count

/-- The frame that the loop leaves. -/
abbrev layersNext (count : Nat) :=
  loopNext (I := I) (fun _ => roundNext (Salt := Salt) (Payload := Payload))
    (fun _ => roundFields) roundKeep Prod.snd count

/-- What follows the loop: the last position, the check of every layer, the empty tuple. -/
def lastPart : Part I (Heard Plain OracleLabel (Salted Salt Payload)) (AfterLoop I Salt Payload)
    (Entry I Salt Payload × Unit × Entry I Salt Payload)
    ((AfterLoop I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload) :=
  (valuePart fun frame => (payloadsHeard Plain Salt payloads).hearing frame.1.2
      (nodeHearing read positionNode)).seq (fun frame heard => (frame, heard)) <|
    (checkPart fun frame => AllZero payloads frame.1.2 frame.2.1 frame.2.2).seq
      (fun frame _ => frame) <|
    valuePart fun frame => givenHearing (some (.tuple [], frame.2.2))

/-- **The part of the description**: the rounds, the last position, the check, the empty
tuple. -/
def layeredPart (count : Nat) : Part I (Heard Plain OracleLabel (Salted Salt Payload))
    (Entry I Salt Payload)
    (Rounds (Entry I Salt Payload × Entry I Salt Payload) count ×
      Entry I Salt Payload × Unit × Entry I Salt Payload)
    ((AfterLoop I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload) :=
  (layersPart payloads read count).seq (layersNext count) (lastPart payloads read)

/-- The frame that the description leaves. -/
abbrev layeredNext (count : Nat) (claim : Entry I Salt Payload)
    (heard : Rounds (Entry I Salt Payload × Entry I Salt Payload) count ×
      Entry I Salt Payload × Unit × Entry I Salt Payload) :
    (AfterLoop I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload :=
  ((layersNext count claim heard.1, heard.2.1), heard.2.2.2)

/-- The fields of the description: the sequence, and the last position. -/
abbrev layeredFields (count : Nat) (claim : Entry I Salt Payload)
    (heard : Rounds (Entry I Salt Payload × Entry I Salt Payload) count ×
      Entry I Salt Payload × Unit × Entry I Salt Payload) : List (Val I.carrier) :=
  [(layersNext count claim heard.1).2] ++ ([heard.2.1.1] ++ ([] ++ []))

/-- The view of the public verifier. -/
def layeredView : View := ⟨[unit, unit], .mk [
  .loop (.parameter 0) [] [] (.mk [.hearHandle layer.key ⟨[], []⟩, .draw position] []),
  .draw position, .check 0 [.parameter 0] [1, 0], .shared (.compute unit (.tuple []))] [0, 0]⟩

/-- The view of no role. -/
def layeredDecision : View := ⟨[unit], .mk [
  .loop (.parameter 0) [] [] (.mk [.hearHandle layer.key ⟨[], []⟩, .given position] []),
  .given position, .check 0 [.parameter 0] [1, 0], .shared (.compute unit (.tuple []))] [0]⟩

theorem layered_view : layered.view [1] = .ok layeredView := by rfl
theorem layered_decided : layered.view [] = .ok layeredDecision := by rfl

/-- **At every end of the loop** the table has a message a round after the ones before, and the
sequence is the rounds' handles and positions. -/
theorem layers_end (handles : HearsHandles read) (count : Nat) (claim : Entry I Salt Payload) :
    Hearing.InStep (fun transcript other => transcript = other ∧ ∃ last items,
        layersNext count claim transcript = ((claim, last), .sequence items.toArray) ∧
          RoundsHeard claim.2 count last items)
      ((layersPart payloads read count).hearing claim)
      ((layersPart payloads read count).hearing claim) :=
  loopPart_ends (fun _ => roundPart payloads read) (fun _ => roundNext) (fun _ => roundFields)
    roundKeep count claim (RoundsHeard claim.2)
    (fun turn table items _ _ _ holds reached =>
      round_keeps payloads read handles claim.2 turn claim table items holds reached)
    Prod.snd ⟨[], rfl, (List.append_nil _).symm, rfl⟩

/-- **The loop follows its rounds**, at every count and from any claim and table. -/
theorem layers_follow (count : Nat) (claim : Entry I Salt Payload) :
    FollowsAt (siteAt (Salt := Salt) read payloads layeredLinked [count]) start
      (start.looped heardState) (layeredView.body.steps.take 1) (layeredDecision.body.steps.take 1)
      (layersPart payloads read count) (layersNext count)
      (fun claim transcript => [(layersNext count claim transcript).2]) claim :=
  FollowsAt.loop (siteAt (Salt := Salt) read payloads layeredLinked [count]) start heardState
    (start.carried heardState).with.with (.parameter 0) [] [] _ _ [] [] count
    (fun _ => roundPart payloads read) (fun _ => roundNext) (fun _ => roundFields) roundKeep
    Prod.snd (fun _ _ => True) claim (sized_count count []) (sized_count count [])
    rfl rfl rfl rfl trivial (fun _ _ _ _ => round_follows payloads read _ rfl rfl _)
    fun _ _ _ _ _ _ _ => ⟨_, rfl, rfl, rfl, rfl, trivial⟩

/-- **The steps of the description follow its part**, at every count of rounds and from any
claim and table. The decision after the loop asks the message of every round. -/
theorem layered_follows (handles : HearsHandles read) (count : Nat)
    (claim : Entry I Salt Payload) :
    FollowsAt (siteAt (Salt := Salt) read payloads layeredLinked [count]) start
      (start.looped heardState).with.with layeredView.body.steps layeredDecision.body.steps
      (layeredPart payloads read count) (layeredNext count) (layeredFields count) claim := by
  refine FollowsAt.seq (others := layeredView.body.steps.drop 1)
    (readers := layeredDecision.body.steps.drop 1)
    (after := fun (frame : AfterLoop I Salt Payload)
      (rest : Entry I Salt Payload × Unit × Entry I Salt Payload) => ((frame, rest.1), rest.2.2))
    (more := fun _ rest => [rest.1.1] ++ ([] ++ []))
    (layers_follow payloads read count claim)
    fun path transcript reached => ?_
  obtain ⟨_, _, rfl, last, items, ended, heard, counted, rfl, rfl⟩ :=
    (layers_end payloads read handles count claim).endAt _ reached
  rw [ended]
  refine FollowsAt.seq (others := layeredView.body.steps.drop 2)
    (readers := layeredDecision.body.steps.drop 2)
    (after := fun (frame : AfterLoop I Salt Payload × Entry I Salt Payload)
      (rest : Unit × Entry I Salt Payload) => (frame, rest.2))
    (more := fun _ _ => [] ++ [])
    (FollowsAt.draw (siteAt (Salt := Salt) read payloads layeredLinked [count])
      (start.looped heardState) position positionNode (position_at _ _ _) _) fun _ drawn at_ => ?_
  obtain ⟨_, _, rfl, shift, rfl⟩ := (coin_drawn read (payloadsHeard Plain Salt payloads)
    positionNode rfl _).endAt _ at_
  refine FollowsAt.seq
    (after := fun (frame : AfterLoop I Salt Payload × Entry I Salt Payload)
      (rest : Entry I Salt Payload) => (frame, rest)) (more := fun _ _ => [])
    (FollowsAt.check (siteAt (Salt := Salt) read payloads layeredLinked [count])
      (start.looped heardState).with 0 [.parameter 0] [1, 0] [1, 0]
      (fun frame => AllZero payloads frame.1.2 frame.2.1 frame.2.2) _ ?_) fun _ _ _ => ?_
  · have judged := (zeros_judges (Plain := Plain) payloads count (itemsOf I claim.2.length heard)
      shift _ (by simp [itemsOf, counted]) (rounds_kept claim.2 heard)).congr
        (allZero_iff payloads _ shift _).symm
    have called := callMeaning_at (benchOf I layeredLinked [count]).environment count
      [.nat shift.val, .sequence (itemsOf I claim.2.length heard).toArray, claim.1]
      (meaning I zerosR) rfl [1, 0] _ rfl
    rw [← called] at judged
    exact judged
  · exact FollowsAt.shared (siteAt (Salt := Salt) read payloads layeredLinked [count])
      (start.looped heardState).with (.compute unit (.tuple [])) (.compute unit (.tuple []))
      (fun _ => some (.tuple [])) _ rfl rfl

/-! ## At the root -/

/-- The part of the description accepts, at the frame that it leaves, where the check of its last
frame holds. -/
theorem layeredPart_accepts (count : Nat) (claim : Entry I Salt Payload)
    (heard : Rounds (Entry I Salt Payload × Entry I Salt Payload) count ×
      Entry I Salt Payload × Unit × Entry I Salt Payload) :
    (layeredPart payloads read count).accepts claim heard (layeredNext count claim heard) ↔
      (layersPart payloads read count).accepts claim heard.1 (layersNext count claim heard.1) ∧
        AllZero payloads (layersNext count claim heard.1).2 heard.2.1.1 heard.2.1.2 := by
  simp [layeredPart, lastPart, Interaction.seq, valuePart, checkPart]

/-- The rounds of the loop accept every transcript: they decide nothing. -/
theorem layersPart_accepts (claim : Entry I Salt Payload) (count : Nat)
    (transcript : Rounds (Entry I Salt Payload × Entry I Salt Payload) count) :
    (layersPart payloads read count).accepts claim transcript
      (layersNext count claim transcript) := by
  have all : ∀ (left turn : Nat) (frame : AtRound I Salt Payload)
      (transcript : Rounds (Entry I Salt Payload × Entry I Salt Payload) left),
      (Interaction.iterate (fun _ => (roundPart (Salt := Salt) payloads read).observed roundNext
        roundKeep) (loopOutput (fun _ => roundNext) roundKeep) left turn).accepts frame transcript
          (Interaction.iterateOutput (loopOutput (fun _ => roundNext) roundKeep) left turn frame
            transcript) := by
    intro left
    induction left with
    | zero => intro turn frame transcript; rfl
    | succ left ih =>
      intro turn frame transcript
      refine ⟨⟨?_, rfl⟩, ih _ _ _⟩
      simp [roundPart, Interaction.seq, valuePart]
  exact ⟨_, all count 0 _ transcript, rfl⟩

/-- The root of the description at the payloads heard, from any claim and table. -/
theorem layered_root (handles : HearsHandles read) (count : Nat) (claim : Entry I Salt Payload) :
    Hearing.InStep (fun packet transcript =>
        packet = (.tuple [.tuple (layeredFields count claim transcript),
          (layeredNext count claim transcript).2.1,
          .tuple [(layeredNext count claim transcript).2.1]],
            (layeredNext count claim transcript).2.2) ∧
        Judges (judgedBy I ((payloadsHeard Plain Salt payloads).answers packet.2)
            (linkedDecision I layeredLinked [count] claim.1 (wireOf packet.1)))
          ((layeredPart payloads read count).accepts claim transcript
            (layeredNext count claim transcript)) (layeredNext count claim transcript).2.1)
      ((layeredExport.detailedAt I read (payloadsHeard Plain Salt payloads) [count]).hearing claim)
      ((layeredPart payloads read count).hearing claim) :=
  FollowsAt.exported (exported := layeredExport) (sizes := [count]) layered_view
    layered_decided rfl (layered_follows (Salt := Salt) payloads read handles count claim) rfl
    rfl rfl rfl (output := fun after => after.2.1) (kept := fun after => [after.2.1])
    (fun _ => rfl) (fun _ => rfl) rfl (gives := fun after => after.2.1) (fun _ => rfl)

/-- **The ideal interaction of the loop of committed rounds**, at every count: at every end that
a path reaches there are a payload and a position a round and a last position, of which the
packet is made; and the ideal decision, which reads the payloads by position in the table of the
whole run, accepts exactly where the message of every round is zero at the sum of the round's
position and the last. -/
theorem layered_ideal (handles : HearsHandles read) (count : Nat) (claim : Val I.carrier)
    {path : Path (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf vocabulary)
      (CoinOf I)}
    {packet : Entry I Salt Payload}
    (reached : (((layeredExport.names I read [count]).ideal Salt payloads).hearing claim).advance
      path = some (.done packet)) :
    ∃ (heard : Heards Salt Payload) (shift : Fin length), heard.length = count ∧
      packet = (.tuple [.tuple [.sequence (itemsOf I 0 heard).toArray, .nat shift.val],
        .tuple [], .tuple [.tuple []]], tableOf heard) ∧
      ∀ output, ((layeredExport.names I read [count]).ideal Salt payloads).accepts claim packet
          output ↔
        (∀ one ∈ heard, answerNat (payloads layerLabel one.2.1 (positionAt (one.2.2 + shift))) =
          0) ∧ output = .tuple [] := by
  rw [Exported.ideal_hearing] at reached
  have root := layered_root (Salt := Salt) payloads read handles count (claim, [])
  have ends : Hearing.InStep (fun transcript other => transcript = other ∧
        ∃ (heard : Heards Salt Payload) (shift : Fin length), heard.length = count ∧
          layersNext count (claim, []) transcript.1 =
            (((claim, []), tableOf heard), .sequence (itemsOf I 0 heard).toArray) ∧
          transcript.2 = ((.nat shift.val, tableOf heard), (), (.tuple [], tableOf heard)))
      ((layeredPart payloads read count).hearing (claim, []))
      ((layeredPart payloads read count).hearing (claim, [])) := by
    refine (layers_end payloads read handles count (claim, [])).bind ?_
    rintro transcript _ ⟨rfl, last, items, ended, heard, counted, rfl, rfl⟩
    have lastEnds : Hearing.InStep (fun later other => later = other ∧ ∃ shift : Fin length,
          later = ((.nat shift.val, tableOf heard), (), (.tuple [], tableOf heard)))
        ((lastPart payloads read).hearing (((claim, []), [] ++ tableOf heard),
          .sequence (itemsOf I 0 heard).toArray))
        ((lastPart payloads read).hearing (((claim, []), [] ++ tableOf heard),
          .sequence (itemsOf I 0 heard).toArray)) := by
      refine (coin_drawn read (payloadsHeard Plain Salt payloads) positionNode rfl _).bind ?_
      rintro _ _ ⟨rfl, shift, rfl⟩
      exact .done ⟨rfl, shift, rfl⟩
    rw [ended]
    refine lastEnds.map ?_
    rintro _ _ ⟨rfl, shift, rfl⟩
    exact ⟨rfl, heard, shift, counted, ended, rfl⟩
  obtain ⟨⟨rounds, later⟩, along, rfl, judged⟩ := root.swap.endAt path reached
  obtain ⟨_, _, rfl, heard, shift, counted, ended, rfl⟩ := ends.endAt _ along
  have ended' : loopNext (I := I) (fun _ => roundNext (Salt := Salt) (Payload := Payload))
    (fun _ => roundFields) roundKeep Prod.snd count (claim, []) rounds = _ := ended
  refine ⟨heard, shift, counted, ?_, fun output => ?_⟩
  · simp only [layeredFields, ended']
    rfl
  · refine (Exported.ideal_accepts Salt read payloads layeredExport [count] claim output _).trans
      ((Exported.detailedAt_accepts (read := read) (exported := layeredExport) (sizes := [count])
        (claim := (claim, [])) judged).trans ?_)
    refine and_congr ?_ (Prod.mk_inj.trans (and_iff_left rfl))
    refine (layeredPart_accepts payloads read count (claim, []) _).trans ?_
    refine (and_iff_right (layersPart_accepts payloads read (claim, []) count rounds)).trans ?_
    rw [ended]
    exact (allZero_iff payloads _ shift _).trans (rounds_zero (I := I) payloads [] heard shift)

end

end DemonstrandumTests.Source.Follows.Layered
