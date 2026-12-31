module

public import DemonstrandumTests.Support.Layers.Laws
public import Demonstrandum.Source.Follows.Messages
public import Demonstrandum.Source.Follows.Ideal
public import DemonstrandumTests.Support.Claims
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Frame

/-!
# A plain value beside a handle

The description `valued` hears an oracle message and then a natural in plain, draws a position,
and asks whether the message is that natural there. The plain value leaves the table of the
messages heard as it was (`plain_heard`), so the check asks the message that the handle names
(`valued_follows`), and the ideal interaction accepts exactly where that message is the natural
that was said, at the position drawn (`valued_ideal`).
-/

namespace DemonstrandumTests.Source.Follows.Valued

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Layers

@[expose] public section

variable {I : Interpretation vocabulary} {Plain : Type} {Salt Payload : OracleLabel → Type}
  (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
  (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

theorem value_admitted : admits vocabulary Core.receive [] [.nat] = true := by decide +kernel

/-- The node at which a natural is heard. -/
def valueNode : Operation I := ⟨Core.receive, [], [.nat], value_admitted, ()⟩

theorem value_at (families : List (List Nat → GroundTy)) (naturals indices : List Nat) :
    nodeAt (I := I) families naturals indices Core.receive.key ⟨[], [.nat]⟩ = some valueNode := by
  have typed : Ty.eval naturals families indices .nat = .nat := rfl
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind,
    show vocabulary.operationInScope? Core.receive.key = some Core.receive from rfl]
  rw [dite_eq_left_of_eq_true (eq_true value_admitted)]
  rfl

/-- The check in hand. -/
def equalsR : Resolved := .mk equals 0 [] [] [] []

/-- The check asks the message at the position and compares the answer with the value. -/
theorem equals_meaning (name : El I.carrier handleType) (value : Nat) (place : Fin length) :
    meaning I equalsR [] [encode I.carrier handleType name, .nat value, .nat place.val] =
      perform (queryNode name place) >>= fun answer =>
        pure (.bool (decide (answerNat answer = value))) := by
  unfold equalsR
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  have holds : vocabulary.holds equals.vocabulary = true := by decide +kernel
  rw [ite_eq_left_iff.mpr (fun no => absurd (by rw [holds]; rfl) no)]
  simp only [equals, evalBody_mk, evalStatements_cons, evalStatement_op]
  unfold evalOperation
  simp only [DemonstrandumTests.Layers.query, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mapM_nil, valuesAt, List.getElem?_cons_succ, List.getElem?_cons_zero,
    inScope, Quod.Datum.Bytes.ok_bind, List.map_nil, pure_bind, query_built]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  refine congrArg (perform (queryNode name place) >>= ·) (funext fun answer => ?_)
  have encoded : encode I.carrier (queryNode name place).reply answer =
      .nat (answerNat answer) := rfl
  simp only [encoded, evalStatement_compute, evalExpression, valuesAt, List.getElem?_cons_succ,
    List.getElem?_cons_zero, inScope, Quod.Datum.Bytes.ok_bind, List.mapM_nil]
  rw [show (do
      let sizes ← pure []
      I.apply Core.dataEq.key ⟨sizes, List.map (Ty.family [] [] []) [Ty.nat]⟩
        [Val.nat (answerNat answer), Val.nat value] : Except Ending (Val I.carrier)) =
      .ok (.bool (decide (answerNat answer = value))) from equal_law I (answerNat answer) value]
  simp only [orEnd, pure_bind, evalStatements_nil, inScope, List.getElem?_cons_zero]

/-- What the check says of a handle, a value and a position at a table: the message there is the
value at the position. -/
def Is (handle value place : Val I.carrier) (table : Handles OracleLabel (Salted Salt Payload)) :
    Prop :=
  ∃ (name said : Nat) (payload : Payload layerLabel) (position : Fin length),
    handle = .handle layer.key [] [] name ∧ value = .nat said ∧ place = .nat position.val ∧
      Handles.Holds table layerLabel name payload ∧
      answerNat (payloads layerLabel payload (positionAt position)) = said

theorem is_iff {name : Nat} {payload : Payload layerLabel} (said : Nat) (position : Fin length)
    {table : Handles OracleLabel (Salted Salt Payload)}
    (holds : Handles.Holds table layerLabel name payload) :
    Is payloads (.handle layer.key [] [] name) (.nat said) (.nat position.val) table ↔
      answerNat (payloads layerLabel payload (positionAt position)) = said := by
  refine ⟨?_, fun same => ⟨name, said, payload, position, rfl, rfl, rfl, holds, same⟩⟩
  rintro ⟨name', said', payload', position', handles, values, places, holds', same⟩
  cases handles
  cases values
  obtain rfl : position = position' := Fin.ext (Val.nat.inj places)
  obtain rfl := holds.unique holds'
  exact same

/-- **The check judges the message that its handle names against the value said.** -/
theorem equals_judges (name said : Nat) (payload : Payload layerLabel) (place : Fin length)
    (table : Handles OracleLabel (Salted Salt Payload))
    (holds : Handles.Holds table layerLabel name payload) :
    Judges (judgedBy I ((payloadsHeard Plain Salt payloads).answers table)
        (meaning I equalsR [] [.handle layer.key [] [] name, .nat said, .nat place.val] >>=
          checked))
      (Is payloads (.handle layer.key [] [] name) (.nat said) (.nat place.val) table) () := by
  rw [show meaning I equalsR [] [.handle layer.key [] [] name, .nat said, .nat place.val] = _ from
    equals_meaning ⟨name⟩ said place, bind_assoc]
  simp only [pure_bind]
  rw [judgedBy_queryNode (known := (payloadsHeard Plain Salt payloads).answers table) ⟨name⟩ place
    (holds.answers payloads (positionAt place))
    fun answer => checked (.bool (decide (answerNat answer = said)))]
  exact (checked_judges _ _).congr
    (decide_eq_true_iff.trans (is_iff payloads said place holds).symm)

/-- The view of the public verifier. -/
def valuedView : View := ⟨[unit, unit], .mk
  [.hearHandle layer.key ⟨[], []⟩, .hear .nat, .draw position, .check 0 [] [2, 1, 0],
    .shared (.compute unit (.tuple []))] [0, 0]⟩

/-- The view of no role. -/
def valuedDecision : View := ⟨[unit], .mk
  [.hearHandle layer.key ⟨[], []⟩, .hear .nat, .given position, .check 0 [] [2, 1, 0],
    .shared (.compute unit (.tuple []))] [0]⟩

theorem valued_view : valued.view [1] = .ok valuedView := by rfl
theorem valued_decided : valued.view [] = .ok valuedDecision := by rfl

/-- What the description hears: the message, the natural, the position, and the empty tuple. -/
abbrev ValuedHeard (I : Interpretation vocabulary) (Salt Payload : OracleLabel → Type) :=
  Entry I Salt Payload × Entry I Salt Payload × Entry I Salt Payload × Unit ×
    Entry I Salt Payload

/-- The frame that the description leaves. -/
abbrev AfterValued (I : Interpretation vocabulary) (Salt Payload : OracleLabel → Type) :=
  (((Entry I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload) ×
    Entry I Salt Payload) × Entry I Salt Payload

/-- **The part of the description.** -/
def valuedPart : Part I (Heard Plain OracleLabel (Salted Salt Payload)) (Entry I Salt Payload)
    (ValuedHeard I Salt Payload) (AfterValued I Salt Payload) :=
  (valuePart fun claim => (payloadsHeard Plain Salt payloads).hearing claim.2
      (nodeHearing read handleNode)).seq (fun claim heard => (claim, heard)) <|
    (valuePart fun frame => (payloadsHeard Plain Salt payloads).hearing frame.2.2
      (nodeHearing read valueNode)).seq (fun frame heard => (frame, heard)) <|
    (valuePart fun frame => (payloadsHeard Plain Salt payloads).hearing frame.2.2
      (nodeHearing read positionNode)).seq (fun frame heard => (frame, heard)) <|
    (checkPart fun frame => Is payloads frame.1.1.2.1 frame.1.2.1 frame.2.1 frame.2.2).seq
      (fun frame _ => frame) <|
    valuePart fun frame => givenHearing (some (.tuple [], frame.2.2))

/-- The frame after the description at what it heard. -/
abbrev valuedNext (claim : Entry I Salt Payload) (heard : ValuedHeard I Salt Payload) :
    AfterValued I Salt Payload :=
  ((((claim, heard.1), heard.2.1), heard.2.2.1), heard.2.2.2.2)

/-- The type of a natural is no handle's. -/
theorem nat_other (label : OracleLabel) :
    (valueNode (I := I)).reply ≠ handleOf label := fun same => by cases same

/-- **The steps of the description follow its part**, from any claim and table: the message is
heard, the natural leaves the table as it was, and the check asks the message at its handle. -/
theorem valued_follows (handles : HearsHandles read) (plain : HearsPlain read)
    (claim : Entry I Salt Payload) :
    FollowsAt (siteAt (Salt := Salt) read payloads valuedLinked []) start start.with.with.with.with
      valuedView.body.steps valuedDecision.body.steps (valuedPart read payloads) valuedNext
      (fun _ heard => [heard.1.1] ++ ([heard.2.1.1] ++ ([heard.2.2.1.1] ++ ([] ++ []))))
      claim := by
  refine FollowsAt.seq (others := valuedView.body.steps.drop 1)
    (readers := valuedDecision.body.steps.drop 1)
    (after := fun (frame : Entry I Salt Payload × Entry I Salt Payload)
      (rest : Entry I Salt Payload × Entry I Salt Payload × Unit × Entry I Salt Payload) =>
        (((frame, rest.1), rest.2.1), rest.2.2.2))
    (more := fun _ rest => [rest.1.1] ++ ([rest.2.1.1] ++ ([] ++ [])))
    (FollowsAt.hearHandle (siteAt (Salt := Salt) read payloads valuedLinked []) start layer.key
      ⟨[], []⟩ handleNode (handle_at _ _ _) _) fun _ message heard => ?_
  obtain ⟨_, _, rfl, salt, payload, rfl⟩ := (handle_heard handles payloads layerLabel handleNode rfl
    rfl claim.2).endAt _ heard
  refine FollowsAt.seq (others := valuedView.body.steps.drop 2)
    (readers := valuedDecision.body.steps.drop 2)
    (after := fun (frame : (Entry I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload)
      (rest : Entry I Salt Payload × Unit × Entry I Salt Payload) => ((frame, rest.1), rest.2.2))
    (more := fun _ rest => [rest.1.1] ++ ([] ++ []))
    (FollowsAt.hear (siteAt (Salt := Salt) read payloads valuedLinked []) start.with .nat
      valueNode (value_at _ _ _) _) fun _ said along => ?_
  obtain ⟨_, _, rfl, value, rfl⟩ :=
    (plain_heard plain payloads valueNode nat_other rfl _).endAt _ along
  refine FollowsAt.seq (others := valuedView.body.steps.drop 3)
    (readers := valuedDecision.body.steps.drop 3)
    (after := fun (frame : ((Entry I Salt Payload × Entry I Salt Payload) ×
        Entry I Salt Payload) × Entry I Salt Payload)
      (rest : Unit × Entry I Salt Payload) => (frame, rest.2)) (more := fun _ _ => [] ++ [])
    (FollowsAt.draw (siteAt (Salt := Salt) read payloads valuedLinked []) start.with.with position
      positionNode (position_at _ _ _) _) fun _ drawn at_ => ?_
  obtain ⟨_, _, rfl, place, rfl⟩ := (coin_drawn read (payloadsHeard Plain Salt payloads)
    positionNode rfl _).endAt _ at_
  refine FollowsAt.seq
    (after := fun (frame : ((Entry I Salt Payload × Entry I Salt Payload) ×
        Entry I Salt Payload) × Entry I Salt Payload)
      (rest : Entry I Salt Payload) => (frame, rest)) (more := fun _ _ => [])
    (FollowsAt.check (siteAt (Salt := Salt) read payloads valuedLinked []) start.with.with.with 0
      [] [2, 1, 0] [2, 1, 0]
      (fun frame => Is payloads frame.1.1.2.1 frame.1.2.1 frame.2.1 frame.2.2) _ ?_)
    fun _ _ _ => ?_
  · exact equals_judges payloads claim.2.length value payload place _
      (Handles.holds_last claim.2 layerLabel salt payload)
  · exact FollowsAt.shared (siteAt (Salt := Salt) read payloads valuedLinked [])
      start.with.with.with (.compute unit (.tuple [])) (.compute unit (.tuple []))
      (fun _ => some (.tuple [])) _ rfl rfl

/-- What the description hears from a table that is empty: one message, a natural, a position,
and the table of that message throughout. -/
theorem valuedPart_ends (handles : HearsHandles read) (plain : HearsPlain read)
    (claim : Val I.carrier) :
    Hearing.InStep (fun heard other => heard = other ∧
        ∃ salt payload, ∃ said : Nat, ∃ place : Fin length,
          heard = ((.handle layer.key [] [] 0, [⟨layerLabel, salt, payload⟩]),
            (.nat said, [⟨layerLabel, salt, payload⟩]),
            (.nat place.val, [⟨layerLabel, salt, payload⟩]), (),
            (.tuple [], [⟨layerLabel, salt, payload⟩])))
      ((valuedPart (Salt := Salt) read payloads).hearing (claim, []))
      ((valuedPart (Salt := Salt) read payloads).hearing (claim, [])) := by
  refine (handle_heard handles payloads layerLabel handleNode rfl rfl []).bind ?_
  rintro _ _ ⟨rfl, salt, payload, rfl⟩
  refine Hearing.InStep.map (related := fun heard other => heard = other ∧
    ∃ said : Nat, ∃ place : Fin length, heard = ((.nat said, [⟨layerLabel, salt, payload⟩]),
      (.nat place.val, [⟨layerLabel, salt, payload⟩]), (),
      (.tuple [], [⟨layerLabel, salt, payload⟩]))) ?_ ?_
  · refine (plain_heard plain payloads valueNode nat_other rfl _).bind ?_
    rintro _ _ ⟨rfl, said, rfl⟩
    refine Hearing.InStep.map (related := fun heard other => heard = other ∧
      ∃ place : Fin length, heard = ((.nat place.val, [⟨layerLabel, salt, payload⟩]), (),
        (.tuple [], [⟨layerLabel, salt, payload⟩]))) ?_ ?_
    · refine (coin_drawn read (payloadsHeard Plain Salt payloads) positionNode rfl _).bind ?_
      rintro _ _ ⟨rfl, place, rfl⟩
      exact .done ⟨rfl, place, rfl⟩
    · rintro _ _ ⟨rfl, place, rfl⟩
      exact ⟨rfl, said, place, rfl⟩
  · rintro _ _ ⟨rfl, said, place, rfl⟩
    exact ⟨rfl, salt, payload, said, place, rfl⟩

/-- The part accepts, at the frame that it leaves, where the check holds. -/
theorem valuedPart_accepts (claim : Entry I Salt Payload) (heard : ValuedHeard I Salt Payload) :
    (valuedPart read payloads).accepts claim heard (valuedNext claim heard) ↔
      Is payloads heard.1.1 heard.2.1.1 heard.2.2.1.1 heard.2.2.1.2 := by
  simp [valuedPart, Interaction.seq, valuePart, checkPart]

/-- **The ideal interaction of the description**: at every end that a path reaches, the packet
holds the message at name zero, the natural that was said and the position, and the ideal
decision accepts exactly where the message is that natural at the position. -/
theorem valued_ideal (handles : HearsHandles read) (plain : HearsPlain read)
    (claim : Val I.carrier)
    {path : Path (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf vocabulary)
      (CoinOf I)}
    {packet : Entry I Salt Payload}
    (reached : (((valuedExport.names I read []).ideal Salt payloads).hearing claim).advance path =
      some (.done packet)) :
    ∃ salt payload, ∃ said : Nat, ∃ place : Fin length,
      packet = (.tuple [.tuple [.handle layer.key [] [] 0, .nat said, .nat place.val], .tuple [],
        .tuple [.tuple []]], [⟨layerLabel, salt, payload⟩]) ∧
      ∀ output, ((valuedExport.names I read []).ideal Salt payloads).accepts claim packet output ↔
        answerNat (payloads layerLabel payload (positionAt place)) = said ∧
          output = .tuple [] := by
  rw [Exported.ideal_hearing] at reached
  have root := FollowsAt.exported (exported := valuedExport) (sizes := []) valued_view
    valued_decided rfl (valued_follows (Salt := Salt) read payloads handles plain (claim, [])) rfl
    rfl rfl rfl (output := fun after => after.2.1) (kept := fun after => [after.2.1]) (fun _ => rfl)
    (fun _ => rfl) rfl (gives := fun after => after.2.1) (fun _ => rfl)
  obtain ⟨heard, along, rfl, judged⟩ := root.swap.endAt path reached
  obtain ⟨_, _, rfl, salt, payload, said, place, rfl⟩ :=
    (valuedPart_ends read payloads handles plain claim).endAt _ along
  refine ⟨salt, payload, said, place, rfl, fun output => ?_⟩
  rw [Exported.ideal_accepts, Exported.detailedAt_accepts judged]
  refine (and_congr (valuedPart_accepts read payloads _ _) (Prod.mk_inj.trans
    (and_iff_left rfl))).trans (and_congr_left' ?_)
  exact is_iff payloads said place ⟨salt, rfl⟩

end

end DemonstrandumTests.Source.Follows.Valued
