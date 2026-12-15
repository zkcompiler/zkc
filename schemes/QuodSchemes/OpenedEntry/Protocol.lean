module

public import Demonstrandum.Source.Total
public import QuodSchemes.OpenedEntry.Datum
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Frame

/-!
# An entry opened: the hearing and the decision

The opening, as what the scheme exports, is computed from its description. Its hearing is the
fold of its hearer (`opening_hearing`): a handle of the kind is heard, and then one block of two
coins is drawn, a position and a natural below the size; the transcript is the three. A message
that does not read as a handle of the kind is a rejection.

Its decision is its told check (`opening_decision`), which asks the vector at the position and,
where the claim is false, compares the answer with the natural drawn by the tree unit's
comparison (`accepts_meaning`). Read as deciding, the decision asks one query, of the handle's
name at the position, and accepts exactly where the claim is true or the answer is the natural
drawn (`opening_deciding`).
-/

namespace QuodSchemes.OpenedEntry.Protocol

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- The opening, as the scheme exports it. -/
def openingExport : Exported vocabulary := ⟨openingLinked, by decide +kernel⟩

variable {I : Interpretation vocabulary}

/-! ## The nodes of the hearing -/

/-- The label of the kind's messages. -/
def entriesLabel : OracleLabel := ⟨entries.key, [], []⟩

/-- The ground type of a handle of the kind. -/
def handleType : GroundTy := .handle entries.key [] []

/-- The coin type of a position. -/
def positionCoin : CoinTypeOf vocabulary := ⟨.bounded length, by decide⟩

/-- The coin type of a natural below the size. -/
def targetCoin : CoinTypeOf vocabulary := ⟨.bounded size, by decide⟩

theorem handle_admitted : admits vocabulary (entries.operation .receive) [] [] = true := by
  decide +kernel

theorem position_admitted : admits vocabulary Core.coin [] [.bounded length] = true := by
  decide +kernel

theorem target_admitted : admits vocabulary Core.coin [] [.bounded size] = true := by
  decide +kernel

/-- The node at which the opening hears the handle. -/
def handleNode : Operation I := ⟨entries.operation .receive, [], [], handle_admitted, ()⟩

/-- The node at which the opening draws the position. -/
def positionNode : Operation I := ⟨Core.coin, [], [.bounded length], position_admitted, ()⟩

/-- The node at which the opening draws the natural below the size. -/
def targetNode : Operation I := ⟨Core.coin, [], [.bounded size], target_admitted, ()⟩

theorem handle_at {Message : Type} (read : Reader I Message)
    (families : List (List Nat → GroundTy)) (children : List (ChildHearing I Message)) :
    nodeAt ⟨read, [], families, children⟩ [] (.ofKind entries.key .receive) ⟨[], []⟩ =
      some handleNode := by
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_nil, pure_bind,
    show vocabulary.operationInScope? (.ofKind entries.key .receive) =
      some (entries.operation .receive) by decide +kernel]
  rw [dite_eq_left_of_eq_true (eq_true handle_admitted)]
  rfl

theorem position_at {Message : Type} (read : Reader I Message)
    (families : List (List Nat → GroundTy)) (children : List (ChildHearing I Message)) :
    nodeAt ⟨read, [], families, children⟩ [] Core.coin.key ⟨[], [position]⟩ =
      some positionNode := by
  have typed : Ty.eval [] families [] position = .bounded length := rfl
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind,
    show vocabulary.operationInScope? Core.coin.key = some Core.coin from rfl]
  rw [dite_eq_left_of_eq_true (eq_true position_admitted)]
  rfl

theorem target_at {Message : Type} (read : Reader I Message)
    (families : List (List Nat → GroundTy)) (children : List (ChildHearing I Message)) :
    nodeAt ⟨read, [], families, children⟩ [] Core.coin.key ⟨[], [target]⟩ =
      some targetNode := by
  have typed : Ty.eval [] families [] target = .bounded size := rfl
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind,
    show vocabulary.operationInScope? Core.coin.key = some Core.coin from rfl]
  rw [dite_eq_left_of_eq_true (eq_true target_admitted)]
  rfl

/-! ## The hearing -/

/-- The hearing of the opening at a reader: a handle of the kind is heard, and then a position
and a natural below the size are drawn in one block; the transcript is the three. A message that
does not read as a handle is a rejection. -/
def openingHearing {Message : Type} (read : Reader I Message) :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  .hear fun message =>
    match read handleType message with
    | none => .reject
    | some name => .coin positionCoin fun place => .coin targetCoin fun drawn =>
      .done (.tuple [encode I.carrier handleType name, .nat place.val, .nat drawn.val])

/-- The node of the handle, read as a hearing: a message read as a handle of the kind. -/
theorem hearingAtBy_handleNode {Message α : Type} (read : Reader I Message)
    (after : El I.carrier (handleNode (I := I)).reply →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α) :
    hearingAtBy I read handleNode after = .hear fun message =>
      match read handleType message with
      | none => .reject
      | some value => after value := by
  unfold hearingAtBy
  refine (ite_eq_left
    (rfl : Core.hearsValue (handleNode (I := I)).declaration.key = true)).trans ?_
  congr 1
  funext message
  split
  · rename_i value found
    rw [show read handleType message = some value from found]
  · rename_i found
    rw [show read handleType message = none from found]

/-- **The hearing of the opening** is the closed form, at any reader, whether its claim is given
or not: its hearer reads no claim. -/
theorem opening_hearing {Message : Type} (read : Reader I Message)
    (claim : Option (Val I.carrier)) :
    linkedHearing I read openingLinked [] claim = openingHearing read := by
  simp only [linkedHearing, openingLinked, List.drop_zero]
  rw [show opening.hearer =
    .ok [.hearHandle entries.key ⟨[], []⟩, .draw position, .draw target] from rfl]
  simp only [Hears.hearing, Hears.hearings, Hears.hearingOne, heardAt, handle_at, position_at,
    target_at, Hearing.map_eq_bind, Hearing.bind_assoc, hearingAtBy_bind]
  rw [hearingAtBy_handleNode]
  refine congrArg Hearing.hear (funext fun message => ?_)
  split
  · rfl
  · rcases claim <;> rfl

/-! ## The decision -/

/-- The check in hand. -/
def acceptsR : Resolved := .mk accepts 0 [] [] [] []

/-- **The decision of the opening** is its told check on the three values of its transcript and
the claim: it goes on where the check gives true and rejects where it gives false, and then gives
the empty tuple. -/
theorem opening_decision (claim handleValue place drawn : Val I.carrier) :
    linkedDecision I openingLinked [] claim (.tuple [handleValue, place, drawn]) =
      meaning I acceptsR [] [handleValue, place, drawn, claim] >>= fun outcome =>
        checked outcome >>= fun _ => pure (.tuple []) := by
  let bench : Bench I := ⟨[], ⟨[], meanings I [] [(acceptsR, [])], packageMeanings I [] []⟩, []⟩
  have unfolded : linkedDecision I openingLinked [] claim (.tuple [handleValue, place, drawn]) =
      Local.decidesAll bench [.hearHandle entries.key ⟨[], []⟩, .given position, .given target,
        .check 0 [] [2, 1, 0, 3], .shared (.compute unit (.tuple []))] []
        (.tuple [handleValue, place, drawn]) 0 [claim] >>= fun after =>
          orEnd (inScope after.2[0]?) := rfl
  rw [unfolded]
  simp only [Local.decidesAll, Local.decides, entryAt, actionMeaning, callMeaning, inScope,
    orEnd, List.getElem?_cons_zero, List.getElem?_cons_succ, map_pure, pure_bind, bench,
    meanings_cons, meanings_nil, valuesAt, List.mapM_nil, Quod.Datum.Bytes.ok_bind,
    evalExpression]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  rfl

/-! ## The check -/

/-- The law of the tree unit's comparison as an interpretation applies it: a natural and a value
below the size compare equal exactly where they are the same natural. The installation of the
tree unit gives it. -/
def OpenedLaw (I : Interpretation vocabulary) : Prop :=
  ∀ (answer : Nat) (drawn : Fin size), I.apply QuodLibrary.Tree.opened.key ⟨[size], []⟩
    [.nat answer, .nat drawn.val] = .ok (.bool (decide (answer = drawn.val)))

theorem query_admitted : admits vocabulary (entries.operation .query) [] [] = true := by
  decide +kernel

/-- The node at which the check asks the vector at the position. -/
def queryNode (name : El I.carrier handleType) (place : Fin length) : Operation I :=
  ⟨entries.operation .query, [], [], query_admitted, (name, place, ())⟩

/-- The answer of the check's query, a natural. -/
def replyNat {name : El I.carrier handleType} {place : Fin length}
    (answer : El I.carrier (queryNode name place).reply) : Nat :=
  answer

/-- The arguments of the check's query build its node. -/
theorem query_built (name : El I.carrier handleType) (place : Fin length) :
    Operation.ofValues I (.ofKind entries.key .query) [] []
        [encode I.carrier handleType name, .nat place.val] = .ok (queryNode name place) := by
  unfold Operation.ofValues
  simp only [show vocabulary.operationInScope? (.ofKind entries.key .query) =
    some (entries.operation .query) by decide +kernel]
  rw [dite_eq_left_of_eq_true (eq_true query_admitted)]
  have positioned : decode I.carrier (.bounded length) (.nat place.val) = some place := by
    change (if below : place.val < length then some (⟨place.val, below⟩ : Fin length)
      else none) = _
    rw [dite_eq_left place.isLt]
  have decoded : decodeAll I.carrier [handleType, .bounded length]
      [encode I.carrier handleType name, .nat place.val] = some (name, place, ()) := by
    simp only [decodeAll, decode_encode, positioned]
    rfl
  erw [decoded]
  rfl

/-- **The check** at a Boolean claim, a handle, a position and a natural below the size, where
the interpretation applies the tree unit's comparison as its law: it asks the vector at the
position, and gives that the claim holds or the answer is the natural drawn. -/
theorem accepts_meaning (opened : OpenedLaw I) (claim : Bool) (name : El I.carrier handleType)
    (place : Fin length) (drawn : Fin size) :
    meaning I acceptsR [] [encode I.carrier handleType name, .nat place.val, .nat drawn.val,
        .bool claim] =
      perform (queryNode name place) >>= fun answer =>
        pure (.bool (claim || decide (replyNat answer = drawn.val))) := by
  unfold acceptsR
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  have holds : vocabulary.holds accepts.vocabulary = true := by decide +kernel
  rw [ite_eq_left_iff.mpr (fun no => absurd (by rw [holds]; rfl) no)]
  simp only [accepts, evalBody_mk, evalStatements_cons, evalStatement_op,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold evalOperation
  simp only [List.mapM_nil, valuesAt, List.getElem?_cons_succ, List.getElem?_cons_zero, inScope,
    Quod.Datum.Bytes.ok_bind, List.map_nil, pure_bind]
  rw [query_built]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  refine congrArg (perform (queryNode name place) >>= ·) (funext fun answer => ?_)
  rw [evalStatement_branch_boolean _ _ _ _ _ _ _ _ claim rfl]
  have sizes : List.mapM (sized [] []) [Size.literal size] =
      (Except.ok [size] : Except Ending (List Nat)) := by
    simp [sized_literal]
  have encoded : encode I.carrier (queryNode name place).reply answer = .nat (replyNat answer) :=
    rfl
  cases claim with
  | true =>
    simp only [↓reduceIte, evalArm_succ, evalArm_zero, evalBody_mk, evalStatements_cons,
      evalStatement_compute, evalExpression, orEnd, evalStatements_nil, inScope, pure_bind,
      List.getElem?_cons_zero, Bool.true_or]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, evalArm_zero, evalBody_mk, evalStatements_cons,
      evalStatement_compute, evalExpression, sizes, valuesAt, inScope, List.map_nil,
      Quod.Datum.Bytes.ok_bind, orEnd, encoded, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Bool.false_or]
    rw [opened (replyNat answer) drawn]
    simp only [evalStatements_nil, inScope, orEnd, List.getElem?_cons_zero, pure_bind]

/-- **The decision of the opening, read as deciding**, at a Boolean claim and a transcript of a
handle, a position and a natural below the size, where the interpretation applies the tree
unit's comparison as its law: it asks the vector at the position and accepts exactly where the
claim is true or the answer is the natural drawn. -/
theorem opening_deciding (opened : OpenedLaw I) (claim : Bool) (name : El I.carrier handleType)
    (place : Fin length) (drawn : Fin size) :
    decidingOf I (linkedDecision I openingLinked [] (.bool claim)
        (.tuple [encode I.carrier handleType name, .nat place.val, .nat drawn.val])) =
      decidingAt I (queryNode name place) fun answer =>
        if claim || decide (replyNat answer = drawn.val) then pure (.tuple []) else failure := by
  rw [opening_decision, accepts_meaning opened, bind_assoc]
  simp only [pure_bind]
  change decidingAt I (queryNode name place) (fun answer => decidingOf I _) = _
  congr 1
  funext answer
  show decidingOf I ((pure answer : Process I _) >>= fun reply =>
    checked (.bool (claim || decide (replyNat reply = drawn.val))) >>= fun _ =>
      pure (Val.tuple [])) = _
  rw [pure_bind]
  cases claim || decide (replyNat answer = drawn.val) with
  | true => simp [checked]
  | false => simp [checked, map_eq_bind_pure_comp]

/-! ## The query -/

theorem label_admitted : entriesLabel.admitted vocabulary = true := by decide +kernel

/-- A position in the vector as a position of a query of the kind's label. -/
def positionAt (place : Fin length) : QueryPosition I entriesLabel := ⟨place, label_admitted⟩

/-- An answer of the kind's label, a natural. -/
def answerNat (answer : AnswerOf I entriesLabel) : Nat := answer

/-- The check's query asks the handle's name at the position, at the kind's label. -/
theorem queryNode_query (name : El I.carrier handleType) (place : Fin length) :
    (queryNode name place).query? = some ⟨entriesLabel, name.name, positionAt place⟩ := by
  have positioned : decode I.carrier (entriesLabel.index vocabulary) (.nat place.val) =
      some place := by
    change (if below : place.val < length then some (⟨place.val, below⟩ : Fin length)
      else none) = _
    rw [dite_eq_left place.isLt]
  show OracleQuery.ofValue I entriesLabel label_admitted name.name (.nat place.val) = _
  unfold OracleQuery.ofValue
  rw [positioned]
  rfl

/-- At the check's node, the decision asks the query and goes on at its answer. -/
theorem decidingAt_queryNode {α : Type} (name : El I.carrier handleType) (place : Fin length)
    (after : El I.carrier (queryNode name place).reply → OptionT (OracleComp (Asks I)) α) :
    decidingAt I (queryNode name place) after =
      (OptionT.lift (liftM ((Asks I).query ⟨entriesLabel, name.name, positionAt place⟩))) >>=
        fun answer => after answer := by
  unfold decidingAt
  rw [queryNode_query]
  rfl

end

end QuodSchemes.OpenedEntry.Protocol
