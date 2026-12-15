module

public import Demonstrandum.Source.Total
public import QuodSchemes.OpenedEntry.Datum
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import QuodLibrary.Position.Law
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Frame

/-!
# An entry opened: the hearing and the decision

The opening, as what the scheme exports, is computed from its description. Its hearing is the
fold of its hearer (`opening_hearing`): a handle of the kind is heard, and then one block of three
coins is drawn, two positions and a natural below the size; the transcript is the four. A message
that does not read as a handle of the kind is a rejection.

Its decision is its told check (`opening_decision`), which computes the position asked as the sum
of the two positions at the length by the position unit's function, asks the vector there, and
accepts where the tree unit's comparison says the answer is the natural drawn, or else where the
claim is true and the answer is zero (`accepts_meaning`). The three functions are read through
their laws at the interpretation (`CheckLaw`). Read as deciding, the decision asks one query, of
the handle's name at the sum of the positions, and accepts exactly where the answer is the
natural drawn or the claim is true and the answer is zero (`opening_deciding`).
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

theorem handle_at (families : List (List Nat → GroundTy)) (naturals : List Nat) :
    nodeAt (I := I) families naturals [] (.ofKind entries.key .receive) ⟨[], []⟩ =
      some handleNode := by
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_nil, pure_bind,
    show vocabulary.operationInScope? (.ofKind entries.key .receive) =
      some (entries.operation .receive) by decide +kernel]
  rw [dite_eq_left_of_eq_true (eq_true handle_admitted)]
  rfl

theorem position_at (families : List (List Nat → GroundTy)) (naturals : List Nat) :
    nodeAt (I := I) families naturals [] Core.coin.key ⟨[], [position]⟩ =
      some positionNode := by
  have typed : Ty.eval naturals families [] position = .bounded length := rfl
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind,
    show vocabulary.operationInScope? Core.coin.key = some Core.coin from rfl]
  rw [dite_eq_left_of_eq_true (eq_true position_admitted)]
  rfl

theorem target_at (families : List (List Nat → GroundTy)) (naturals : List Nat) :
    nodeAt (I := I) families naturals [] Core.coin.key ⟨[], [target]⟩ =
      some targetNode := by
  have typed : Ty.eval naturals families [] target = .bounded size := rfl
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind,
    show vocabulary.operationInScope? Core.coin.key = some Core.coin from rfl]
  rw [dite_eq_left_of_eq_true (eq_true target_admitted)]
  rfl

/-! ## The hearing -/

/-- The hearing of the opening at a reader: a handle of the kind is heard, and then two positions
and a natural below the size are drawn in one block; the transcript is the four. A message that
does not read as a handle is a rejection. -/
def openingHearing {Message : Type} (read : Reader I Message) :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  .hear fun message =>
    match read handleType message with
    | none => .reject
    | some name => .coin positionCoin fun first => .coin positionCoin fun second =>
      .coin targetCoin fun drawn =>
        .done (.tuple [encode I.carrier handleType name, .nat first.val, .nat second.val,
          .nat drawn.val])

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

/-- The view of the opening's public verifier: it hears the handle and draws the three coins;
the told check is the decision's, and the output is the empty tuple. -/
theorem opening_view : opening.view [1] = .ok ⟨[unit, .bool], .mk
    [.hearHandle entries.key ⟨[], []⟩, .draw position, .draw position, .draw target,
      .check 0 [] [3, 2, 1, 0, 5], .shared (.compute unit (.tuple []))] [0, 0]⟩ :=
  rfl

/-- **The hearing of the opening** is the closed form, at any reader and any claim: its public
verifier computes nothing of the claim as it hears. -/
theorem opening_hearing {Message : Type} (read : Reader I Message) (claim : Val I.carrier) :
    publicHearing I read openingLinked [] claim = openingHearing read := by
  unfold publicHearing groupHearing
  rw [show openingLinked.source.signature.verifiers = [1] from rfl,
    show openingLinked.source.signature.roles.length = 2 from rfl]
  simp only [openingLinked, ResolvedDescription.run, opening_view]
  rw [ite_eq_left (Nat.zero_le _), ite_eq_left (by rfl)]
  simp only [View.run, LocalBlock.steps, LocalBlock.results, Local.runs, Local.run,
    LocalPlace.operation, LocalPlace.action, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, hearing_node, handle_at, position_at, target_at]
  rw [hearingAtBy_handleNode]
  refine congrArg Hearing.hear (funext fun message => ?_)
  beta_reduce
  cases read handleType message <;> rfl

/-! ## The decision -/

/-- The check in hand. -/
def acceptsR : Resolved := .mk accepts 0 [] [] [] []

/-- **The decision of the opening** is its told check on the four values of its transcript and
the claim: it goes on where the check gives true and rejects where it gives false, and then gives
the empty tuple. -/
theorem opening_decision (claim handleValue first second drawn : Val I.carrier) :
    linkedDecision I openingLinked [] claim (.tuple [handleValue, first, second, drawn]) =
      meaning I acceptsR [] [handleValue, first, second, drawn, claim] >>= fun outcome =>
        checked outcome >>= fun _ => pure (.tuple []) := by
  let bench : Bench I := ⟨[], ⟨[], meanings I [] [(acceptsR, [])], packageMeanings I [] []⟩, []⟩
  have unfolded : linkedDecision I openingLinked [] claim
      (.tuple [handleValue, first, second, drawn]) =
      Local.decidesAll bench [.hearHandle entries.key ⟨[], []⟩, .given position, .given position,
        .given target, .check 0 [] [3, 2, 1, 0, 4], .shared (.compute unit (.tuple []))] []
        (.tuple [handleValue, first, second, drawn]) 0 [claim] >>= fun after =>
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

/-- The law of the tree unit's test of a position below two to a depth, at the depth zero, as an
interpretation applies it: a natural is below one exactly where it is zero. The installation of
the tree unit gives it. -/
def ZeroLaw (I : Interpretation vocabulary) : Prop :=
  ∀ answer : Nat, I.apply QuodLibrary.Tree.inside.key ⟨[], []⟩ [.nat answer, .nat 0] =
    .ok (.bool (decide (answer = 0)))

/-- **The laws that the check reads**: the tree unit's comparison and its test of zero, and the
position unit's sum. -/
structure CheckLaw (I : Interpretation vocabulary) : Prop where
  opened : OpenedLaw I
  zero : ZeroLaw I
  position : QuodLibrary.Position.PositionLaw I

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

/-- What the check accepts at the answer, the natural drawn and the claim: the answer is the
natural drawn, or the claim is true and the answer is zero. -/
def passes (answer : Nat) (drawn : Fin size) (claim : Bool) : Bool :=
  decide (answer = drawn.val) || (claim && decide (answer = 0))

/-- **The check** at a Boolean claim, a handle, two positions and a natural below the size, where
the interpretation applies the three functions as their laws: it asks the vector at the sum of
the positions, and gives whether the answer passes. -/
theorem accepts_meaning (laws : CheckLaw I) (claim : Bool) (name : El I.carrier handleType)
    (first second : Fin length) (drawn : Fin size) :
    meaning I acceptsR [] [encode I.carrier handleType name, .nat first.val, .nat second.val,
        .nat drawn.val, .bool claim] =
      perform (queryNode name (first + second)) >>= fun answer =>
        pure (.bool (passes (replyNat answer) drawn claim)) := by
  unfold acceptsR
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  have holds : vocabulary.holds accepts.vocabulary = true := by decide +kernel
  rw [ite_eq_left_iff.mpr (fun no => absurd (by rw [holds]; rfl) no)]
  have lengths : List.mapM (sized [] []) [Size.literal length] =
      (Except.ok [length] : Except Ending (List Nat)) := by
    simp [sized_literal]
  have sizes : List.mapM (sized [] []) [Size.literal size] =
      (Except.ok [size] : Except Ending (List Nat)) := by
    simp [sized_literal]
  simp only [accepts, evalBody_mk, evalStatements_cons, evalStatement_compute, evalExpression,
    lengths, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, valuesAt,
    List.getElem?_cons_succ, List.getElem?_cons_zero, inScope, List.map_nil,
    Quod.Datum.Bytes.ok_bind]
  rw [laws.position length first second]
  simp only [orEnd, pure_bind, evalStatement_op]
  unfold evalOperation
  simp only [List.mapM_nil, valuesAt, List.getElem?_cons_succ, List.getElem?_cons_zero, inScope,
    Quod.Datum.Bytes.ok_bind, List.map_nil, pure_bind]
  rw [show ((first.val + second.val) % length) = (first + second).val from rfl, query_built]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  refine congrArg (perform (queryNode name (first + second)) >>= ·) (funext fun answer => ?_)
  have encoded : encode I.carrier (queryNode name (first + second)).reply answer =
      .nat (replyNat answer) := rfl
  simp only [sizes, Quod.Datum.Bytes.ok_bind, encoded]
  rw [laws.opened (replyNat answer) drawn]
  simp only [pure_bind]
  rw [evalStatement_branch_boolean _ _ _ _ _ _ _ _ (decide (replyNat answer = drawn.val)) rfl]
  by_cases guessed : replyNat answer = drawn.val
  · simp only [guessed, decide_true, ↓reduceIte, evalArm_succ, evalArm_zero, evalBody_mk,
      evalStatements_nil, inScope, orEnd, List.getElem?_cons_zero, pure_bind, passes,
      Bool.true_or]
  · simp only [guessed, decide_false, Bool.false_eq_true, ↓reduceIte, evalArm_zero, evalBody_mk,
      evalStatements_cons]
    rw [evalStatement_branch_boolean _ _ _ _ _ _ _ _ claim rfl]
    cases claim with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalArm_zero, evalBody_mk, evalStatements_nil,
        inScope, orEnd, List.getElem?_cons_zero, pure_bind, passes, guessed, decide_false,
        Bool.false_or, Bool.false_and]
    | true =>
      have zero : (Val.nat <$> strict [] [] (NatExpr.literal 0) :
          Except Ending (Val I.carrier)) = .ok (.nat 0) := rfl
      simp only [↓reduceIte, evalArm_succ, evalArm_zero, evalBody_mk, evalStatements_cons,
        evalStatement_compute, evalExpression, zero, valuesAt, List.getElem?_cons_succ,
        List.getElem?_cons_zero, inScope, List.map_nil, Quod.Datum.Bytes.ok_bind, orEnd,
        pure_bind, List.mapM_nil]
      rw [laws.zero (replyNat answer)]
      simp only [orEnd, pure_bind, evalStatements_nil, inScope, List.getElem?_cons_zero, passes,
        decide_false, guessed, Bool.false_or, Bool.true_and]

/-- **The decision of the opening, read as deciding**, at a Boolean claim and a transcript of a
handle, two positions and a natural below the size, where the interpretation applies the check's
functions as their laws: it asks the vector at the sum of the positions and accepts exactly where
the answer passes. -/
theorem opening_deciding (laws : CheckLaw I) (claim : Bool) (name : El I.carrier handleType)
    (first second : Fin length) (drawn : Fin size) :
    decidingOf I (linkedDecision I openingLinked [] (.bool claim)
        (.tuple [encode I.carrier handleType name, .nat first.val, .nat second.val,
          .nat drawn.val])) =
      decidingAt I (queryNode name (first + second)) fun answer =>
        if passes (replyNat answer) drawn claim then pure (.tuple []) else failure := by
  rw [opening_decision, accepts_meaning laws, bind_assoc]
  simp only [pure_bind]
  change decidingAt I (queryNode name (first + second)) (fun answer => decidingOf I _) = _
  congr 1
  funext answer
  show decidingOf I ((pure answer : Process I _) >>= fun reply =>
    checked (.bool (passes (replyNat reply) drawn claim)) >>= fun _ =>
      pure (Val.tuple [])) = _
  rw [pure_bind]
  cases passes (replyNat answer) drawn claim with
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
