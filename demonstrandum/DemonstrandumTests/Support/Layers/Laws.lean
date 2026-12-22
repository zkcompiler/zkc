module

public import DemonstrandumTests.Support.Layers
public import Demonstrandum.Source.Follows.Messages
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Positions
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size

/-!
The laws of the kind `layer` and its nodes: what its handle, its coin and its query are at an
interpretation, and what a check asks of a message that is kept.
-/

namespace DemonstrandumTests.Layers

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp DemonstrandumTests.Layers

@[expose] public section

variable {I : Interpretation vocabulary}

def layerLabel : OracleLabel := ⟨layer.key, [], []⟩
def handleType : GroundTy := .handle layer.key [] []

theorem handle_admitted : admits vocabulary (layer.operation .receive) [] [] = true := by
  decide +kernel
theorem position_admitted : admits vocabulary Core.coin [] [.bounded length] = true := by
  decide +kernel
theorem query_admitted : admits vocabulary (layer.operation .query) [] [] = true := by
  decide +kernel
theorem label_admitted : layerLabel.admitted vocabulary = true := by decide +kernel

/-- The node at which a layer is heard. -/
def handleNode : Operation I := ⟨layer.operation .receive, [], [], handle_admitted, ()⟩

/-- The node at which a position is drawn. -/
def positionNode : Operation I := ⟨Core.coin, [], [.bounded length], position_admitted, ()⟩

/-- The node at which a check asks a layer at a position. -/
def queryNode (name : El I.carrier handleType) (place : Fin length) : Operation I :=
  ⟨layer.operation .query, [], [], query_admitted, (name, place, ())⟩

theorem handle_at (families : List (List Nat → GroundTy)) (naturals indices : List Nat) :
    nodeAt (I := I) families naturals indices (.ofKind layer.key .receive) ⟨[], []⟩ =
      some handleNode := by
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_nil, pure_bind,
    show vocabulary.operationInScope? (.ofKind layer.key .receive) =
      some (layer.operation .receive) by decide +kernel]
  rw [dite_eq_left_of_eq_true (eq_true handle_admitted)]
  rfl

theorem position_at (families : List (List Nat → GroundTy)) (naturals indices : List Nat) :
    nodeAt (I := I) families naturals indices Core.coin.key ⟨[], [position]⟩ =
      some positionNode := by
  have typed : Ty.eval naturals families indices position = .bounded length := rfl
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind,
    show vocabulary.operationInScope? Core.coin.key = some Core.coin from rfl]
  rw [dite_eq_left_of_eq_true (eq_true position_admitted)]
  rfl

/-- A position of a layer as a position of a query of its label. -/
def positionAt (place : Fin length) : QueryPosition I layerLabel := ⟨place, label_admitted⟩

/-- An answer of a layer, a natural. -/
def answerNat (answer : AnswerOf I layerLabel) : Nat := answer

/-- The arguments of a query build its node. -/
theorem query_built (name : El I.carrier handleType) (place : Fin length) :
    Operation.ofValues I (.ofKind layer.key .query) [] []
        [encode I.carrier handleType name, .nat place.val] = .ok (queryNode name place) := by
  unfold Operation.ofValues
  simp only [show vocabulary.operationInScope? (.ofKind layer.key .query) =
    some (layer.operation .query) by decide +kernel]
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

theorem queryNode_query (name : El I.carrier handleType) (place : Fin length) :
    (queryNode name place).query? = some ⟨layerLabel, name.name, positionAt place⟩ := by
  have positioned : decode I.carrier (layerLabel.index vocabulary) (.nat place.val) =
      some place := by
    change (if below : place.val < length then some (⟨place.val, below⟩ : Fin length)
      else none) = _
    rw [dite_eq_left place.isLt]
  show OracleQuery.ofValue I layerLabel label_admitted name.name (.nat place.val) = _
  unfold OracleQuery.ofValue
  rw [positioned]
  rfl

theorem decidingAt_queryNode {α : Type} (name : El I.carrier handleType) (place : Fin length)
    (after : El I.carrier (queryNode name place).reply → OptionT (OracleComp (Asks I)) α) :
    decidingAt I (queryNode name place) after =
      (OptionT.lift (liftM ((Asks I).query ⟨layerLabel, name.name, positionAt place⟩))) >>=
        fun answer => after answer := by
  unfold decidingAt
  rw [queryNode_query]
  rfl

/-- **A query of a check that has an answer goes on at the answer.** -/
theorem judgedBy_queryNode {α : Type} {known : Known I} (name : El I.carrier handleType)
    (place : Fin length) {answer : AnswerOf I layerLabel}
    (answered : known ⟨layerLabel, name.name, positionAt place⟩ = some answer)
    (rest : El I.carrier (queryNode name place).reply → Process I α) :
    judgedBy I known (perform (queryNode name place) >>= rest) =
      judgedBy I known (rest answer) := by
  apply OptionT.ext
  show simulateQ known (decidingAt I (queryNode name place) fun answer =>
    decidingOf I (rest answer)).run = _
  rw [decidingAt_queryNode]
  exact simulateQ_asked answered _

/-- **A query of a check that has no answer is no verdict.** -/
theorem judgedBy_queryNode_none {α : Type} {known : Known I} (name : El I.carrier handleType)
    (place : Fin length)
    (missing : known ⟨layerLabel, name.name, positionAt place⟩ = none)
    (rest : El I.carrier (queryNode name place).reply → Process I α) :
    ¬ Settled (judgedBy I known (perform (queryNode name place) >>= rest)) := by
  have asked : (judgedBy I known (perform (queryNode name place) >>= rest)).run = none := by
    show simulateQ known (decidingAt I (queryNode name place) fun answer =>
      decidingOf I (rest answer)).run = _
    rw [decidingAt_queryNode]
    simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, simulateQ_bind, simulateQ_query,
      OracleQuery.cont_query, OracleQuery.input_query, id_map, missing]
    rfl
  exact fun settled => settled asked

/-- The core's equality of data at the naturals is whether two naturals are equal. -/
theorem equal_law (I : Interpretation vocabulary) (left right : Nat) :
    I.apply Core.dataEq.key ⟨[], List.map (Ty.family [] [] []) [Ty.nat]⟩
        [.nat left, .nat right] = .ok (.bool (decide (left = right))) := by
  refine (I.apply_dataEq .nat (show Nat from left) (show Nat from right)).trans ?_
  congr

end

end DemonstrandumTests.Layers
