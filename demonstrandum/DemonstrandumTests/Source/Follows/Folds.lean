module

public import DemonstrandumTests.Support.Layers.Laws
public import Demonstrandum.Source.Follows.Messages
public import Demonstrandum.Source.Follows.Ideal
public import DemonstrandumTests.Support.Claims
public import Demonstrandum.Source.Follows.Parts
public import DemonstrandumTests.Source.Follows.Caller
import Demonstrandum.Bridge.Line.HeardValues
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Frame

/-!
# A loop of calls that carries a handle

The shape of folding. A fold (`fold`) has a handle for its claim: it hears the next message, draws
a position, asks the claim's message and the next one there, and gives the next handle. The
description (`folds`) hears a first message and then folds at a count of rounds that is its
natural, each round at the handle that the round before gave, and then calls `probe`, which asks
whether the last message is zero at a position. So a message is asked by the call that hears it
and by the call after.

The fold follows its part from any claim whose handle the table holds (`fold_follows`); the loop
follows its rounds at the invariant that the handle carried is held (`folds_loop`), and the
description its part from any claim and table, at every count (`folds_follows`, `folds_root`).
Over the parts of the fold and of `probe` alone, that part is `foldsOver`, and the ideal
interaction is inside it closed (`folds_inside`).
-/

namespace DemonstrandumTests.Source.Follows.Folds

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Layers DemonstrandumTests.Source.Follows.Caller

@[expose] public section

variable {I : Interpretation vocabulary} {Plain : Type} {Salt Payload : OracleLabel → Type}
  (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
  (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-! ## The check of a fold -/

/-- The check in hand. -/
def agreeR : Resolved := .mk agree 0 [] [] [] []

/-- The check of a fold asks its two messages at the position, and compares the answers. -/
theorem agree_meaning (first second : El I.carrier handleType) (place : Fin length) :
    meaning I agreeR [] [encode I.carrier handleType first, encode I.carrier handleType second,
        .nat place.val] =
      perform (queryNode first place) >>= fun one =>
        perform (queryNode second place) >>= fun other =>
          pure (.bool (decide (answerNat one = answerNat other))) := by
  unfold agreeR
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  have holds : vocabulary.holds agree.vocabulary = true := by decide +kernel
  rw [ite_eq_left_iff.mpr (fun no => absurd (by rw [holds]; rfl) no)]
  simp only [agree, evalBody_mk, evalStatements_cons, evalStatement_op]
  unfold evalOperation
  simp only [DemonstrandumTests.Layers.query, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mapM_nil, valuesAt, List.getElem?_cons_succ, List.getElem?_cons_zero,
    inScope, Quod.Datum.Bytes.ok_bind, List.map_nil, pure_bind, query_built]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  refine congrArg (perform (queryNode first place) >>= ·) (funext fun one => ?_)
  refine congrArg (perform (queryNode second place) >>= ·) (funext fun other => ?_)
  have encoded : ∀ (name : El I.carrier handleType) (answer : El I.carrier
      (queryNode name place).reply), encode I.carrier (queryNode name place).reply answer =
        .nat (answerNat answer) := fun _ _ => rfl
  simp only [encoded, evalStatement_compute, evalExpression, valuesAt, List.getElem?_cons_succ,
    List.getElem?_cons_zero, inScope, Quod.Datum.Bytes.ok_bind, List.mapM_nil]
  rw [show (do
      let sizes ← pure []
      I.apply Core.dataEq.key ⟨sizes, List.map (Ty.family [] [] []) [Ty.nat]⟩
        [Val.nat (answerNat one), Val.nat (answerNat other)] : Except Ending (Val I.carrier)) =
      .ok (.bool (decide (answerNat one = answerNat other))) from
    equal_law I (answerNat one) (answerNat other)]
  simp only [orEnd, pure_bind, evalStatements_nil, inScope, List.getElem?_cons_zero]

/-! ## The fold -/

/-- What the check of a fold says of two handles and a position at a table: the two messages
agree there. -/
def Agrees (first second place : Val I.carrier)
    (table : Handles OracleLabel (Salted Salt Payload)) : Prop :=
  ∃ (name next : Nat) (payload other : Payload layerLabel) (position : Fin length),
    first = .handle layer.key [] [] name ∧ second = .handle layer.key [] [] next ∧
      place = .nat position.val ∧ Handles.Holds table layerLabel name payload ∧
      Handles.Holds table layerLabel next other ∧
      answerNat (payloads layerLabel payload (positionAt position)) =
        answerNat (payloads layerLabel other (positionAt position))

theorem agrees_iff {name next : Nat} {payload other : Payload layerLabel} (position : Fin length)
    {table : Handles OracleLabel (Salted Salt Payload)}
    (held : Handles.Holds table layerLabel name payload)
    (heard : Handles.Holds table layerLabel next other) :
    Agrees payloads (.handle layer.key [] [] name) (.handle layer.key [] [] next)
        (.nat position.val) table ↔
      answerNat (payloads layerLabel payload (positionAt position)) =
        answerNat (payloads layerLabel other (positionAt position)) := by
  refine ⟨?_, fun same => ⟨name, next, payload, other, position, rfl, rfl, rfl, held, heard, same⟩⟩
  rintro ⟨name', next', payload', other', position', names, nexts, places, held', heard', same⟩
  cases names
  cases nexts
  obtain rfl : position = position' := Fin.ext (Val.nat.inj places)
  obtain rfl := held.unique held'
  obtain rfl := heard.unique heard'
  exact same

/-- **The check of a fold judges the two messages that its handles name**, at any table that holds
them. -/
theorem agree_judges (name next : Nat) (payload other : Payload layerLabel) (place : Fin length)
    (table : Handles OracleLabel (Salted Salt Payload))
    (held : Handles.Holds table layerLabel name payload)
    (heard : Handles.Holds table layerLabel next other) :
    Judges (judgedBy I ((payloadsHeard Plain Salt payloads).answers table)
        (meaning I agreeR [] [.handle layer.key [] [] name, .handle layer.key [] [] next,
          .nat place.val] >>= checked))
      (Agrees payloads (.handle layer.key [] [] name) (.handle layer.key [] [] next)
        (.nat place.val) table) () := by
  rw [show meaning I agreeR [] [.handle layer.key [] [] name, .handle layer.key [] [] next,
    .nat place.val] = _ from agree_meaning ⟨name⟩ ⟨next⟩ place, bind_assoc]
  rw [judgedBy_queryNode (known := (payloadsHeard Plain Salt payloads).answers table) ⟨name⟩ place
    (held.answers payloads (positionAt place))]
  simp only [bind_assoc, pure_bind]
  rw [judgedBy_queryNode (known := (payloadsHeard Plain Salt payloads).answers table) ⟨next⟩ place
    (heard.answers payloads (positionAt place)) fun answer => checked (.bool (decide
      (answerNat (payloads layerLabel payload (positionAt place)) = answerNat answer)))]
  exact (checked_judges _ _).congr
    (decide_eq_true_iff.trans (agrees_iff payloads place held heard).symm)

/-- The view of the fold's public verifier. -/
def foldView : View := ⟨[unit, handle], .mk
  [.hearHandle layer.key ⟨[], []⟩, .draw position, .check 0 [] [3, 1, 0],
    .shared (.compute unit (.tuple []))] [2, 0]⟩

/-- The view of no role of the fold. -/
def foldDecision : View := ⟨[handle], .mk
  [.hearHandle layer.key ⟨[], []⟩, .given position, .check 0 [] [2, 1, 0],
    .shared (.compute unit (.tuple []))] [2]⟩

theorem fold_view : fold.view [1] = .ok foldView := by rfl
theorem fold_decided : fold.view [] = .ok foldDecision := by rfl

/-- What a fold hears: the next message, the position, and the empty tuple. -/
abbrev FoldHeard (I : Interpretation vocabulary) (Salt Payload : OracleLabel → Type) :=
  Entry I Salt Payload × Entry I Salt Payload × Unit × Entry I Salt Payload

/-- The frame that a fold leaves. -/
abbrev AfterFold (I : Interpretation vocabulary) (Salt Payload : OracleLabel → Type) :=
  ((Entry I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload) × Entry I Salt Payload

/-- **The part of the fold.** -/
def foldPart : Part I (Heard Plain OracleLabel (Salted Salt Payload)) (Entry I Salt Payload)
    (FoldHeard I Salt Payload) (AfterFold I Salt Payload) :=
  (valuePart fun claim => (payloadsHeard Plain Salt payloads).hearing claim.2
      (nodeHearing read handleNode)).seq (fun claim heard => (claim, heard)) <|
    (valuePart fun frame => (payloadsHeard Plain Salt payloads).hearing frame.2.2
      (nodeHearing read positionNode)).seq (fun frame heard => (frame, heard)) <|
    (checkPart fun frame => Agrees payloads frame.1.1.1 frame.1.2.1 frame.2.1 frame.2.2).seq
      (fun frame _ => frame) <|
    valuePart fun frame => givenHearing (some (.tuple [], frame.2.2))

/-- The frame after a fold at what it heard. -/
abbrev foldNext (claim : Entry I Salt Payload) (heard : FoldHeard I Salt Payload) :
    AfterFold I Salt Payload :=
  (((claim, heard.1), heard.2.1), heard.2.2.2)

/-- A claim whose handle names a message that is kept. -/
def Held (claim : Entry I Salt Payload) : Prop :=
  ∃ name payload, claim.1 = .handle layer.key [] [] name ∧
    Handles.Holds claim.2 layerLabel name payload

/-- **The steps of the fold follow its part from a claim that is held.** -/
theorem fold_follows (handles : HearsHandles read) (claim : Entry I Salt Payload)
    (held : Held claim) :
    FollowsAt (siteAt (Salt := Salt) read payloads foldLinked []) start start.with.with.with
      foldView.body.steps foldDecision.body.steps (foldPart read payloads) foldNext
      (fun _ heard => [heard.1.1] ++ ([heard.2.1.1] ++ ([] ++ []))) claim := by
  obtain ⟨claim, table⟩ := claim
  obtain ⟨name, payload, rfl, holds⟩ := held
  refine FollowsAt.seq (others := foldView.body.steps.drop 1)
    (readers := foldDecision.body.steps.drop 1)
    (after := fun (frame : Entry I Salt Payload × Entry I Salt Payload)
      (rest : Entry I Salt Payload × Unit × Entry I Salt Payload) => ((frame, rest.1), rest.2.2))
    (more := fun _ rest => [rest.1.1] ++ ([] ++ []))
    (FollowsAt.hearHandle (siteAt (Salt := Salt) read payloads foldLinked []) start layer.key
      ⟨[], []⟩ handleNode (handle_at _ _ _) _) fun _ message heard => ?_
  obtain ⟨_, _, rfl, salt, other, rfl⟩ := (handle_heard handles payloads layerLabel handleNode rfl
    rfl table).endAt _ heard
  refine FollowsAt.seq (others := foldView.body.steps.drop 2)
    (readers := foldDecision.body.steps.drop 2)
    (after := fun (frame : (Entry I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload)
      (rest : Unit × Entry I Salt Payload) => (frame, rest.2)) (more := fun _ _ => [] ++ [])
    (FollowsAt.draw (siteAt (Salt := Salt) read payloads foldLinked []) start.with position
      positionNode (position_at _ _ _) _) fun _ drawn at_ => ?_
  obtain ⟨_, _, rfl, place, rfl⟩ := (coin_drawn read (payloadsHeard Plain Salt payloads)
    positionNode rfl _).endAt _ at_
  refine FollowsAt.seq
    (after := fun (frame : (Entry I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload)
      (rest : Entry I Salt Payload) => (frame, rest)) (more := fun _ _ => [])
    (FollowsAt.check (siteAt (Salt := Salt) read payloads foldLinked []) start.with.with 0 []
      [3, 1, 0] [2, 1, 0]
      (fun frame => Agrees payloads frame.1.1.1 frame.1.2.1 frame.2.1 frame.2.2) _ ?_)
    fun _ _ _ => ?_
  · exact agree_judges payloads name table.length payload other place _ (holds.append _)
      (Handles.holds_last table layerLabel salt other)
  · exact FollowsAt.shared (siteAt (Salt := Salt) read payloads foldLinked []) start.with.with
      (.compute unit (.tuple [])) (.compute unit (.tuple [])) (fun _ => some (.tuple [])) _ rfl rfl

/-- The root of the fold, from a claim that is held: its output is the handle that it heard. -/
theorem fold_root (handles : HearsHandles read) (claim : Entry I Salt Payload)
    (held : Held claim) :
    Hearing.InStep (fun packet heard =>
        packet = (.tuple [.tuple ([heard.1.1] ++ ([heard.2.1.1] ++ ([] ++ []))), heard.1.1,
          .tuple [heard.2.2.2.1]], heard.2.2.2.2) ∧
        Judges (judgedBy I ((payloadsHeard Plain Salt payloads).answers packet.2)
            (linkedDecision I foldLinked [] claim.1 (wireOf packet.1)))
          ((foldPart (Salt := Salt) read payloads).accepts claim heard (foldNext claim heard))
          heard.1.1)
      ((foldExport.detailedAt I read (payloadsHeard Plain Salt payloads) []).hearing claim)
      ((foldPart (Salt := Salt) read payloads).hearing claim) :=
  FollowsAt.exported (exported := foldExport) (sizes := []) fold_view fold_decided rfl
    (fold_follows (Salt := Salt) read payloads handles claim held) rfl rfl rfl rfl
    (output := fun after => after.1.1.2.1) (kept := fun after => [after.2.1]) (fun _ => rfl)
    (fun _ => rfl) rfl (gives := fun after => after.1.1.2.1) (fun _ => rfl)

/-- What a fold hears: a message, whose handle is at the end of the table, and then nothing more:
every later value comes with that table. -/
theorem fold_ends (handles : HearsHandles read) (claim : Entry I Salt Payload) :
    Hearing.InStep (fun heard other => heard = other ∧ ∃ salt payload,
        heard.1 = (.handle layer.key [] [] claim.2.length,
            claim.2 ++ [⟨layerLabel, salt, payload⟩]) ∧
          heard.2.1.2 = claim.2 ++ [⟨layerLabel, salt, payload⟩] ∧
          heard.2.2.2.2 = claim.2 ++ [⟨layerLabel, salt, payload⟩])
      ((foldPart (Salt := Salt) read payloads).hearing claim)
      ((foldPart (Salt := Salt) read payloads).hearing claim) := by
  refine (handle_heard handles payloads layerLabel handleNode rfl rfl claim.2).bind ?_
  rintro _ _ ⟨rfl, salt, payload, rfl⟩
  refine Hearing.InStep.map ((coin_drawn read (payloadsHeard Plain Salt payloads) positionNode
    rfl _).bind (joined := fun later other => later = other ∧
      later.1.2 = claim.2 ++ [⟨layerLabel, salt, payload⟩] ∧
      later.2.2.2 = claim.2 ++ [⟨layerLabel, salt, payload⟩]) ?_) ?_
  · rintro _ _ ⟨rfl, place, rfl⟩
    exact .done ⟨rfl, rfl, rfl⟩
  · rintro later _ ⟨rfl, first, second⟩
    exact ⟨rfl, salt, payload, rfl, first, second⟩

/-- **What a fold gives the next round is held**: the handle of the message that it heard. -/
theorem fold_keeps (handles : HearsHandles read) (claim : Entry I Salt Payload)
    (held : Held claim)
    {path : Path (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf vocabulary)
      (CoinOf I)} {packet : Entry I Salt Payload}
    (reached : ((foldExport.detailedAt I read (payloadsHeard Plain Salt payloads) []).hearing
      claim).advance path = some (.done packet)) : Held (claimAfter packet) := by
  obtain ⟨heard, along, rfl, -⟩ := (fold_root read payloads handles claim held).swap.endAt path
    reached
  obtain ⟨heard, _, rfl, salt, payload, message, -, last⟩ :=
    (fold_ends (Salt := Salt) read payloads handles claim).endAt _ along
  refine ⟨claim.2.length, payload, congrArg Prod.fst message, ?_⟩
  show Handles.Holds heard.2.2.2.2 layerLabel claim.2.length payload
  rw [last]
  exact Handles.holds_last claim.2 layerLabel salt payload

/-! ## The loop of folds -/

/-- The call of the fold in the loop, at the handle carried. -/
def folded : Local :=
  .invoke 0 [] [0, 1] 0 [2] [false, true] handle (.tuple [handle, position]) [unit]

/-- The call of the fold in the decision's loop. -/
def foldedDecision : Local :=
  .invoke 0 [] [0, 1] 0 [] [false, false] handle (.tuple [handle, position]) []

/-- The view of the public verifier. -/
def foldsView : View := ⟨[unit, unit], .mk
  [.hearHandle layer.key ⟨[], []⟩, .loop (.parameter 0) [(handle, 0)] [] (.mk [folded] [1]),
    .invoke 1 [] [0, 1] 1 [3] [false, true] unit (.tuple [position]) [unit]] [1, 0]⟩

/-- The view of no role. -/
def foldsDecision : View := ⟨[unit], .mk
  [.hearHandle layer.key ⟨[], []⟩,
    .loop (.parameter 0) [(handle, 0)] [] (.mk [foldedDecision] [0]),
    .invoke 1 [] [0, 1] 1 [] [false, false] unit (.tuple [position]) []] [0]⟩

theorem folds_view : folds.view [1] = .ok foldsView := by rfl
theorem folds_decided : folds.view [] = .ok foldsDecision := by rfl

/-- The fold linked, at the payloads heard. -/
abbrev foldAt : Part I (Heard Plain OracleLabel (Salted Salt Payload)) (Entry I Salt Payload)
    (Entry I Salt Payload) (Entry I Salt Payload) :=
  foldExport.detailedAt I read (payloadsHeard Plain Salt payloads) []

/-- The frame before the loop: the claim and the first message. -/
abbrev First (I : Interpretation vocabulary) (Salt Payload : OracleLabel → Type) :=
  Entry I Salt Payload × Entry I Salt Payload

/-- The frame after the loop: the frame before, the last claim, and the sequence of the rounds. -/
abbrev AfterFolds (I : Interpretation vocabulary) (Salt Payload : OracleLabel → Type) :=
  (First I Salt Payload × Entry I Salt Payload) × Val I.carrier

/-- The part of the loop: folds in turn, each at the handle that the one before gave. -/
abbrev foldsRounds (count : Nat) : Part I (Heard Plain OracleLabel (Salted Salt Payload))
    (First I Salt Payload) (Rounds (Entry I Salt Payload) count) (AfterFolds I Salt Payload) :=
  calledRounds (fun _ => foldAt read payloads) (fun frame : First I Salt Payload => frame.2) count

/-- The frame after the loop. -/
abbrev foldsNext (count : Nat) :=
  loopNext (I := I) (callFrame (Before := First I Salt Payload)) callWires callKeep
    (fun frame => frame.2) count

/-- **The loop of folds follows its rounds** at every count, from a frame whose first handle is
held: every fold is called at a handle that is held, and gives one. -/
theorem folds_loop (handles : HearsHandles read) (count : Nat) (frame : First I Salt Payload)
    (held : Held frame.2) :
    FollowsAt (siteAt (Salt := Salt) read payloads foldsLinked [count]) start.with
      (start.with.looped carriedClaim)
      [.loop (.parameter 0) [(handle, 0)] [] (.mk [folded] [1])]
      [.loop (.parameter 0) [(handle, 0)] [] (.mk [foldedDecision] [0])]
      (foldsRounds read payloads count) (foldsNext count)
      (fun frame transcript => [(foldsNext count frame transcript).2]) frame := by
  have sizedCount : ∀ indices, sized [count] indices (Size.parameter 0) = .ok count := by
    intro indices
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  refine FollowsAt.loop (siteAt (Salt := Salt) read payloads foldsLinked [count]) start.with
    carriedClaim ((start.with.carried carriedClaim).called 1) (.parameter 0) [(handle, 0)]
    [(handle, 0)] [folded] [foldedDecision] [1] [0] count
    (calledRound fun _ => foldAt read payloads) callFrame callWires callKeep
    (fun frame => frame.2) (fun _ state => Held state) frame (sizedCount _) (sizedCount _) rfl rfl
    rfl rfl held ?_ ?_
  · intro round state _ held
    have root := fold_root (Salt := Salt) read payloads handles state held
    exact FollowsAt.linked
      ((siteAt (Salt := Salt) read payloads foldsLinked [count]).atRound count round)
      (start.with.carried carriedClaim) folds 0 [] [] [] []
      [(foldLinked, []), (probeLinked, [])] [count] rfl rfl rfl
      0 [] [0, 1] 0 [2] [false, true] handle (.tuple [handle, position]) [unit]
      [0, 1] 0 [] [false, false] handle (.tuple [handle, position]) [] foldExport []
      [] [] (fun frame => frame.2.1) (frame, state) rfl rfl rfl rfl rfl rfl rfl rfl
      (Exported.detailedAt_selects (exported := foldExport) (part := foldPart read payloads)
        (next := foldNext)
        (fields := fun _ heard => [heard.1.1] ++ ([heard.2.1.1] ++ ([] ++ [])))
        (output := fun after => after.1.1.2.1) (gives := fun after => after.1.1.2.1)
        (kept := fun after => [after.2.1]) (keepsAt := fun after => after.2.2) root
        fun _ _ _ _ => rfl)
      (Exported.settledAt (exported := foldExport) (part := foldPart read payloads)
        (next := foldNext) (givesAt := fun after => after.1.1.2.1) root)
      fun path packet reached => by
        obtain ⟨fields, given, kept, same, counted⟩ := Exported.detailedAt_shaped
          (exported := foldExport) fold_view rfl _ path packet reached
        exact ⟨fields, given, kept, same, Nat.succ.inj counted⟩
  · intro round state path packet _ held reached
    exact ⟨claimAfter packet, rfl, rfl, rfl, rfl,
      fold_keeps (Salt := Salt) read payloads handles state held reached⟩

/-- The loop ends with a last claim that is held. -/
theorem folds_held (handles : HearsHandles read) (count : Nat) (frame : First I Salt Payload)
    (held : Held frame.2) :
    Hearing.InStep (fun transcript other => transcript = other ∧
        Held (foldsNext count frame transcript).1.2)
      ((foldsRounds (Salt := Salt) read payloads count).hearing frame)
      ((foldsRounds (Salt := Salt) read payloads count).hearing frame) :=
  (loopPart_ends (calledRound (Before := First I Salt Payload) fun _ => foldAt read payloads)
    callFrame callWires callKeep count frame (fun _ state _ => Held state)
    (fun _ state _ _ packet _ held reached => ⟨claimAfter packet, rfl,
      fold_keeps (Salt := Salt) read payloads handles state held reached⟩)
    (fun frame => frame.2) held).weaken fun transcript other ends => by
      obtain ⟨rfl, last, items, same, holds⟩ := ends
      refine ⟨rfl, ?_⟩
      rw [show foldsNext count frame transcript = _ from same]
      exact holds

/-- The callee `probe` linked, at the payloads heard. -/
abbrev probeAt : Part I (Heard Plain OracleLabel (Salted Salt Payload)) (Entry I Salt Payload)
    (Entry I Salt Payload) (Entry I Salt Payload) :=
  probeExport.detailedAt I read (payloadsHeard Plain Salt payloads) []

/-- **The part of the description**: the first message, the folds, and the callee at the last
handle. -/
def foldsPart (count : Nat) : Part I (Heard Plain OracleLabel (Salted Salt Payload))
    (Entry I Salt Payload)
    (Entry I Salt Payload × Rounds (Entry I Salt Payload) count × Entry I Salt Payload)
    (AfterFolds I Salt Payload × Entry I Salt Payload) :=
  (valuePart fun claim => (payloadsHeard Plain Salt payloads).hearing claim.2
      (nodeHearing read handleNode)).seq (fun claim heard => (claim, heard)) <|
    (foldsRounds read payloads count).seq (foldsNext count) <|
    (probeAt read payloads).inFrame (fun after => after.1.2) fun after packet _ => (after, packet)

/-- The frame that the description leaves. -/
abbrev foldsLast (count : Nat) (claim : Entry I Salt Payload)
    (heard : Entry I Salt Payload × Rounds (Entry I Salt Payload) count × Entry I Salt Payload) :
    AfterFolds I Salt Payload × Entry I Salt Payload :=
  (foldsNext count (claim, heard.1) heard.2.1, heard.2.2)

/-- The fields that the description leaves on the wire. -/
abbrev foldsFields (count : Nat) (claim : Entry I Salt Payload)
    (heard : Entry I Salt Payload × Rounds (Entry I Salt Payload) count × Entry I Salt Payload) :
    List (Val I.carrier) :=
  [heard.1.1] ++ ([(foldsNext count (claim, heard.1) heard.2.1).2] ++ [wireOf heard.2.2.1])

/-- **The steps of the description follow its part**, at every count of folds and from any claim
and table. -/
theorem folds_follows (handles : HearsHandles read) (count : Nat) (claim : Entry I Salt Payload) :
    FollowsAt (siteAt (Salt := Salt) read payloads foldsLinked [count]) start
      ((start.with.looped carriedClaim).called 1) foldsView.body.steps foldsDecision.body.steps
      (foldsPart read payloads count) (foldsLast count) (foldsFields count) claim := by
  refine FollowsAt.seq (others := foldsView.body.steps.drop 1)
    (readers := foldsDecision.body.steps.drop 1)
    (after := fun (frame : First I Salt Payload)
      (rest : Rounds (Entry I Salt Payload) count × Entry I Salt Payload) =>
        (foldsNext count frame rest.1, rest.2))
    (more := fun frame rest => [(foldsNext count frame rest.1).2] ++ [wireOf rest.2.1])
    (FollowsAt.hearHandle (siteAt (Salt := Salt) read payloads foldsLinked [count]) start layer.key
      ⟨[], []⟩ handleNode (handle_at _ _ _) _) fun _ message heard => ?_
  obtain ⟨_, _, rfl, salt, payload, rfl⟩ := (handle_heard handles payloads layerLabel handleNode rfl
    rfl claim.2).endAt _ heard
  have held : Held (I := I) (Salt := Salt) (.handle layer.key [] [] claim.2.length,
      claim.2 ++ [⟨layerLabel, salt, payload⟩]) :=
    ⟨_, payload, rfl, Handles.holds_last claim.2 layerLabel salt payload⟩
  refine FollowsAt.seq (others := foldsView.body.steps.drop 2)
    (readers := foldsDecision.body.steps.drop 2)
    (after := fun frame (rest : Entry I Salt Payload) => (frame, rest))
    (more := fun _ rest => [wireOf rest.1])
    (folds_loop read payloads handles count _ held) fun _ transcript along => ?_
  obtain ⟨_, _, rfl, name, last, same, holds⟩ :=
    (folds_held read payloads handles count _ held).endAt _ along
  have root := probe_root (Salt := Salt) read payloads name last _ holds
  rw [← same] at root
  exact FollowsAt.linked (siteAt (Salt := Salt) read payloads foldsLinked [count])
    (start.with.looped carriedClaim) folds 0 [] [] [] [] [(foldLinked, []), (probeLinked, [])]
    [count] rfl rfl rfl 1 [] [0, 1] 1 [3] [false, true] unit (.tuple [position]) [unit]
    [0, 1] 1 [] [false, false] unit (.tuple [position]) [] probeExport [] [] []
    (fun after => after.1.2.1) _ rfl rfl rfl rfl rfl rfl rfl rfl
    (Exported.detailedAt_selects (exported := probeExport) (part := probePart read payloads)
      (next := probeNext) (fields := fun _ heard => [heard.1.1]) (output := fun after => after.2.1)
      (gives := fun after => after.2.1) (kept := fun after => [after.2.1])
      (keepsAt := fun after => after.2.2) root fun _ _ _ _ => rfl)
    (Exported.settledAt (exported := probeExport) (part := probePart read payloads)
      (next := probeNext) (givesAt := fun after => after.2.1) root)
    fun path packet reached => by
      obtain ⟨fields, given, kept, same, counted⟩ := Exported.detailedAt_shaped
        (exported := probeExport) probe_view rfl _ path packet reached
      exact ⟨fields, given, kept, same, Nat.succ.inj counted⟩

/-- **The root of the description** at the payloads heard, from any claim and table. -/
theorem folds_root (handles : HearsHandles read) (count : Nat) (claim : Entry I Salt Payload) :
    Hearing.InStep (fun packet heard =>
        packet = (.tuple [.tuple (foldsFields count claim heard), outputOf heard.2.2.1,
          .tuple (resultsAt 1 heard.2.2.1)], heard.2.2.2) ∧
        Judges (judgedBy I ((payloadsHeard Plain Salt payloads).answers packet.2)
            (linkedDecision I foldsLinked [count] claim.1 (wireOf packet.1)))
          ((foldsPart (Salt := Salt) read payloads count).accepts claim heard
            (foldsLast count claim heard)) (outputOf heard.2.2.1))
      ((foldsExport.detailedAt I read (payloadsHeard Plain Salt payloads) [count]).hearing claim)
      ((foldsPart (Salt := Salt) read payloads count).hearing claim) := by
  exact FollowsAt.exported (exported := foldsExport) (sizes := [count]) folds_view folds_decided rfl
    (folds_follows (Salt := Salt) read payloads handles count claim) rfl rfl rfl rfl
    (output := fun after => outputOf after.2.1) (kept := fun after => resultsAt 1 after.2.1)
    (fun after => by
      obtain ⟨value, same⟩ := result_one after.2.1
      simp [Frame.called, same])
    (fun after => by
      obtain ⟨value, same⟩ := result_one after.2.1
      simp [Frame.called, same, valuesAt])
    rfl (gives := fun after => outputOf after.2.1) (fun _ => rfl)

/-! ## Over the fold's part -/

/-- The packet of a fold's run at what its part heard. -/
abbrev foldPacket (heard : FoldHeard I Salt Payload) : Entry I Salt Payload :=
  (.tuple [.tuple ([heard.1.1] ++ ([heard.2.1.1] ++ ([] ++ []))), heard.1.1,
    .tuple [heard.2.2.2.1]], heard.2.2.2.2)

/-- The fold's part closed by the handle that it heard and what it keeps. -/
abbrev foldClosed : Part I (Heard Plain OracleLabel (Salted Salt Payload)) (Entry I Salt Payload)
    (FoldHeard I Salt Payload) (Entry I Salt Payload) :=
  (foldPart (Salt := Salt) read payloads).observed foldNext fun after =>
    (after.1.1.2.1, after.2.2)

/-- The fold's part gives one output at every claim, held or not. -/
theorem foldClosed_selects :
    (foldClosed (Salt := Salt) read payloads).Selects
      fun _ heard => claimAfter (foldPacket heard) := by
  rintro claim path heard result - ⟨-, rfl⟩
  rfl

/-- The fold's part accepts, at the frame that it leaves, where its check holds. -/
theorem foldPart_accepts (claim : Entry I Salt Payload) (heard : FoldHeard I Salt Payload) :
    (foldPart read payloads).accepts claim heard (foldNext claim heard) ↔
      Agrees payloads claim.1 heard.1.1 heard.2.1.1 heard.2.1.2 := by
  simp [foldPart, Interaction.seq, valuePart, checkPart]

/-- The fold's part starts by hearing a message, not at a coin. -/
theorem fold_hears (claim : Entry I Salt Payload) :
    ((foldClosed (Salt := Salt) read payloads).hearing claim).atCoin = false := by
  simp only [Interaction.observed, foldPart, Interaction.seq, valuePart, nodeHearing]
  rw [hearingAtBy_hears read handleNode _ rfl]
  rfl

/-- **The loop of linked folds agrees with the loop of the fold's part** at every count, from a
frame whose first handle is held. So evidence for it is owed of the fold's part, at which every
claim has a verdict. -/
theorem folds_over (handles : HearsHandles read) (count : Nat) (frame : First I Salt Payload)
    (held : Held frame.2) :
    (foldsRounds (Salt := Salt) read payloads count).AgreeAt frame
      (calledOver (fun _ => foldClosed read payloads) foldPacket (fun frame => frame.2) count) :=
  calledRounds_over (fun _ claim => Held claim)
    (fun _ claim held => (fold_root read payloads handles claim held).weaken
      fun _ _ ⟨same, judged⟩ => ⟨same, by
        subst same
        exact fun output => Exported.detailedAt_accepts judged⟩)
    (fun _ claim _ _ held reached => fold_keeps read payloads handles claim held reached) frame held

/-- What follows the first message, over the callees' parts: the rounds of the fold's part, and the
part of the callee at the last handle. -/
def foldsAfter (count : Nat) : Part I (Heard Plain OracleLabel (Salted Salt Payload))
    (First I Salt Payload)
    (Rounds (FoldHeard I Salt Payload) count × (Entry I Salt Payload × Unit × Entry I Salt Payload))
    (AfterFolds I Salt Payload × Entry I Salt Payload) :=
  (calledOver (fun _ => foldClosed read payloads) foldPacket
      (fun frame : First I Salt Payload => frame.2) count).seq
    (fun frame later => foldsNext count frame (mapRounds foldPacket count later)) <|
  (probeClosed (Salt := Salt) read payloads).inFrame (fun after => after.1.2)
    fun after heard _ => (after, probePacket heard)

/-- **The part over the callees' parts**: the first message, the rounds of the fold's part, and
the part of the callee at the last handle. -/
def foldsOver (count : Nat) : Part I (Heard Plain OracleLabel (Salted Salt Payload))
    (Entry I Salt Payload)
    (Entry I Salt Payload × Rounds (FoldHeard I Salt Payload) count ×
      (Entry I Salt Payload × Unit × Entry I Salt Payload))
    (AfterFolds I Salt Payload × Entry I Salt Payload) :=
  (valuePart fun claim => (payloadsHeard Plain Salt payloads).hearing claim.2
      (nodeHearing read handleNode)).seq (fun claim heard => (claim, heard))
    (foldsAfter read payloads count)

/-- What follows the first message is in step with the same over the callees' parts, from a frame
whose first handle is held, and the two accept alike. -/
theorem foldsAfter_inStep (handles : HearsHandles read) (count : Nat) (frame : First I Salt Payload)
    (held : Held frame.2) :
    Hearing.InStep (fun heard later =>
        heard = (mapRounds foldPacket count later.1, probePacket later.2) ∧
        ∀ output, ((foldsRounds (Salt := Salt) read payloads count).seq (foldsNext count)
            ((probeAt read payloads).inFrame (fun after => after.1.2)
              fun after packet _ => (after, packet))).accepts frame heard output ↔
          (foldsAfter (Salt := Salt) read payloads count).accepts frame later output)
      (((foldsRounds (Salt := Salt) read payloads count).seq (foldsNext count)
        ((probeAt read payloads).inFrame (fun after => after.1.2)
          fun after packet _ => (after, packet))).hearing frame)
      ((foldsAfter (Salt := Salt) read payloads count).hearing frame) := by
  have rounds := calledRounds_inStep (child := fun _ => foldAt read payloads)
    (other := fun _ => foldClosed (Salt := Salt) read payloads) (packetOf := foldPacket)
    (fun _ claim => Held claim)
    (fun _ claim held => (fold_root (Salt := Salt) read payloads handles claim held).weaken
      fun _ _ ⟨same, judged⟩ => ⟨same, by
        subst same
        exact fun output => Exported.detailedAt_accepts judged⟩)
    (fun _ claim _ _ held reached => fold_keeps read payloads handles claim held reached)
    (start := fun frame : First I Salt Payload => frame.2) (count := count) frame held
  refine ((folds_held (Salt := Salt) read payloads handles count frame held).trans rounds
    (joined := fun transcript later => transcript = mapRounds foldPacket count later ∧
      Held (foldsNext count frame transcript).1.2 ∧
      ∀ output, (foldsRounds (Salt := Salt) read payloads count).accepts frame transcript output ↔
        (calledOver (fun _ => foldClosed read payloads) foldPacket
          (fun frame : First I Salt Payload => frame.2) count).accepts frame later output)
    fun _ _ _ ⟨same, holds⟩ both => by
      subst same
      exact ⟨both.1, holds, both.2⟩).bind ?_
  rintro _ later ⟨rfl, ⟨name, last, same, holds⟩, accepts⟩
  have root := probe_root (Salt := Salt) read payloads name last _ holds
  rw [← same] at root
  refine root.map ?_
  rintro packet heard ⟨rfl, judged⟩
  refine ⟨rfl, fun output => and_congr (accepts _) ?_⟩
  exact exists_congr fun result => and_congr_left' (Exported.detailedAt_accepts judged)

/-- The packets of the callees at what their parts heard. -/
abbrev foldsPackets (count : Nat) (later : Entry I Salt Payload ×
    Rounds (FoldHeard I Salt Payload) count ×
      (Entry I Salt Payload × Unit × Entry I Salt Payload)) :
    Entry I Salt Payload × Rounds (Entry I Salt Payload) count × Entry I Salt Payload :=
  (later.1, mapRounds foldPacket count later.2.1, probePacket later.2.2)

/-- The part of the description and the one over the callees' parts are in step from any claim and
accept alike: every handle called is held at the end where it is called. -/
theorem foldsOver_inStep (handles : HearsHandles read) (count : Nat)
    (claim : Entry I Salt Payload) :
    Hearing.InStep (fun heard later => heard = foldsPackets count later ∧
        ∀ output, (foldsPart (Salt := Salt) read payloads count).accepts claim heard output ↔
          (foldsOver (Salt := Salt) read payloads count).accepts claim later output)
      ((foldsPart (Salt := Salt) read payloads count).hearing claim)
      ((foldsOver (Salt := Salt) read payloads count).hearing claim) := by
  refine (handle_heard handles payloads layerLabel handleNode rfl rfl claim.2).bind ?_
  rintro _ _ ⟨rfl, salt, payload, rfl⟩
  refine (foldsAfter_inStep (Salt := Salt) read payloads handles count (claim, _)
    ⟨_, payload, rfl, Handles.holds_last claim.2 layerLabel salt payload⟩).map ?_
  rintro _ later ⟨rfl, accepts⟩
  exact ⟨rfl, fun output => and_congr_right' (accepts output)⟩

/-- **The ideal interaction of the description is inside the one over the callees' parts**, at
every count and claim. -/
theorem folds_inside (handles : HearsHandles read) (count : Nat) :
    ((foldsExport.names I read [count]).ideal Salt payloads).Inside
      (((foldsOver (Salt := Salt) read payloads count).observed
        (fun claim later => foldsLast count claim (foldsPackets count later))
          fun after => outputOf after.2.1).inFrame (fun claim => (claim, []))
        fun _ _ output => output) :=
  Exported.ideal_inside (exported := foldsExport) (sizes := [count]) Salt read payloads
    (part := foldsOver read payloads count)
    (next := fun claim later => foldsLast count claim (foldsPackets count later))
    (gives := fun after => outputOf after.2.1) fun claim => by
      refine (folds_root (Salt := Salt) read payloads handles count (claim, [])).trans
        (foldsOver_inStep (Salt := Salt) read payloads handles count (claim, [])) ?_
      rintro packet heard later ⟨rfl, judged⟩ ⟨rfl, accepts⟩ output accepted
      have both := (Exported.detailedAt_accepts (read := read) (exported := foldsExport)
        (sizes := [count]) (claim := (claim, [])) judged).mp accepted
      exact ⟨(accepts _).mp both.1, (Prod.mk.inj both.2).1⟩

end

end DemonstrandumTests.Source.Follows.Folds
