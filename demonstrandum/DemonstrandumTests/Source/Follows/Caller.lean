module

public import DemonstrandumTests.Support.Layers.Laws
public import Demonstrandum.Source.Follows.Ideal
public import DemonstrandumTests.Support.Claims
public import Demonstrandum.Source.Follows.Call
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Frame

/-!
# A call whose claim holds a handle

The callee (`probe`) has a handle for its claim: it hears no message, draws a position and asks
the message of the handle there. The caller (`caller`) hears the message and calls the callee at
its handle. The steps of both follow their parts by the rules, at the payloads heard:

- the callee from any claim whose handle the table holds (`probe_follows`), and from there its
  decision asks what is kept (`probe_root`);
- the caller from any table: the message that it hears is held at the call, so the call is one
  of a claim of that kind (`caller_follows`).

At the root the ideal decision of the caller, which the theory reads by position at the end,
accepts exactly where the message that the caller heard is zero at the position that the callee
drew (`caller_ideal`).
-/

namespace DemonstrandumTests.Source.Follows.Caller

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Layers

@[expose] public section

variable {I : Interpretation vocabulary} {Plain : Type} {Salt Payload : OracleLabel → Type}
  (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
  (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-! ## The callee -/

/-- The view of the callee's public verifier. -/
def probeView : View := ⟨[unit, handle], .mk
  [.draw position, .check 0 [] [2, 0], .shared (.compute unit (.tuple []))] [0, 0]⟩

/-- The view of no role of the callee. -/
def probeDecision : View := ⟨[handle], .mk
  [.given position, .check 0 [] [1, 0], .shared (.compute unit (.tuple []))] [0]⟩

theorem probe_view : probe.view [1] = .ok probeView := by rfl
theorem probe_decided : probe.view [] = .ok probeDecision := by rfl

/-- The check of the callee in hand. -/
def zeroAtR : Resolved := .mk zeroAt 0 [] [] [] []

/-- **The callee's check** at a handle and a position asks the message there and gives whether
the answer is zero. -/
theorem zeroAt_meaning (name : El I.carrier handleType) (place : Fin length) :
    meaning I zeroAtR [] [encode I.carrier handleType name, .nat place.val] =
      perform (queryNode name place) >>= fun answer =>
        pure (.bool (decide (answerNat answer = 0))) := by
  unfold zeroAtR
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  have holds : vocabulary.holds zeroAt.vocabulary = true := by decide +kernel
  rw [ite_eq_left_iff.mpr (fun no => absurd (by rw [holds]; rfl) no)]
  simp only [zeroAt, evalBody_mk, evalStatements_cons, evalStatement_op]
  unfold evalOperation
  simp only [DemonstrandumTests.Layers.query, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.mapM_nil, valuesAt, List.getElem?_cons_succ, List.getElem?_cons_zero,
    inScope, Quod.Datum.Bytes.ok_bind, List.map_nil, pure_bind, query_built]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  refine congrArg (perform (queryNode name place) >>= ·) (funext fun answer => ?_)
  have encoded : encode I.carrier (queryNode name place).reply answer =
      .nat (answerNat answer) := rfl
  have zero : (Val.nat <$> strict [] [] (NatExpr.literal 0) :
      Except Ending (Val I.carrier)) = .ok (.nat 0) := rfl
  simp only [encoded, evalStatement_compute, evalExpression, zero, valuesAt,
    List.getElem?_cons_succ, List.getElem?_cons_zero, inScope, Quod.Datum.Bytes.ok_bind, orEnd,
    pure_bind, List.mapM_nil]
  rw [equal_law I (answerNat answer) 0]
  simp only [orEnd, pure_bind, evalStatements_nil, inScope, List.getElem?_cons_zero]

/-- What the callee's check says of a handle and a position at a table: the message there is
zero at the position. -/
def Zero (handle place : Val I.carrier) (table : Handles OracleLabel (Salted Salt Payload)) :
    Prop :=
  ∃ (name : Nat) (payload : Payload layerLabel) (position : Fin length),
    handle = .handle layer.key [] [] name ∧ place = .nat position.val ∧
      Handles.Holds table layerLabel name payload ∧
      answerNat (payloads layerLabel payload (positionAt position)) = 0

theorem zero_iff {name : Nat} {payload : Payload layerLabel} (position : Fin length)
    {table : Handles OracleLabel (Salted Salt Payload)}
    (holds : Handles.Holds table layerLabel name payload) :
    Zero payloads (.handle layer.key [] [] name) (.nat position.val) table ↔
      answerNat (payloads layerLabel payload (positionAt position)) = 0 := by
  refine ⟨?_, fun zero => ⟨name, payload, position, rfl, rfl, holds, zero⟩⟩
  rintro ⟨name', payload', position', handles, places, holds', zero⟩
  cases handles
  obtain rfl : position = position' := Fin.ext (Val.nat.inj places)
  obtain rfl := holds.unique holds'
  exact zero

/-- **The callee's check judges the message that its handle names**, at any table that holds
it. -/
theorem zeroAt_judges (name : Nat) (payload : Payload layerLabel) (place : Fin length)
    (table : Handles OracleLabel (Salted Salt Payload))
    (holds : Handles.Holds table layerLabel name payload) :
    Judges (judgedBy I ((payloadsHeard Plain Salt payloads).answers table)
        (meaning I zeroAtR [] [.handle layer.key [] [] name, .nat place.val] >>= checked))
      (Zero payloads (.handle layer.key [] [] name) (.nat place.val) table) () := by
  rw [show meaning I zeroAtR [] [.handle layer.key [] [] name, .nat place.val] = _ from
    zeroAt_meaning ⟨name⟩ place, bind_assoc]
  simp only [pure_bind]
  rw [judgedBy_queryNode (known := (payloadsHeard Plain Salt payloads).answers table) ⟨name⟩ place
    (holds.answers payloads (positionAt place))
    fun answer => checked (.bool (decide (answerNat answer = 0)))]
  exact (checked_judges _ _).congr (decide_eq_true_iff.trans (zero_iff payloads place holds).symm)

/-- **The part of the callee**: a position, the check of the message at the claim's handle, and
the empty tuple. -/
def probePart : Part I (Heard Plain OracleLabel (Salted Salt Payload)) (Entry I Salt Payload)
    (Entry I Salt Payload × Unit × Entry I Salt Payload)
    ((Entry I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload) :=
  (valuePart fun claim => (payloadsHeard Plain Salt payloads).hearing claim.2
      (nodeHearing read positionNode)).seq (fun claim heard => (claim, heard)) <|
    (checkPart fun frame => Zero payloads frame.1.1 frame.2.1 frame.2.2).seq
      (fun frame _ => frame) <|
    valuePart fun frame => givenHearing (some (.tuple [], frame.2.2))

/-- The frame that the callee's part leaves. -/
abbrev probeNext (claim : Entry I Salt Payload)
    (heard : Entry I Salt Payload × Unit × Entry I Salt Payload) :
    (Entry I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload :=
  ((claim, heard.1), heard.2.2)

/-- **The steps of the callee follow its part from a claim whose handle the table holds.** -/
theorem probe_follows (name : Nat) (payload : Payload layerLabel)
    (table : Handles OracleLabel (Salted Salt Payload))
    (holds : Handles.Holds table layerLabel name payload) :
    FollowsAt (siteAt (Salt := Salt) read payloads probeLinked []) start start.with.with
      probeView.body.steps probeDecision.body.steps (probePart read payloads) probeNext
      (fun _ heard => [heard.1.1] ++ ([] ++ [])) (.handle layer.key [] [] name, table) := by
  refine FollowsAt.seq (others := probeView.body.steps.drop 1)
    (readers := probeDecision.body.steps.drop 1)
    (after := fun (frame : Entry I Salt Payload × Entry I Salt Payload)
      (rest : Unit × Entry I Salt Payload) => (frame, rest.2))
    (more := fun _ _ => [] ++ [])
    (FollowsAt.draw (siteAt (Salt := Salt) read payloads probeLinked []) start position positionNode
      (position_at _ _ _) _) fun _ first heard => ?_
  obtain ⟨_, _, rfl, place, rfl⟩ := (coin_drawn read (payloadsHeard Plain Salt payloads)
    positionNode rfl table).endAt _ heard
  refine FollowsAt.seq (after := fun (frame : Entry I Salt Payload × Entry I Salt Payload)
      (rest : Entry I Salt Payload) => (frame, rest)) (more := fun _ _ => [])
    (FollowsAt.check (siteAt (Salt := Salt) read payloads probeLinked []) start.with 0 []
      [2, 0] [1, 0] (fun frame => Zero payloads frame.1.1 frame.2.1 frame.2.2) _ ?_) fun _ _ _ => ?_
  · exact zeroAt_judges payloads name payload place table holds
  · exact FollowsAt.shared (siteAt (Salt := Salt) read payloads probeLinked []) start.with
      (.compute unit (.tuple [])) (.compute unit (.tuple [])) (fun _ => some (.tuple [])) _ rfl rfl

/-- The root of the callee, from a claim whose handle the table holds. -/
theorem probe_root (name : Nat) (payload : Payload layerLabel)
    (table : Handles OracleLabel (Salted Salt Payload))
    (holds : Handles.Holds table layerLabel name payload) :
    Hearing.InStep (fun packet heard =>
        packet = (.tuple [.tuple [heard.1.1], heard.2.2.1, .tuple [heard.2.2.1]], heard.2.2.2) ∧
        Judges (judgedBy I ((payloadsHeard Plain Salt payloads).answers packet.2)
            (linkedDecision I probeLinked [] (.handle layer.key [] [] name) (wireOf packet.1)))
          ((probePart (Salt := Salt) read payloads).accepts
            (.handle layer.key [] [] name, table) heard
            (probeNext (.handle layer.key [] [] name, table) heard)) heard.2.2.1)
      ((probeExport.detailedAt I read (payloadsHeard Plain Salt payloads) []).hearing
        (.handle layer.key [] [] name, table))
      ((probePart (Salt := Salt) read payloads).hearing (.handle layer.key [] [] name, table)) :=
  FollowsAt.exported (exported := probeExport) (sizes := []) probe_view probe_decided rfl
    (probe_follows (Salt := Salt) read payloads name payload table holds) rfl rfl rfl rfl
    (output := fun after => after.2.1) (kept := fun after => [after.2.1]) (fun _ => rfl)
    (fun _ => rfl) rfl (gives := fun after => after.2.1) (fun _ => rfl)

/-! ## The caller -/

/-- The view of the caller's public verifier: it hears the layer and calls the callee at the
handle that it heard. -/
def callerView : View := ⟨[unit, unit], .mk
  [.hearHandle layer.key ⟨[], []⟩,
    .invoke 0 [] [0, 1] 0 [1] [false, true] unit (.tuple [position]) [unit]] [1, 0]⟩

/-- The view of no role of the caller. -/
def callerDecision : View := ⟨[unit], .mk
  [.hearHandle layer.key ⟨[], []⟩,
    .invoke 0 [] [0, 1] 0 [] [false, false] unit (.tuple [position]) []] [0]⟩

theorem caller_view : caller.view [1] = .ok callerView := by rfl
theorem caller_decided : caller.view [] = .ok callerDecision := by rfl

/-- **The part of the caller**: the layer, and then the callee at its handle and at what is kept
after it. -/
def callerPart : Part I (Heard Plain OracleLabel (Salted Salt Payload)) (Entry I Salt Payload)
    (Entry I Salt Payload × Entry I Salt Payload)
    ((Entry I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload) :=
  (valuePart fun claim => (payloadsHeard Plain Salt payloads).hearing claim.2
      (nodeHearing read handleNode)).seq (fun claim heard => (claim, heard)) <|
    (probeExport.detailedAt I read (payloadsHeard Plain Salt payloads) []).inFrame
      (fun frame => (frame.2.1, frame.2.2)) fun frame packet _ => (frame, packet)

/-- **The steps of the caller follow its part**, from any claim and any table: the message that
the callee asks is the one that the caller heard. -/
theorem caller_follows (handles : HearsHandles read) (claim : Entry I Salt Payload) :
    FollowsAt (siteAt (Salt := Salt) read payloads callerLinked []) start
      (start.with.called 1) callerView.body.steps callerDecision.body.steps
      (callerPart read payloads) (fun claim heard => ((claim, heard.1), heard.2))
      (fun _ heard => [heard.1.1] ++ [wireOf heard.2.1]) claim := by
  refine FollowsAt.seq (others := callerView.body.steps.drop 1)
    (readers := callerDecision.body.steps.drop 1)
    (after := fun (frame : Entry I Salt Payload × Entry I Salt Payload)
      (rest : Entry I Salt Payload) => (frame, rest))
    (more := fun _ rest => [wireOf rest.1])
    (FollowsAt.hearHandle (siteAt (Salt := Salt) read payloads callerLinked []) start layer.key
      ⟨[], []⟩ handleNode (handle_at _ _ _) _) fun _ message heard => ?_
  obtain ⟨_, _, rfl, salt, payload, rfl⟩ := (handle_heard handles payloads layerLabel handleNode rfl
    rfl claim.2).endAt _ heard
  have held := Handles.holds_last claim.2 layerLabel salt payload
  have root := probe_root (Salt := Salt) read payloads _ payload _ held
  exact FollowsAt.linked (siteAt (Salt := Salt) read payloads callerLinked []) start.with caller 0
    [] [] [] [] [(probeLinked, [])] [] rfl rfl rfl 0 [] [0, 1] 0 [1] [false, true] unit
    (.tuple [position]) [unit] [0, 1] 0 [] [false, false] unit (.tuple [position]) []
    probeExport [] [] [] (fun frame => frame.2.1) _ rfl rfl rfl rfl rfl rfl rfl rfl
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

/-- The callee's part accepts, at the frame that it leaves, where the check holds. -/
theorem probePart_accepts (claim : Entry I Salt Payload)
    (heard : Entry I Salt Payload × Unit × Entry I Salt Payload) :
    (probePart read payloads).accepts claim heard (probeNext claim heard) ↔
      Zero payloads claim.1 heard.1.1 heard.1.2 := by
  simp [probePart, Interaction.seq, valuePart, checkPart]

/-- What the run of the callee returns from a claim whose handle the table holds, and when its
decision accepts: the position, the empty tuple as its output, and what was kept. -/
theorem probe_ends (name : Nat) (payload : Payload layerLabel)
    (table : Handles OracleLabel (Salted Salt Payload))
    (holds : Handles.Holds table layerLabel name payload) :
    Hearing.InStep (fun packet (_ : Entry I Salt Payload × Unit × Entry I Salt Payload) =>
        ∃ place : Fin length,
          packet = (.tuple [.tuple [.nat place.val], .tuple [], .tuple [.tuple []]], table) ∧
          ∀ output, (probeExport.detailedAt I read (payloadsHeard Plain Salt payloads) []).accepts
              (.handle layer.key [] [] name, table) packet output ↔
            answerNat (payloads layerLabel payload (positionAt place)) = 0 ∧
              output = (.tuple [], table))
      ((probeExport.detailedAt I read (payloadsHeard Plain Salt payloads) []).hearing
        (.handle layer.key [] [] name, table))
      ((probePart (Salt := Salt) read payloads).hearing (.handle layer.key [] [] name, table)) := by
  have drawn : Hearing.InStep (fun heard other => heard = other ∧ ∃ place : Fin length,
        heard = ((.nat place.val, table), (), (.tuple [], table)))
      ((probePart (Salt := Salt) read payloads).hearing (.handle layer.key [] [] name, table))
      ((probePart (Salt := Salt) read payloads).hearing (.handle layer.key [] [] name, table)) := by
    refine (coin_drawn read (payloadsHeard Plain Salt payloads) positionNode rfl table).bind ?_
    rintro _ _ ⟨rfl, place, rfl⟩
    exact .done ⟨rfl, place, rfl⟩
  refine (probe_root read payloads name payload table holds).trans drawn ?_
  rintro packet heard _ ⟨rfl, judged⟩ ⟨rfl, place, rfl⟩
  refine ⟨place, rfl, fun output => ?_⟩
  refine (Exported.detailedAt_accepts (read := read) (exported := probeExport) (sizes := [])
    (claim := (.handle layer.key [] [] name, table)) judged).trans ?_
  exact and_congr_left' ((probePart_accepts read payloads _ _).trans
    (zero_iff payloads place holds))

/-- One result kept of a packet is one value. -/
theorem result_one (packet : Val I.carrier) : ∃ value, resultsAt 1 packet = [value] := ⟨_, rfl⟩

/-- The root of the caller at the payloads heard, from any claim and table. -/
theorem caller_root (handles : HearsHandles read) (claim : Entry I Salt Payload) :
    Hearing.InStep (fun packet heard =>
        packet = (.tuple [.tuple ([heard.1.1] ++ [wireOf heard.2.1]), outputOf heard.2.1,
          .tuple (resultsAt 1 heard.2.1)], heard.2.2) ∧
        Judges (judgedBy I ((payloadsHeard Plain Salt payloads).answers packet.2)
            (linkedDecision I callerLinked [] claim.1 (wireOf packet.1)))
          ((callerPart (Salt := Salt) read payloads).accepts claim heard
            ((claim, heard.1), heard.2)) (outputOf heard.2.1))
      ((callerExport.detailedAt I read (payloadsHeard Plain Salt payloads) []).hearing claim)
      ((callerPart (Salt := Salt) read payloads).hearing claim) := by
  exact FollowsAt.exported (exported := callerExport) (sizes := []) caller_view
    caller_decided rfl (caller_follows (Salt := Salt) read payloads handles claim) rfl rfl
    rfl rfl (output := fun after => outputOf after.2.1) (kept := fun after => resultsAt 1 after.2.1)
    (fun after => by
      obtain ⟨value, same⟩ := result_one after.2.1
      simp [Frame.called, same])
    (fun after => by
      obtain ⟨value, same⟩ := result_one after.2.1
      simp [Frame.called, same, valuesAt])
    rfl (gives := fun after => outputOf after.2.1) (fun _ => rfl)

/-- **The ideal interaction of the caller**: at every end that a path reaches, the packet holds
the message at name zero and the position that the callee drew, and the ideal decision, which
reads the payloads by position in the table of the whole run, accepts exactly where that message
is zero at that position. -/
theorem caller_ideal (handles : HearsHandles read) (claim : Val I.carrier)
    {path : Path (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf vocabulary)
      (CoinOf I)}
    {packet : Entry I Salt Payload}
    (reached : (((callerExport.names I read []).ideal Salt payloads).hearing claim).advance path =
      some (.done packet)) :
    ∃ salt payload, ∃ place : Fin length,
      packet = (.tuple [.tuple [.handle layer.key [] [] 0, .tuple [.nat place.val]], .tuple [],
        .tuple [.tuple []]], [⟨layerLabel, salt, payload⟩]) ∧
      ∀ output, ((callerExport.names I read []).ideal Salt payloads).accepts claim packet output ↔
        answerNat (payloads layerLabel payload (positionAt place)) = 0 ∧ output = .tuple [] := by
  rw [Exported.ideal_hearing] at reached
  have root := caller_root (Salt := Salt) read payloads handles (claim, [])
  have ends : Hearing.InStep (fun heard (_ : Entry I Salt Payload × _) =>
        ∃ salt payload, ∃ place : Fin length,
          heard = ((.handle layer.key [] [] 0, [⟨layerLabel, salt, payload⟩]),
            (.tuple [.tuple [.nat place.val], .tuple [], .tuple [.tuple []]],
              [⟨layerLabel, salt, payload⟩])) ∧
          ((∃ output, (probeExport.detailedAt I read (payloadsHeard Plain Salt payloads) []).accepts
              (.handle layer.key [] [] 0, [⟨layerLabel, salt, payload⟩]) heard.2 output) ↔
            answerNat (payloads layerLabel payload (positionAt place)) = 0))
      ((callerPart (Salt := Salt) read payloads).hearing (claim, []))
      (((payloadsHeard Plain Salt payloads).hearing [] (nodeHearing read handleNode)).bind
        fun heard => ((probePart (Salt := Salt) read payloads).hearing heard).map
          fun later => (heard, later)) := by
    refine (handle_heard handles payloads layerLabel handleNode rfl rfl []).bind ?_
    rintro _ _ ⟨rfl, salt, payload, rfl⟩
    refine (probe_ends read payloads 0 payload [⟨layerLabel, salt, payload⟩] ⟨salt, rfl⟩).map ?_
    rintro _ _ ⟨place, rfl, accepts⟩
    refine ⟨salt, payload, place, rfl, ?_⟩
    simp only [accepts]
    simp
  obtain ⟨heard, along, rfl, judged⟩ := root.swap.endAt path reached
  obtain ⟨salt, payload, place, rfl, accepts⟩ := ends.endsWith along
  refine ⟨salt, payload, place, rfl, fun output => ?_⟩
  refine (Exported.ideal_accepts Salt read payloads callerExport [] claim output _).trans
    ((Exported.detailedAt_accepts (read := read) (exported := callerExport) (sizes := [])
      (claim := (claim, [])) judged).trans ?_)
  refine and_congr (Iff.trans ?_ accepts) (Prod.mk_inj.trans (and_iff_left rfl))
  simp [callerPart, Interaction.seq, valuePart, Interaction.inFrame]

/-! ## Over the callee's part

The callee's interaction is the linked one, whose decision has a verdict only where the handle of
its claim is held. Its part has one at every claim and gives one output at each. So the caller is
put over the part, by the theory's rule of a child in a frame at one claim: evidence for the
callee is owed of its part. -/

/-- The packet of the callee's run at what its part heard. -/
abbrev probePacket (heard : Entry I Salt Payload × Unit × Entry I Salt Payload) :
    Entry I Salt Payload :=
  (.tuple [.tuple [heard.1.1], heard.2.2.1, .tuple [heard.2.2.1]], heard.2.2.2)

/-- The callee's part closed by its output and what it keeps. -/
abbrev probeClosed : Interaction (Heard Plain OracleLabel (Salted Salt Payload))
    (CoinTypeOf vocabulary) (CoinOf I) (Entry I Salt Payload)
    (Entry I Salt Payload × Unit × Entry I Salt Payload) (Entry I Salt Payload) :=
  (probePart (Salt := Salt) read payloads).observed probeNext fun after => after.2

/-- The callee's part gives one output at every claim, held or not. -/
theorem probeClosed_selects :
    (probeClosed (Salt := Salt) read payloads).Selects fun _ heard => heard.2.2 := by
  rintro claim path heard result - ⟨-, rfl⟩
  rfl

/-- **A call at a handle that is held is the callee's part in the caller's frame.** -/
theorem call_over_part (name : Nat) (payload : Payload layerLabel)
    (frame : Entry I Salt Payload × Entry I Salt Payload)
    (claimed : frame.2.1 = .handle layer.key [] [] name)
    (holds : Handles.Holds frame.2.2 layerLabel name payload) :
    ((probeExport.detailedAt I read (payloadsHeard Plain Salt payloads) []).inFrame
        (fun frame : Entry I Salt Payload × Entry I Salt Payload => frame.2)
        fun frame packet _ => (frame, packet)).AgreeAt frame
      ((probeClosed (Salt := Salt) read payloads).inFrame (fun frame => frame.2)
        fun frame heard _ => (frame, probePacket heard)) := by
  obtain ⟨first, handle, table⟩ := frame
  obtain rfl : handle = _ := claimed
  refine Interaction.inFrame_agreeAt (probe_root (Salt := Salt) read payloads name payload table
    holds) (fun packet heard both output => ?_) fun packet heard both _ => by rw [both.1]
  obtain ⟨rfl, judged⟩ := both
  exact Exported.detailedAt_accepts judged

/-- **The caller over the callee's part**: the message, and then the part at its handle. -/
def callerOver : Part I (Heard Plain OracleLabel (Salted Salt Payload)) (Entry I Salt Payload)
    (Entry I Salt Payload × Entry I Salt Payload × Unit × Entry I Salt Payload)
    ((Entry I Salt Payload × Entry I Salt Payload) × Entry I Salt Payload) :=
  (valuePart fun claim => (payloadsHeard Plain Salt payloads).hearing claim.2
      (nodeHearing read handleNode)).seq (fun claim heard => (claim, heard)) <|
    (probeClosed (Salt := Salt) read payloads).inFrame (fun frame => frame.2)
      fun frame heard _ => (frame, probePacket heard)

/-- The caller's part and the caller over the callee's part hear in step and accept alike, from
any claim: the handle called is held at every end. -/
theorem callerOver_inStep (handles : HearsHandles read) (claim : Entry I Salt Payload) :
    Hearing.InStep (fun heard later => heard = (later.1, probePacket later.2) ∧
        ∀ output, (callerPart (Salt := Salt) read payloads).accepts claim heard output ↔
          (callerOver (Salt := Salt) read payloads).accepts claim later output)
      ((callerPart (Salt := Salt) read payloads).hearing claim)
      ((callerOver (Salt := Salt) read payloads).hearing claim) := by
  refine (handle_heard handles payloads layerLabel handleNode rfl rfl claim.2).bind ?_
  rintro _ _ ⟨rfl, salt, payload, rfl⟩
  refine (probe_root (Salt := Salt) read payloads claim.2.length payload _
    (Handles.holds_last claim.2 layerLabel salt payload)).map ?_
  rintro packet later ⟨rfl, judged⟩
  exact ⟨rfl, fun output => and_congr_right' (exists_congr fun result =>
    and_congr_left' (Exported.detailedAt_accepts judged))⟩

/-- **The ideal interaction of the caller is inside the one over the callee's part**, at every
claim. -/
theorem caller_inside (handles : HearsHandles read) :
    ((callerExport.names I read []).ideal Salt payloads).Inside
      (((callerOver (Salt := Salt) read payloads).observed
        (fun claim later => ((claim, later.1), probePacket later.2))
          fun after => outputOf after.2.1).inFrame (fun claim => (claim, []))
        fun _ _ output => output) :=
  Exported.ideal_inside (exported := callerExport) (sizes := []) Salt read payloads
    (part := callerOver read payloads)
    (next := fun claim later => ((claim, later.1), probePacket later.2))
    (gives := fun after => outputOf after.2.1) fun claim => by
      refine (caller_root (Salt := Salt) read payloads handles (claim, [])).trans
        (callerOver_inStep (Salt := Salt) read payloads handles (claim, [])) ?_
      rintro packet heard later ⟨rfl, judged⟩ ⟨rfl, accepts⟩ output accepted
      have both := (Exported.detailedAt_accepts (read := read) (exported := callerExport)
        (sizes := []) (claim := (claim, [])) judged).mp accepted
      exact ⟨(accepts _).mp both.1, (Prod.mk.inj both.2).1⟩

end

end DemonstrandumTests.Source.Follows.Caller
