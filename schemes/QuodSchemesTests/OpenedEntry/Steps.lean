module

public import Demonstrandum.Source.Follows.Ideal
public import DemonstrandumTests.Support.Claims
public import Demonstrandum.Source.Follows.Messages
public import QuodSchemes.OpenedEntry.Evidence
import Demonstrandum.Bridge.Line.HeardValues
import Demonstrandum.Bridge.Line.LineReader
import Demonstrandum.Bridge.Program.Reading
import Demonstrandum.Semantics.Value

/-!
# The scheme of one oracle message, through the rules

The opening of an entry (`QuodSchemes.OpenedEntry`) hears one oracle message outside any loop.
Its ideal hearing and acceptance are derived here from its two views by the rules of steps, at
the payloads heard: the message that the check asks is the one kept at its frame
(`opening_ideal`, at every reader that hears handles). At the reader of chunks, that interaction
is in step with the one that the scheme states of its own programs, and the two accept alike
(`opening_names`).
-/

namespace QuodSchemesTests.OpenedEntry.Steps

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol

@[expose] public section

variable {I : Interpretation vocabulary}

/-- The view of the opening's public verifier. -/
def verifierView : View := ⟨[unit, .bool], .mk
    [.hearHandle entries.key ⟨[], []⟩, .draw position, .draw position, .draw target,
      .check 0 [] [3, 2, 1, 0, 5], .shared (.compute unit (.tuple []))] [0, 0]⟩

/-- The view of no role of the opening. -/
def decisionView : View := ⟨[.bool], .mk
    [.hearHandle entries.key ⟨[], []⟩, .given position, .given position, .given target,
      .check 0 [] [3, 2, 1, 0, 4], .shared (.compute unit (.tuple []))] [0]⟩

theorem opening_decided : opening.view [] = .ok decisionView := rfl

variable {Plain : Type} {Salt Payload : OracleLabel → Type}
  (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
  (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-- What the check asks of what is kept: the message at the handle, at the sum of the two
positions, passes. -/
def Opens (claim handle first second drawn : Val I.carrier)
    (table : Handles OracleLabel (Salted Salt Payload)) : Prop :=
  ∃ (stated : Bool) (name : Nat) (payload : Payload entriesLabel) (left right : Fin length)
    (target : Fin size),
    claim = .bool stated ∧ handle = .handle entries.key [] [] name ∧ first = .nat left.val ∧
      second = .nat right.val ∧ drawn = .nat target.val ∧
      Handles.Holds table entriesLabel name payload ∧
      passes (answerNat (payloads entriesLabel payload (positionAt (left + right)))) target
        stated = true

/-- At the values of a reached frame, the check asks the payload that the table holds. -/
theorem opens_iff (stated : Bool) {name : Nat} {payload : Payload entriesLabel}
    (left right : Fin length) (drawn : Fin size)
    {table : Handles OracleLabel (Salted Salt Payload)}
    (holds : Handles.Holds table entriesLabel name payload) :
    Opens payloads (.bool stated) (.handle entries.key [] [] name) (.nat left.val)
        (.nat right.val) (.nat drawn.val) table ↔
      passes (answerNat (payloads entriesLabel payload (positionAt (left + right)))) drawn
        stated = true := by
  refine ⟨?_, fun passed => ⟨stated, name, payload, left, right, drawn, rfl, rfl, rfl, rfl, rfl,
    holds, passed⟩⟩
  rintro ⟨stated', name', payload', left', right', drawn', claims, handles, firsts, seconds,
    drawns, holds', passed⟩
  cases claims
  cases handles
  obtain rfl : left = left' := Fin.ext (Val.nat.inj firsts)
  obtain rfl : right = right' := Fin.ext (Val.nat.inj seconds)
  obtain rfl : drawn = drawn' := Fin.ext (Val.nat.inj drawns)
  obtain rfl := holds.unique holds'
  exact passed

/-- A query of the check that has an answer goes on at the answer. -/
theorem judgedBy_queryNode {α : Type} {known : Known I} (name : El I.carrier handleType)
    (place : Fin length) {answer : AnswerOf I entriesLabel}
    (answered : known ⟨entriesLabel, name.name, positionAt place⟩ = some answer)
    (rest : El I.carrier (queryNode name place).reply → Process I α) :
    judgedBy I known (perform (queryNode name place) >>= rest) =
      judgedBy I known (rest answer) := by
  apply OptionT.ext
  show simulateQ known (decidingAt I (queryNode name place) fun answer =>
    decidingOf I (rest answer)).run = _
  rw [decidingAt_queryNode]
  exact simulateQ_asked answered _

/-- **The check judges the message kept at its handle.** -/
theorem check_judges (environment : Environment I)
    (slots : environment.slots = meanings I [] [(acceptsR, [])])
    (stated : Bool) (name : Nat) (payload : Payload entriesLabel) (left right : Fin length)
    (drawn : Fin size) (table : Handles OracleLabel (Salted Salt Payload))
    (holds : Handles.Holds table entriesLabel name payload) :
    Judges (judgedBy I ((payloadsHeard Plain Salt payloads).answers table)
        (callMeaning environment [] [] [.nat drawn.val, .nat right.val, .nat left.val,
          .handle entries.key [] [] name, .bool stated] 0 [] [3, 2, 1, 0, 4] >>= checked))
      (Opens payloads (.bool stated) (.handle entries.key [] [] name) (.nat left.val)
        (.nat right.val) (.nat drawn.val) table) () := by
  have called : callMeaning environment [] [] [.nat drawn.val, .nat right.val, .nat left.val,
      .handle entries.key [] [] name, .bool stated] 0 [] [3, 2, 1, 0, 4] =
      meaning I acceptsR [] [encode I.carrier handleType ⟨name⟩, .nat left.val, .nat right.val,
        .nat drawn.val, .bool stated] := by
    unfold callMeaning
    rw [slots]
    rfl
  rw [called.trans (accepts_meaning stated ⟨name⟩ left right drawn), bind_assoc]
  have asked := judgedBy_queryNode (known := (payloadsHeard Plain Salt payloads).answers table)
    ⟨name⟩ (left + right) (holds.answers payloads (positionAt (left + right)))
    fun answer => checked (.bool (passes (replyNat answer) drawn stated))
  simp only [pure_bind]
  rw [asked]
  exact (checked_judges _ _).congr (opens_iff payloads stated left right drawn holds).symm

/-! ## The part -/

/-- The site of the opening at the payloads heard. -/
abbrev site : Site I (Heard Plain OracleLabel (Name OracleLabel))
    (Heard Plain OracleLabel (Salted Salt Payload)) (Handles OracleLabel (Salted Salt Payload)) :=
  siteOf I read (payloadsHeard Plain Salt payloads) openingLinked []

/-- The frame of the start: the claim and the witness of the verifier. -/
def start (Kept : Type) : Frame I Kept (Val I.carrier × Kept) :=
  ⟨fun claim => [.tuple [], claim.1], fun claim => [claim.1], Prod.snd⟩

/-- The heard values of the part: the handle, the two positions and the natural, each with what
is kept after it, and the output with what is kept. -/
abbrev Heards (I : Interpretation vocabulary) (Kept : Type) :=
  (Val I.carrier × Kept) × (Val I.carrier × Kept) × (Val I.carrier × Kept) ×
    (Val I.carrier × Kept) × Unit × (Val I.carrier × Kept)

/-- The frame after the part: the claim and the values, each under the ones before. -/
abbrev OpenedFrame (I : Interpretation vocabulary) (Kept : Type) :=
  ((((Val I.carrier × Kept) × (Val I.carrier × Kept)) × (Val I.carrier × Kept)) ×
    (Val I.carrier × Kept)) × (Val I.carrier × Kept)

/-- A step that hears or draws, as a part. -/
abbrev heardPart {Before : Type}
    (kept : Before → Handles OracleLabel (Salted Salt Payload)) (operation : Operation I) :=
  valuePart fun frame : Before => (payloadsHeard Plain Salt payloads).hearing (kept frame)
    (nodeHearing read operation)

/-- The condition of the told check at a frame. -/
def opensAt (frame : OpenedFrame I (Handles OracleLabel (Salted Salt Payload))) : Prop :=
  Opens payloads frame.1.1.1.1.1 frame.1.1.1.2.1 frame.1.1.2.1 frame.1.2.1 frame.2.1 frame.2.2

/-- **The part of the opening**: the message, the two positions, the natural, the check of the
message kept, and the empty tuple. -/
def openedPart : Part I (Heard Plain OracleLabel (Salted Salt Payload))
    (Val I.carrier × Handles OracleLabel (Salted Salt Payload))
    (Heards I (Handles OracleLabel (Salted Salt Payload)))
    (OpenedFrame I (Handles OracleLabel (Salted Salt Payload)) ×
      (Val I.carrier × Handles OracleLabel (Salted Salt Payload))) :=
  (heardPart read payloads Prod.snd handleNode).seq (fun frame heard => (frame, heard)) <|
  (heardPart read payloads (fun frame => frame.2.2) positionNode).seq
    (fun frame heard => (frame, heard)) <|
  (heardPart read payloads (fun frame => frame.2.2) positionNode).seq
    (fun frame heard => (frame, heard)) <|
  (heardPart read payloads (fun frame => frame.2.2) targetNode).seq
    (fun frame heard => (frame, heard)) <|
  (checkPart (opensAt payloads)).seq (fun frame _ => frame) <|
  valuePart fun frame => givenHearing (some (.tuple [], frame.2.2))

/-- The frame that the part leaves. -/
abbrev openedNext {Kept : Type} (claim : Val I.carrier × Kept) (heard : Heards I Kept) :
    OpenedFrame I Kept × (Val I.carrier × Kept) :=
  ((((((claim, heard.1), heard.2.1), heard.2.2.1), heard.2.2.2.1)), heard.2.2.2.2.2)

/-- **The steps of the opening follow its part**, from a Boolean claim and any table. -/
theorem opening_follows (handles : HearsHandles read) (stated : Bool)
    (table : Handles OracleLabel (Salted Salt Payload)) :
    FollowsAt (site (Salt := Salt) read payloads) (start _) (start _).with.with.with.with.with
      verifierView.body.steps decisionView.body.steps (openedPart read payloads) openedNext
      (fun _ heard => [heard.1.1] ++ ([heard.2.1.1] ++ ([heard.2.2.1.1] ++ ([heard.2.2.2.1.1] ++
        ([] ++ []))))) (.bool stated, table) := by
  let Entry := Val I.carrier × Handles OracleLabel (Salted Salt Payload)
  refine FollowsAt.seq (others := verifierView.body.steps.drop 1)
    (readers := decisionView.body.steps.drop 1)
    (after := fun (frame : Entry × Entry) rest => openedNext frame.1 (frame.2, rest))
    (more := fun _ rest => [rest.1.1] ++ ([rest.2.1.1] ++ ([rest.2.2.1.1] ++ ([] ++ []))))
    (FollowsAt.hearHandle (site (Salt := Salt) read payloads) (start _) entries.key ⟨[], []⟩
      handleNode (handle_at _ _) _) fun _ message heard => ?_
  obtain ⟨salt, payload, rfl⟩ := (handle_heard handles payloads entriesLabel handleNode rfl rfl
    table).ended heard
  have held := Handles.holds_last table entriesLabel salt payload
  generalize table ++ [⟨entriesLabel, salt, payload⟩] = after at held
  refine FollowsAt.seq (others := verifierView.body.steps.drop 2)
    (readers := decisionView.body.steps.drop 2)
    (after := fun (frame : (Entry × Entry) × Entry) rest =>
      openedNext frame.1.1 (frame.1.2, frame.2, rest))
    (more := fun _ rest => [rest.1.1] ++ ([rest.2.1.1] ++ ([] ++ [])))
    (FollowsAt.draw (site (Salt := Salt) read payloads) _ position positionNode
      (position_at _ _) _) fun _ first heard => ?_
  obtain ⟨left, rfl⟩ := (coin_drawn read (payloadsHeard Plain Salt payloads) positionNode rfl
    after).ended heard
  refine FollowsAt.seq (others := verifierView.body.steps.drop 3)
    (readers := decisionView.body.steps.drop 3)
    (after := fun (frame : ((Entry × Entry) × Entry) × Entry) rest =>
      openedNext frame.1.1.1 (frame.1.1.2, frame.1.2, frame.2, rest))
    (more := fun _ rest => [rest.1.1] ++ ([] ++ []))
    (FollowsAt.draw (site (Salt := Salt) read payloads) _ position positionNode
      (position_at _ _) _) fun _ second heard => ?_
  obtain ⟨right, rfl⟩ := (coin_drawn read (payloadsHeard Plain Salt payloads) positionNode rfl
    after).ended heard
  refine FollowsAt.seq (others := verifierView.body.steps.drop 4)
    (readers := decisionView.body.steps.drop 4)
    (after := fun (frame : (((Entry × Entry) × Entry) × Entry) × Entry) (rest : Unit × Entry) =>
      (frame, rest.2)) (more := fun _ _ => [] ++ [])
    (FollowsAt.draw (site (Salt := Salt) read payloads) _ target targetNode
      (target_at _ _) _) fun _ last heard => ?_
  obtain ⟨drawn, rfl⟩ := (coin_drawn read (payloadsHeard Plain Salt payloads) targetNode rfl
    after).ended heard
  refine FollowsAt.seq
    (after := fun (frame : (((Entry × Entry) × Entry) × Entry) × Entry) (rest : Entry) =>
      (frame, rest)) (more := fun _ _ => [])
    (FollowsAt.check (site (Salt := Salt) read payloads) (start _).with.with.with.with 0 []
      [3, 2, 1, 0, 5] [3, 2, 1, 0, 4] (opensAt payloads) _ ?_) fun _ _ _ => ?_
  · exact check_judges payloads _ rfl stated _ payload left right drawn after held
  · exact FollowsAt.shared (site (Salt := Salt) read payloads) (start _).with.with.with.with
      (.compute unit (.tuple [])) (.compute unit (.tuple [])) (fun _ => some (.tuple [])) _ rfl rfl

/-- What the opening hears from a table that is empty: the message at name zero, two positions
and a natural, and the table of that message throughout. -/
theorem openedPart_ends (handles : HearsHandles read) (claim : Val I.carrier) :
    Hearing.InStep (fun heard other => heard = other ∧
        ∃ salt payload, ∃ left right : Fin length, ∃ drawn : Fin size,
          heard = ((.handle entries.key [] [] 0, [⟨entriesLabel, salt, payload⟩]),
            (.nat left.val, [⟨entriesLabel, salt, payload⟩]),
            (.nat right.val, [⟨entriesLabel, salt, payload⟩]),
            (.nat drawn.val, [⟨entriesLabel, salt, payload⟩]), (),
            (.tuple [], [⟨entriesLabel, salt, payload⟩])))
      ((openedPart (Salt := Salt) read payloads).hearing (claim, []))
      ((openedPart (Salt := Salt) read payloads).hearing (claim, [])) := by
  refine (handle_heard handles payloads entriesLabel handleNode rfl rfl []).bind ?_
  rintro _ _ ⟨rfl, salt, payload, rfl⟩
  refine Hearing.InStep.map (related := fun heard other => heard = other ∧
    ∃ left right : Fin length, ∃ drawn : Fin size, heard =
      ((.nat left.val, [⟨entriesLabel, salt, payload⟩]),
        (.nat right.val, [⟨entriesLabel, salt, payload⟩]),
        (.nat drawn.val, [⟨entriesLabel, salt, payload⟩]), (),
        (.tuple [], [⟨entriesLabel, salt, payload⟩]))) ?_ ?_
  · refine (coin_drawn read (payloadsHeard Plain Salt payloads) positionNode rfl _).bind ?_
    rintro _ _ ⟨rfl, left, rfl⟩
    refine Hearing.InStep.map (related := fun heard other => heard = other ∧
      ∃ right : Fin length, ∃ drawn : Fin size, heard =
        ((.nat right.val, [⟨entriesLabel, salt, payload⟩]),
          (.nat drawn.val, [⟨entriesLabel, salt, payload⟩]), (),
          (.tuple [], [⟨entriesLabel, salt, payload⟩]))) ?_ ?_
    · refine (coin_drawn read (payloadsHeard Plain Salt payloads) positionNode rfl _).bind ?_
      rintro _ _ ⟨rfl, right, rfl⟩
      refine Hearing.InStep.map (related := fun heard other => heard = other ∧
        ∃ drawn : Fin size, heard = ((.nat drawn.val, [⟨entriesLabel, salt, payload⟩]), (),
          (.tuple [], [⟨entriesLabel, salt, payload⟩]))) ?_ ?_
      · refine (coin_drawn read (payloadsHeard Plain Salt payloads) targetNode rfl _).bind ?_
        rintro _ _ ⟨rfl, drawn, rfl⟩
        exact .done ⟨rfl, drawn, rfl⟩
      · rintro _ _ ⟨rfl, drawn, rfl⟩
        exact ⟨rfl, right, drawn, rfl⟩
    · rintro _ _ ⟨rfl, right, drawn, rfl⟩
      exact ⟨rfl, left, right, drawn, rfl⟩
  · rintro _ _ ⟨rfl, left, right, drawn, rfl⟩
    exact ⟨rfl, salt, payload, left, right, drawn, rfl⟩

/-- The part accepts, at the frame that it leaves, where the check holds. -/
theorem openedPart_accepts (claim : Val I.carrier × Handles OracleLabel (Salted Salt Payload))
    (heard : Heards I (Handles OracleLabel (Salted Salt Payload))) :
    (openedPart read payloads).accepts claim heard (openedNext claim heard) ↔
      opensAt payloads (openedNext claim heard).1 := by
  simp [openedPart, Interaction.seq, valuePart, checkPart]

/-- **The ideal interaction of the opening, through the rules**: at every end that a path
reaches, the packet holds the message at name zero, the two positions and the natural, and the
ideal decision accepts exactly where the message heard passes at the sum of the positions, and
then with the empty tuple. -/
theorem opening_ideal (handles : HearsHandles read) (stated : Bool)
    {path : Path (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf vocabulary)
      (CoinOf I)}
    {packet : Val I.carrier × Handles OracleLabel (Salted Salt Payload)}
    (reached : (((openingExport.names I read []).ideal Salt payloads).hearing
      (.bool stated)).advance path = some (.done packet)) :
    ∃ salt payload, ∃ left right : Fin length, ∃ drawn : Fin size,
      packet = (.tuple [.tuple [.handle entries.key [] [] 0, .nat left.val, .nat right.val,
          .nat drawn.val], .tuple [], .tuple [.tuple []]], [⟨entriesLabel, salt, payload⟩]) ∧
      ∀ output, ((openingExport.names I read []).ideal Salt payloads).accepts (.bool stated)
          packet output ↔
        passes (answerNat (payloads entriesLabel payload (positionAt (left + right)))) drawn
          stated = true ∧ output = .tuple [] := by
  rw [Exported.ideal_hearing] at reached
  have root := FollowsAt.exported (exported := openingExport) (sizes := []) opening_view
    opening_decided rfl (opening_follows (Salt := Salt) read payloads handles stated []) rfl rfl
    rfl rfl (output := fun after => after.2.1) (kept := fun after => [after.2.1]) (fun _ => rfl)
    (fun _ => rfl) rfl (gives := fun after => after.2.1) (fun _ => rfl)
  obtain ⟨heard, along, rfl, judged⟩ := root.swap.endAt path reached
  obtain ⟨salt, payload, left, right, drawn, rfl⟩ :=
    (openedPart_ends read payloads handles (.bool stated)).ended along
  refine ⟨salt, payload, left, right, drawn, rfl, fun output => ?_⟩
  rw [Exported.ideal_accepts, Exported.detailedAt_accepts judged]
  refine (and_congr (openedPart_accepts read payloads _ _) (Prod.mk_inj.trans
    (and_iff_left rfl))).trans (and_congr_left' ?_)
  exact opens_iff payloads stated left right drawn ⟨salt, rfl⟩

/-- The reader of chunks of a line hears handles: a plain chunk reads as none, and a commitment
as one only at its label. -/
theorem heardChunk_hears {v : Vocabulary} {I : Interpretation v} (profile : Nat) :
    HearsHandles (QuodLibrary.Provider.heardChunk I profile) := by
  intro label heard value found
  cases heard with
  | plain chunk =>
    rw [QuodLibrary.Provider.heardChunk_handle I profile label _ (by simp [Heard.kind])] at found
    cases found
  | oracle other name =>
    by_cases same : other = label
    · subst same
      have named : QuodLibrary.Provider.heardChunk I profile (handleOf other) (.oracle other name) =
          some (show Handle _ _ _ from ⟨name⟩) :=
        decode_encode I.carrier (handleOf other) (show Handle _ _ _ from ⟨name⟩)
      cases named.symm.trans found
      rfl
    · rw [QuodLibrary.Provider.heardChunk_handle I profile label _
        (by simpa [Heard.kind] using same)] at found
      cases found

/-- That reader hears plain values: at a type that is no handle's a commitment reads as nothing. -/
theorem heardChunk_plain {v : Vocabulary} {I : Interpretation v} (profile : Nat) :
    HearsPlain (QuodLibrary.Provider.heardChunk I profile) := by
  intro type heard value other found
  cases heard with
  | plain chunk => exact ⟨chunk, rfl⟩
  | oracle label name =>
    exact absurd (decode_handle type (by
      rw [show decode I.carrier type _ = some value from found]; rfl)) (other label)

/-! ## The scheme's own interaction at names -/

section Names

open QuodLibrary.Provider QuodSchemes.OpenedEntry.Evidence

/-- The message of the opening at the reader of chunks is the handle that the scheme's closed
form hears: what follows it is in step where it is in step at every message of the label. -/
theorem heard_inStep {Later : Type} (profile : Nat)
    {related : Later → Val I.carrier × Handles OracleLabel (Salted Salt Payload) → Prop}
    {after : Val I.carrier × Handles OracleLabel (Salted Salt Payload) →
      Hearing (Heard (List UInt8) OracleLabel (Salted Salt Payload)) (CoinTypeOf vocabulary)
        (CoinOf I) Later}
    (steps : ∀ held, Hearing.InStep related
      (after (.handle entries.key [] [] 0, [⟨entriesLabel, held⟩])) (positionHearing held)) :
    Hearing.InStep related
      (((payloadsHeard (List UInt8) Salt payloads).hearing []
        (nodeHearing (heardChunk I profile) handleNode)).bind after) idealHearing := by
  unfold nodeHearing
  rw [hearingAtBy_hears (heardChunk I profile) handleNode _ rfl]
  refine .hear fun message => ?_
  cases message with
  | plain chunk =>
    have absent : heardChunk I profile (handleNode (I := I)).reply
        (.plain chunk : Heard (List UInt8) OracleLabel (Name OracleLabel)) = none :=
      heardChunk_handle I profile entriesLabel _ (by simp [Heard.kind])
    simp only [payloadsHeard, Heard.named, absent]
    exact .reject
  | oracle label held =>
    by_cases same : label = entriesLabel
    · subst same
      have present : heardChunk I profile (handleNode (I := I)).reply
          (.oracle entriesLabel (0 : Nat) : Heard (List UInt8) OracleLabel (Name OracleLabel)) =
            some (show Handle _ _ _ from ⟨0⟩) :=
        decode_encode I.carrier (handleOf entriesLabel) (show Handle _ _ _ from ⟨0⟩)
      simp only [payloadsHeard, Heard.named, List.length_nil, present, dite_true]
      exact steps held
    · have absent : heardChunk I profile (handleNode (I := I)).reply
          (.oracle label (0 : Nat) : Heard (List UInt8) OracleLabel (Name OracleLabel)) = none :=
        heardChunk_handle I profile entriesLabel _ (by simpa [Heard.kind] using same)
      simp only [payloadsHeard, Heard.named, List.length_nil, absent, same, dite_false]
      exact .reject

/-- **The part of the opening is in step with the hearing that the scheme states**, at the reader
of chunks: the same values, and the same table. -/
theorem openedPart_names (profile : Nat) (claim : Val I.carrier) :
    Hearing.InStep (fun heard transcript => ∃ held : Salted Salt Payload entriesLabel,
        ∃ left right : Fin length, ∃ drawn : Fin size,
          heard = ((.handle entries.key [] [] 0, [⟨entriesLabel, held⟩]),
            (.nat left.val, [⟨entriesLabel, held⟩]), (.nat right.val, [⟨entriesLabel, held⟩]),
            (.nat drawn.val, [⟨entriesLabel, held⟩]), (), (.tuple [], [⟨entriesLabel, held⟩])) ∧
          transcript = (openedView left right drawn, [⟨entriesLabel, held⟩]))
      ((openedPart (Salt := Salt) (heardChunk I profile) payloads).hearing (claim, []))
      (idealHearing (I := I)) := by
  refine heard_inStep payloads profile fun held => ?_
  obtain ⟨coin, drawn⟩ := hearingAtBy_coin (heardChunk I profile) (positionNode (I := I))
    (fun reply => .done (encode I.carrier _ reply)) rfl
  obtain ⟨coin', drawn'⟩ := hearingAtBy_coin (heardChunk I profile) (targetNode (I := I))
    (fun reply => .done (encode I.carrier _ reply)) rfl
  simp only [Interaction.seq, valuePart, checkPart, nodeHearing, drawn, drawn']
  exact .coin _ fun left => .coin _ fun right => .coin _ fun last =>
    .done ⟨held, left, right, last, rfl, rfl⟩

/-- **The rules derive the scheme's own ideal interaction.** At the reader of chunks, the ideal
interaction of the export is in step with the one that the scheme states of its programs
(`Evidence.idealNames`): at every end the wire and the table of the one are the transcript of the
other, and the one accepts exactly where the other does, with the empty tuple. -/
theorem opening_names (payloads : (label : OracleLabel) → Payload label → QueryPosition I label →
      AnswerOf I label) (profile : Nat) (tag : List UInt8) (stated : Bool) :
    Hearing.InStep (fun packet transcript => (wireOf packet.1, packet.2) = transcript ∧
        ∀ output, ((openingExport.names I (heardChunk I profile) []).ideal (fun _ => Unit)
            payloads).accepts (.bool stated) packet output ↔
          ((idealNames I profile).acceptance.ideal (fun _ => Unit) payloads).accepts (tag, stated)
            transcript () ∧ output = .tuple [])
      (((openingExport.names I (heardChunk I profile) []).ideal (fun _ => Unit) payloads).hearing
        (.bool stated))
      (((idealNames I profile).acceptance.ideal (fun _ => Unit) payloads).hearing
        (tag, stated)) := by
  rw [Exported.ideal_hearing, idealAcceptance_hearing]
  have root := FollowsAt.exported (exported := openingExport) (sizes := []) opening_view
    opening_decided rfl (opening_follows (Salt := fun _ => Unit) (heardChunk I profile) payloads
      (heardChunk_hears profile) stated []) rfl rfl
    rfl rfl (output := fun after => after.2.1) (kept := fun after => [after.2.1]) (fun _ => rfl)
    (fun _ => rfl) rfl (gives := fun after => after.2.1) (fun _ => rfl)
  refine root.trans (openedPart_names payloads profile (.bool stated)) ?_
  rintro packet _ _ ⟨rfl, judged⟩ ⟨held, left, right, drawn, rfl, rfl⟩
  refine ⟨rfl, fun output => ?_⟩
  rw [Exported.ideal_accepts, Exported.detailedAt_accepts judged]
  refine (and_congr (openedPart_accepts (heardChunk I profile) payloads _ _) (Prod.mk_inj.trans
    (and_iff_left rfl))).trans (and_congr_left' ?_)
  exact (opens_iff payloads stated left right drawn ⟨held.1, rfl⟩).trans
    (ideal_accepts_iff payloads profile (tag, stated) held left right drawn).symm

end Names

end

end QuodSchemesTests.OpenedEntry.Steps
