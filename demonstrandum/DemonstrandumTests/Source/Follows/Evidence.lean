module

public import DemonstrandumTests.Source.Follows.Caller
public import DemonstrandumTests.Source.Follows.Folds
public import Demonstrandum.Source.Follows.Parts
public import Demonstrandum.Theory.Compose.Decided

/-!
# Evidence for the ideal interaction, from evidence for the parts that are called

The ideal interaction of the description that calls (`callerExport`) has an export as soon as the
part of its callee has one (`callerEvidence`). The theory's rules in sequence, in a frame and
inside another interaction are all that it takes; nothing is asked at a handle that is not held.
-/

namespace DemonstrandumTests.Source.Follows.Evidence

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Layers DemonstrandumTests.Source.Follows.Caller

@[expose] public section

variable {I : Interpretation vocabulary} {Plain : Type} {Salt Payload : OracleLabel → Type}
  (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
  (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

section Evidence

variable [∀ type, SampleableType (CoinOf I type)] {Witness Given : Type}

/-- The export of a message heard: a relation of the claim that every message heard with a relation
of its handle and the table gives. It has no error. -/
def heardExport (relation : Entry I Salt Payload → Witness → Prop)
    (relationHeard : Entry I Salt Payload → Witness → Prop)
    (opens : ∀ (claim : Entry I Salt Payload) path heard witness,
      (((payloadsHeard Plain Salt payloads).hearing claim.2 (nodeHearing read handleNode)).advance
        path) = some (.done heard) → relationHeard heard witness → relation claim witness) :
    Export (valuePart fun claim : Entry I Salt Payload =>
        (payloadsHeard Plain Salt payloads).hearing claim.2 (nodeHearing read handleNode))
      relation (fun frame => relationHeard frame.2) :=
  Export.ofAccepts (fun _ _ witness => witness) fun claim path heard frame witness reached
      accepted holds => by
    obtain rfl : frame = (claim, heard) := accepted
    exact opens claim path heard witness reached holds

variable {relationIn : Entry I Salt Payload → Witness → Prop}
  {relationOut : Entry I Salt Payload → Given → Prop}

/-- **Evidence for the ideal interaction of the caller, from evidence for the callee's part.** The
callee's evidence is an export of its part, whatever its relations, which see the table; the
caller's relation is owed of the message that the caller heard. No evidence is asked of the
linked callee, which has no verdict at a handle that is not held. -/
noncomputable def callerEvidence (handles : HearsHandles read)
    (evidence : Export (probeClosed (Salt := Salt) read payloads) relationIn relationOut)
    (relation : Val I.carrier → Witness → Prop) (relationAfter : Val I.carrier → Given → Prop)
    (opens : ∀ (claim : Entry I Salt Payload) path heard witness,
      (((payloadsHeard Plain Salt payloads).hearing claim.2 (nodeHearing read handleNode)).advance
        path) = some (.done heard) → relationIn heard witness → relation claim.1 witness)
    (closes : ∀ (output : Entry I Salt Payload) (last : Given),
      relationAfter output.1 last → relationOut output last) :
    Export ((callerExport.names I read []).ideal Salt payloads) relation relationAfter :=
  Exported.idealExport Salt read payloads
    ((Export.seq (fun claim heard => (claim, heard))
      (heardExport read payloads (fun claim => relation claim.1) relationIn opens)
      (callOverExport probePacket evidence
        (fun frame : Entry I Salt Payload × Entry I Salt Payload => frame.2)
        (probeClosed_selects read payloads))).changeOutput (fun _ _ _ last => last)
        fun _ _ _ after last _ _ holds => closes (claimAfter after.2) last holds)
    (caller_inside (Salt := Salt) read payloads handles)

end Evidence

/-- An export of the callee's part, which meets the hypothesis of `callerEvidence`: a run that is
accepted has the message of the claim's handle zero at some position. Its error is zero, because
it says only what the check read: nothing of the positions that were not drawn, so it is no
bound of soundness. -/
def probeEvidence [∀ type, SampleableType (CoinOf I type)] :
    Export (probeClosed (Salt := Salt) read payloads)
    (fun (claim : Entry I Salt Payload) (_ : Unit) =>
      ∃ place, Zero payloads claim.1 place claim.2)
    (fun (_ : Entry I Salt Payload) (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ _ => ()) fun claim path heard output _ reached accepted _ => by
    have table : Hearing.InStep (fun heard other => heard = other ∧ heard.1.2 = claim.2)
        ((probePart (Salt := Salt) read payloads).hearing claim)
        ((probePart (Salt := Salt) read payloads).hearing claim) := by
      refine (coin_drawn read (payloadsHeard Plain Salt payloads) positionNode rfl claim.2).bind ?_
      rintro _ _ ⟨rfl, place, rfl⟩
      exact .done ⟨rfl, rfl⟩
    have zero := (probePart_accepts read payloads claim heard).mp accepted.1
    obtain ⟨_, _, rfl, same⟩ := table.endAt _ reached
    exact ⟨_, same ▸ zero⟩

/-- The caller's evidence at that instance: an accepted run has heard a message that is zero
somewhere. -/
noncomputable example [∀ type, SampleableType (CoinOf I type)] (handles : HearsHandles read) :
    Export ((callerExport.names I read []).ideal Salt payloads)
      (fun _ (_ : Unit) => ∃ (payload : Payload layerLabel) (position : Fin length),
        answerNat (payloads layerLabel payload (positionAt position)) = 0)
      (fun _ (_ : Unit) => True) :=
  callerEvidence read payloads handles (probeEvidence read payloads)
    (fun _ (_ : Unit) => ∃ (payload : Payload layerLabel) (position : Fin length),
      answerNat (payloads layerLabel payload (positionAt position)) = 0)
    (fun _ (_ : Unit) => True)
    (fun _ _ _ _ _ holds => by
      obtain ⟨_, _, payload, position, _, _, _, zero⟩ := holds
      exact ⟨payload, position, zero⟩)
    fun _ _ _ => trivial

/-! ## The loop of folds -/

section Folds

open DemonstrandumTests.Source.Follows.Folds

variable [∀ type, SampleableType (CoinOf I type)] {Witness Given : Type}
  (relation : Nat → Entry I Salt Payload → Witness → Prop)
  {relationLast : Entry I Salt Payload → Given → Prop}

/-- **Evidence for the ideal interaction of the loop of folds**, at every count, from evidence for
the two parts that it calls: the fold's at every round, from the round's relation of a handle and
the table to the next round's, and the last callee's from the last round's relation. The relation
of the claim is owed of the first message heard, and the relation after of the last output. -/
noncomputable def foldsEvidence (handles : HearsHandles read) (count : Nat)
    (evidence : ∀ round, Export (foldClosed (Salt := Salt) read payloads) (relation round)
      (relation (round + 1)))
    (last : Export (probeClosed (Salt := Salt) read payloads) (relation count) relationLast)
    (relationIn : Val I.carrier → Witness → Prop) (relationOut : Val I.carrier → Given → Prop)
    (opens : ∀ (claim : Entry I Salt Payload) path heard witness,
      (((payloadsHeard Plain Salt payloads).hearing claim.2 (nodeHearing read handleNode)).advance
        path) = some (.done heard) → relation 0 heard witness → relationIn claim.1 witness)
    (closes : ∀ (output : Entry I Salt Payload) (found : Given),
      relationOut output.1 found → relationLast output found) :
    Export ((foldsExport.names I read [count]).ideal Salt payloads) relationIn relationOut :=
  Exported.idealExport Salt read payloads
    ((Export.seq (fun claim heard => (claim, heard))
      (heardExport read payloads (fun claim => relationIn claim.1) (relation 0) opens)
      (Export.seq (fun frame later => foldsNext count frame (mapRounds foldPacket count later))
        (calledOverExport (fun _ => foldClosed read payloads) foldPacket
          (fun frame : First I Salt Payload => frame.2) count relation
          (fun _ => foldClosed_selects read payloads) evidence)
        (callOverExport probePacket last (fun after : AfterFolds I Salt Payload => after.1.2)
          (probeClosed_selects read payloads)))).changeOutput (fun _ _ _ found => found)
        fun _ _ _ after found _ _ holds => closes (claimAfter after.2) found holds)
    (folds_inside (Salt := Salt) read payloads handles count)

/-- **The error of a position** is at most a round's and the last callee's together, at every count:
a position lies in one round. -/
theorem foldsEvidence_error_le (handles : HearsHandles read) (count : Nat)
    (evidence : ∀ round, Export (foldClosed (Salt := Salt) read payloads) (relation round)
      (relation (round + 1)))
    (last : Export (probeClosed (Salt := Salt) read payloads) (relation count) relationLast)
    (relationIn : Val I.carrier → Witness → Prop) (relationOut : Val I.carrier → Given → Prop)
    (opens : ∀ (claim : Entry I Salt Payload) path heard witness,
      (((payloadsHeard Plain Salt payloads).hearing claim.2 (nodeHearing read handleNode)).advance
        path) = some (.done heard) → relation 0 heard witness → relationIn claim.1 witness)
    (closes : ∀ (output : Entry I Salt Payload) (found : Given),
      relationOut output.1 found → relationLast output found)
    {largest largestLast : ENNReal}
    (below : ∀ round claim path, (evidence round).error claim path ≤ largest)
    (belowLast : ∀ claim path, last.error claim path ≤ largestLast) (claim : Val I.carrier)
    (path : Path (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf vocabulary)
      (CoinOf I)) :
    (foldsEvidence read payloads relation handles count evidence last relationIn relationOut opens
      closes).error claim path ≤ largest + largestLast := by
  have rounds := calledOverExport_error_le (fun _ => foldClosed (Salt := Salt) read payloads)
    foldPacket (fun frame : First I Salt Payload => frame.2) count relation
    (fun _ => foldClosed_selects read payloads) evidence largest below
    fun _ claim => fold_hears read payloads claim
  change Interaction.seqError _ _ _ _ _ (claim, []) path ≤ _
  rw [← zero_add (largest + largestLast)]
  apply Interaction.seqError_le (fun _ _ => le_rfl)
  exact Interaction.seqError_le rounds fun _ _ => belowLast _ _

/-! ### A relation of the round, in hand

A chain of messages as long as the rounds that are left: each agrees with the next at some
position, and the last is zero at some position. -/

/-- A message from which a chain of a length starts. -/
def Chain : Nat → Payload layerLabel → Prop
  | 0, payload => ∃ place, answerNat (payloads layerLabel payload (positionAt place)) = 0
  | more + 1, payload => ∃ next, Chain more next ∧ ∃ place,
      answerNat (payloads layerLabel payload (positionAt place)) =
        answerNat (payloads layerLabel next (positionAt place))

/-- The relation of a round: a message that the table holds at the handle of the claim starts a
chain of the rounds that are left. After the last round there is none. -/
def Chained (count round : Nat) (claim : Entry I Salt Payload) (_ : Unit) : Prop :=
  round ≤ count ∧ ∀ name payload, claim.1 = .handle layer.key [] [] name →
    Handles.Holds claim.2 layerLabel name payload → Chain payloads (count - round) payload

/-- **A fold's export at the relation of the round**: an accepted fold puts the message of its
claim before the message that it heard. Its error is zero, for the relation says only that they
agree at some position, which is what the check read. -/
noncomputable def chainedFold (handles : HearsHandles read) (count round : Nat) :
    Export (foldClosed (Salt := Salt) read payloads) (Chained payloads count round)
      (Chained payloads count (round + 1)) :=
  Export.ofAccepts (fun _ _ _ => ()) fun claim path heard output _ reached accepted holds => by
    obtain ⟨heard, _, rfl, salt, payload, message, asked, kept⟩ :=
      (fold_ends (Salt := Salt) read payloads handles claim).endAt _ reached
    obtain ⟨accepted, rfl⟩ := accepted
    obtain ⟨left, chain⟩ := holds
    refine ⟨by omega, fun name first names held => ?_⟩
    have agrees : Agrees payloads claim.1 heard.1.1 heard.2.1.1 heard.2.1.2 :=
      (foldPart_accepts read payloads claim heard).mp accepted
    have next := chain claim.2.length payload (congrArg Prod.fst message)
      (kept ▸ Handles.holds_last claim.2 layerLabel salt payload)
    obtain ⟨_, _, first', other, place, firsts, others, -, held', heard', same⟩ := agrees
    rw [asked] at held' heard'
    rw [message] at others
    cases names.symm.trans firsts
    cases others
    obtain rfl := (held.append _).unique held'
    obtain rfl := (Handles.holds_last claim.2 layerLabel salt payload).unique heard'
    rw [show count - round = (count - (round + 1)) + 1 by omega]
    exact ⟨_, next, place, same⟩

/-- **Evidence in hand for the loop of folds**, at every count and with no error: an accepted run
has heard a first message from which a chain as long as the count starts. -/
noncomputable def chainedEvidence (handles : HearsHandles read) (count : Nat) :
    Export ((foldsExport.names I read [count]).ideal Salt payloads)
      (fun _ (_ : Unit) => ∃ payload, Chain payloads count payload)
      (fun _ (_ : Unit) => True) :=
  foldsEvidence read payloads (Chained payloads count) handles count
    (chainedFold read payloads handles count)
    ((probeEvidence (Salt := Salt) read payloads).changeInput (fun _ witness => witness)
      fun claim _ zero => ⟨le_rfl, fun name payload names held => by
        obtain ⟨_, _, _, position, handles, rfl, held', zero⟩ := zero
        cases names.symm.trans handles
        obtain rfl := held.unique held'
        rw [Nat.sub_self]
        exact ⟨position, zero⟩⟩)
    _ _ (fun claim path heard _ reached holds => by
      obtain ⟨_, _, rfl, salt, payload, rfl⟩ := (handle_heard handles payloads layerLabel handleNode
        rfl rfl claim.2).endAt _ reached
      exact ⟨payload, holds.2 _ payload rfl (Handles.holds_last claim.2 layerLabel salt payload)⟩)
    fun _ _ _ => trivial

/-- It has no error at any position. -/
theorem chainedEvidence_error (handles : HearsHandles read) (count : Nat) (claim : Val I.carrier)
    (path : Path (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf vocabulary)
      (CoinOf I)) :
    (chainedEvidence (Salt := Salt) read payloads handles count).error claim path = 0 := by
  refine le_antisymm ?_ zero_le
  refine (foldsEvidence_error_le (largest := 0) (largestLast := 0) read payloads
    (Chained payloads count) handles count _ _ _ _ _ _ (fun _ _ _ => le_rfl)
    (fun _ _ => le_rfl) claim path).trans ?_
  rw [zero_add]

end Folds

end

end DemonstrandumTests.Source.Follows.Evidence
