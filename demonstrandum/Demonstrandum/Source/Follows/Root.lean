module

public import Demonstrandum.Source.Follows
public import Demonstrandum.Theory.Compose.Frame

/-!
# The steps of an exported description

Where a linked description runs for a group (`placeOf`) and where it is decided (`benchOf`) are
read off the description, so that its run is the run of the group's view there
(`run_of_view`) and its decision the decision of the view of no role there
(`linkedDecision_of_view`).

The root of a proof about an export (`FollowsAt.exported`): where the steps of the view of its
public verifiers and of the view of no role follow a part from the claim and what is kept at the
start, the interaction of the export at what is kept (`Exported.detailedAt`) is in step with the
part: its packet is the wire, the output claim and the results of the frame after, with what is
kept there, and its decision gives the output that the reader holds where the part accepts and
rejects where it does not. So that interaction agrees with the part closed by its last
observation (`Exported.detailedAt_agreeAt`). What a caller asks of the export follows too: the
packet has its three parts (`Exported.detailedAt_shaped`), its decision asks only what is kept
(`Exported.settledAt`), and the output accepted is the packet's (`Exported.detailedAt_selects`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary}

variable (I : Interpretation v) in
/-- Where a linked description runs for a group, at the naturals that it is given: the
instance's, the description's own and the address of each role, which the place keeps apart
from the naturals. -/
def placeOf : ResolvedDescription → List Nat → List Nat → LocalPlace I
  | .mk source own families _ slots packages protocols, group, given =>
    { environment :=
        ⟨families.map (Ty.family (given.take own) [] []), meanings I (given.take own) slots,
          packageMeanings I (given.take own) packages⟩
      child := fun protocol players =>
        (protocolRuns I (given.take own) protocols)[protocol]?.map
          (· (groupBelow group players))
      naturals := (given.drop own).take source.signature.naturals
      addresses := (given.drop own).drop source.signature.naturals }

variable (I : Interpretation v) in
/-- Where a linked description is decided, at its naturals: the instance's and the
description's own. -/
def benchOf : ResolvedDescription → List Nat → Bench I
  | .mk _ own families _ slots packages protocols, given =>
    ⟨given.drop own,
      ⟨families.map (Ty.family (given.take own) [] []), meanings I (given.take own) slots,
        packageMeanings I (given.take own) packages⟩,
      linkedDecisions I (given.take own) protocols⟩

/-- Whether a linked description runs for a group at as many naturals and values: the
interpretation's vocabulary holds the description's, the naturals are the instance's, the
description's own and an address a role, and the values are the claim and a witness of each
role of the group. -/
def runsAt (v : Vocabulary) : ResolvedDescription → List Nat → Nat → Nat → Bool
  | .mk source own _ _ _ _ _, group, naturals, values =>
    decide (own ≤ naturals) && v.holds source.vocabulary &&
      naturals - own == source.signature.naturals + source.signature.roles.length &&
      values == ((RoleSet.of source.signature group).inside source.signature).length + 1

variable (I : Interpretation v) {Inner Message Kept : Type} in
/-- Where the steps of the root of an exported description stand: the place of the run of its
public verifiers, each role at the address of its position, and the bench of its decision. -/
def siteOf (read : Reader I Inner) (keeping : Keeping I Inner Message Kept)
    (root : ResolvedDescription) (sizes : List Nat) : Site I Inner Message Kept where
  place := placeOf I root root.source.signature.verifiers
    (sizes ++ List.range root.source.signature.roles.length)
  bench := benchOf I root sizes
  indices := []
  read := read
  keeping := keeping

variable (I : Interpretation v) {Inner Message Kept : Type} in
/-- **The interaction of the public verifiers of an export at what is kept.** The claim comes
with what is kept at the start, and the hearing is the run of the public verifiers there. It
ends with the packet of the run and what is kept at its end; it accepts where the decision on
the packet's wire does, what it asks answered by what is kept at the end; the output comes with
what is kept there, so that what follows starts at it. A decision that asks a message that was
not heard accepts nothing. -/
def Exported.detailedAt (read : Reader I Inner) (keeping : Keeping I Inner Message Kept)
    (exported : Exported v) (sizes : List Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier × Kept) (Val I.carrier × Kept)
      (Val I.carrier × Kept) where
  hearing claim :=
    keeping.hearing claim.2 (hearingOfBy I read
      (exported.description.run I exported.description.source.signature.verifiers
        (sizes ++ List.range exported.description.source.signature.roles.length)
        (claim.1 :: exported.description.source.signature.verifiers.map fun _ => .tuple [])))
  accepts claim packet output :=
    judgedBy I (keeping.answers packet.2)
        (linkedDecision I exported.description sizes claim.1 (wireOf packet.1)) = pure output.1 ∧
      output.2 = packet.2

variable {I : Interpretation v} in
/-- **The output is the packet's at a claim**: at every end that a path reaches from the claim, an
output accepted is the one read off the packet. It is `Interaction.Selects` at one claim. -/
def Selecting {Message Claim Packet Output : Type}
    (child : Interaction Message (CoinTypeOf v) (CoinOf I) Claim Packet Output)
    (output : Packet → Output) (claim : Claim) : Prop :=
  ∀ path packet result, (child.hearing claim).advance path = some (.done packet) →
    child.accepts claim packet result → output packet = result

variable (I : Interpretation v) {Inner Message Kept : Type} in
/-- **The decision of an export asks what is kept**: at every end of its hearing the decision is
a value or a rejection. -/
def Exported.SettledAt (read : Reader I Inner) (keeping : Keeping I Inner Message Kept)
    (exported : Exported v) (sizes : List Nat) (claim : Val I.carrier × Kept) : Prop :=
  ∀ path packet, ((exported.detailedAt I read keeping sizes).hearing claim).advance path =
      some (.done packet) →
    Settled (judgedBy I (keeping.answers packet.2)
      (linkedDecision I exported.description sizes claim.1 (wireOf packet.1)))

end

public section

variable {v : Vocabulary} {I : Interpretation v} {Inner Message Kept : Type}

/-- The run of a linked description for a group, where it runs at what it is given, is the run
of the group's view at its place. -/
theorem run_of_view (root : ResolvedDescription) (group given : List Nat)
    (values : List (Val I.carrier)) {view : View} (viewed : root.source.view group = .ok view)
    (runs : runsAt v root group given.length values.length = true) :
    root.run I group given values = view.run (placeOf I root group given) values := by
  obtain ⟨source, own, families, bindings, slots, packages, protocols⟩ := root
  simp only [runsAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at runs
  obtain ⟨⟨⟨fits, holds⟩, naturals⟩, count⟩ := runs
  have viewed' : source.view group = .ok view := viewed
  simp only [ResolvedDescription.run, viewed', fits, ite_true, holds, List.length_drop, naturals,
    count, beq_self_eq_true, Bool.and_self, placeOf]

/-- A linked description that runs at naturals with an address a role is at its count of
naturals. -/
theorem sized_of_runsAt {root : ResolvedDescription} {group sizes : List Nat} {values : Nat}
    (runs : runsAt v root group (sizes.length + root.source.signature.roles.length) values =
      true) : sizes.length = naturalsOf root := by
  obtain ⟨source, own, families, bindings, slots, packages, protocols⟩ := root
  simp only [runsAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at runs
  obtain ⟨⟨⟨fits, -⟩, naturals⟩, -⟩ := runs
  have within : own ≤ sizes.length + source.signature.roles.length := fits
  have counted : sizes.length + source.signature.roles.length - own =
      source.signature.naturals + source.signature.roles.length := naturals
  simp only [naturalsOf]
  omega

/-- The decision of a linked description with a view of no role, at its count of naturals, is
the decision of that view at its bench. -/
theorem linkedDecision_of_view (root : ResolvedDescription) (sizes : List Nat)
    (claim transcript : Val I.carrier) {view : View} (viewed : root.source.view [] = .ok view)
    (sized : sizes.length = naturalsOf root) :
    linkedDecision I root sizes claim transcript =
      View.decides (benchOf I root sizes) view claim transcript := by
  obtain ⟨source, own, families, bindings, slots, packages, protocols⟩ := root
  have viewed' : source.view [] = .ok view := viewed
  have counted : sizes.length = own + source.signature.naturals := sized
  simp only [linkedDecision, viewed', benchOf, counted, ↓reduceIte]

variable {Transcript After : Type}

/-- **The root of an export.** Where the steps of the view of its public verifiers and of the
view of no role follow a part from the claim and what is kept at the start, the interaction of
the export at what is kept is in step with the part: its packet is the wire, the output claim
and the results of the frame after, with what is kept there, and its decision gives the output
that the reader holds where the part accepts and rejects where it does not. -/
theorem FollowsAt.exported {read : Reader I Inner} {keeping : Keeping I Inner Message Kept}
    {exported : Exported v} {sizes : List Nat} {group reader : View}
    {first : Frame I Kept (Val I.carrier × Kept)} {last : Frame I Kept After}
    {part : Part I Message (Val I.carrier × Kept) Transcript After}
    {next : Val I.carrier × Kept → Transcript → After}
    {fields : Val I.carrier × Kept → Transcript → List (Val I.carrier)}
    {claim : Val I.carrier × Kept}
    (grouped : exported.description.source.view
      exported.description.source.signature.verifiers = .ok group)
    (decided : exported.description.source.view [] = .ok reader)
    (runs : runsAt v exported.description exported.description.source.signature.verifiers
      (sizes.length + exported.description.source.signature.roles.length)
      (exported.description.source.signature.verifiers.length + 1) = true)
    (follows : FollowsAt (siteOf I read keeping exported.description sizes) first last
      group.body.steps reader.body.steps part next fields claim)
    (given : first.live claim =
      (claim.1 :: exported.description.source.signature.verifiers.map fun _ =>
        .tuple []).reverse)
    (claimed : first.shown claim = [claim.1]) (start : first.kept claim = claim.2)
    {position : Nat} {results : List Nat} (ends : group.body.results = position :: results)
    {output : After → Val I.carrier} {kept : After → List (Val I.carrier)}
    (outputAt : ∀ after, (last.live after)[position]? = some (output after))
    (keptAt : ∀ after, valuesAt (last.live after) results = some (kept after))
    {shown : Nat} {others : List Nat} (decides : reader.body.results = shown :: others)
    {gives : After → Val I.carrier}
    (givesAt : ∀ after, (last.shown after)[shown]? = some (gives after)) :
    Hearing.InStep (fun packet transcript =>
        packet = (.tuple [.tuple (fields claim transcript), output (next claim transcript),
          .tuple (kept (next claim transcript))], last.kept (next claim transcript)) ∧
        Judges (judgedBy I (keeping.answers packet.2)
            (linkedDecision I exported.description sizes claim.1 (wireOf packet.1)))
          (part.accepts claim transcript (next claim transcript))
          (gives (next claim transcript)))
      ((exported.detailedAt I read keeping sizes).hearing claim) (part.hearing claim) := by
  have closed := FollowsAt.view (site := siteOf I read keeping exported.description sizes) rfl
    follows given claimed ends outputAt keptAt decides givesAt
  rw [start] at closed
  simp only [Exported.detailedAt]
  rw [run_of_view _ _ _ _ grouped (by simpa using runs)]
  refine closed.weaken ?_
  rintro packet transcript ⟨rfl, judged⟩
  refine ⟨rfl, ?_⟩
  rw [linkedDecision_of_view _ _ _ _ decided (sized_of_runsAt runs)]
  exact judged

/-- What the interaction of an export at what is kept hears to an end has three parts, its
results as many as the view of its public verifiers yields after the output claim. -/
theorem Exported.detailedAt_shaped {read : Reader I Inner}
    {keeping : Keeping I Inner Message Kept}
    {exported : Exported v} {sizes : List Nat} {group : View}
    (grouped : exported.description.source.view
      exported.description.source.signature.verifiers = .ok group)
    (runs : runsAt v exported.description exported.description.source.signature.verifiers
      (sizes.length + exported.description.source.signature.roles.length)
      (exported.description.source.signature.verifiers.length + 1) = true)
    (claim : Val I.carrier × Kept) (path : Path Message (CoinTypeOf v) (CoinOf I))
    (packet : Val I.carrier × Kept)
    (reached : ((exported.detailedAt I read keeping sizes).hearing claim).advance path =
      some (.done packet)) :
    ∃ fields given kept, packet.1 = .tuple [fields, given, .tuple kept] ∧
      kept.length + 1 = group.body.results.length := by
  simp only [Exported.detailedAt] at reached
  rw [run_of_view _ _ _ _ grouped (by simpa using runs)] at reached
  obtain ⟨returned, same, found, -⟩ := ((View.run_shaped _ read group _).keeping _ _ _).endAt
    path reached
  rw [reached] at same
  cases same
  exact found

section Closed

variable {read : Reader I Inner} {keeping : Keeping I Inner Message Kept}
  {exported : Exported v} {sizes : List Nat} {claim : Val I.carrier × Kept}
  {packet output : Val I.carrier × Kept} {accepts : Prop} {gives : Val I.carrier}

/-- Where the decision of an export on a packet judges a condition, the interaction of the
export accepts the packet exactly where the condition holds, with the value of the decision and
what is kept. -/
theorem Exported.detailedAt_accepts
    (judged : Judges (judgedBy I (keeping.answers packet.2)
      (linkedDecision I exported.description sizes claim.1 (wireOf packet.1))) accepts gives) :
    (exported.detailedAt I read keeping sizes).accepts claim packet output ↔
      accepts ∧ output = (gives, packet.2) := by
  obtain ⟨value, kept⟩ := output
  refine (and_congr_left' (judged.iff value)).trans ?_
  rw [and_assoc, Prod.mk.injEq]

variable {part : Part I Message (Val I.carrier × Kept) Transcript After}
  {next : Val I.carrier × Kept → Transcript → After} {keepsAt : After → Kept}
  {related : Val I.carrier × Kept → Transcript → Prop} {givesAt : After → Val I.carrier}

/-- **What the root gives, the decision asks what is kept.** -/
theorem Exported.settledAt
    (inStep : Hearing.InStep (fun packet transcript => related packet transcript ∧
        Judges (judgedBy I (keeping.answers packet.2)
            (linkedDecision I exported.description sizes claim.1 (wireOf packet.1)))
          (part.accepts claim transcript (next claim transcript))
          (givesAt (next claim transcript)))
      ((exported.detailedAt I read keeping sizes).hearing claim) (part.hearing claim)) :
    exported.SettledAt I read keeping sizes claim := by
  intro path packet reached
  obtain ⟨transcript, -, -, judged⟩ := inStep.swap.endAt path reached
  exact judged.settled

/-- The interaction of an export at what is kept agrees, at a claim, with the part that its
steps follow, closed by its last observation and what is kept there. -/
theorem Exported.detailedAt_agreeAt
    (keepsLast : ∀ packet transcript, related packet transcript →
      packet.2 = keepsAt (next claim transcript))
    (inStep : Hearing.InStep (fun packet transcript => related packet transcript ∧
        Judges (judgedBy I (keeping.answers packet.2)
            (linkedDecision I exported.description sizes claim.1 (wireOf packet.1)))
          (part.accepts claim transcript (next claim transcript))
          (givesAt (next claim transcript)))
      ((exported.detailedAt I read keeping sizes).hearing claim) (part.hearing claim)) :
    (exported.detailedAt I read keeping sizes).AgreeAt claim
      (part.observed next fun after => (givesAt after, keepsAt after)) := by
  refine ⟨inStep.weaken fun packet transcript judged result accepted => ?_,
    inStep.swap.weaken fun transcript packet judged result accepted => ?_⟩
  · have found := (Exported.detailedAt_accepts judged.2).mp accepted
    rw [keepsLast packet transcript judged.1] at found
    exact found
  · refine (Exported.detailedAt_accepts judged.2).mpr ?_
    rw [keepsLast packet transcript judged.1]
    exact accepted

end Closed

/-- **The output of the packet is the decision's**, at every acceptance that a path reaches from
a claim: where the interaction of an export at what is kept is in step with a part as its root
gives, and the output that the reader holds at an accepted frame that a path reaches is the output
that the group holds there. -/
theorem Exported.detailedAt_selects {read : Reader I Inner}
    {keeping : Keeping I Inner Message Kept} {exported : Exported v} {sizes : List Nat}
    {part : Part I Message (Val I.carrier × Kept) Transcript After}
    {next : Val I.carrier × Kept → Transcript → After}
    {fields : Val I.carrier × Kept → Transcript → List (Val I.carrier)}
    {output gives : After → Val I.carrier} {kept : After → List (Val I.carrier)}
    {keepsAt : After → Kept} {claim : Val I.carrier × Kept}
    (inStep : Hearing.InStep (fun packet transcript =>
        packet = (.tuple [.tuple (fields claim transcript), output (next claim transcript),
          .tuple (kept (next claim transcript))], keepsAt (next claim transcript)) ∧
        Judges (judgedBy I (keeping.answers packet.2)
            (linkedDecision I exported.description sizes claim.1 (wireOf packet.1)))
          (part.accepts claim transcript (next claim transcript))
          (gives (next claim transcript)))
      ((exported.detailedAt I read keeping sizes).hearing claim) (part.hearing claim))
    (same : ∀ path transcript, (part.hearing claim).advance path = some (.done transcript) →
      part.accepts claim transcript (next claim transcript) →
      gives (next claim transcript) = output (next claim transcript)) :
    Selecting (exported.detailedAt I read keeping sizes)
      (fun packet => (outputOf packet.1, packet.2)) claim := by
  intro path packet result reached accepted
  obtain ⟨transcript, there, rfl, judged⟩ := inStep.swap.endAt path reached
  obtain ⟨passed, rfl⟩ := (Exported.detailedAt_accepts judged).mp accepted
  exact congrArg (·, _) (same path transcript there passed).symm

end

end Demonstrandum.Source
