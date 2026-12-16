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
public verifiers and of the view of no role follow a part from the claim, the detailed
interaction of the export is in step with the part, its packet the wire, the output claim and
the results of the frame after, and it accepts exactly where the part accepts, with the output
that the reader holds. So the detailed interaction agrees with the part closed by its last
observation (`FollowsAt.exported_agreeAt`), and the output of the packet is the decision's at
every reached acceptance where the two views give one output (`FollowsAt.exported_selects`).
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

variable (I : Interpretation v) {Message : Type} in
/-- Where the steps of the root of an exported description stand: the place of the run of its
public verifiers, each role at the address of its position, and the bench of its decision. -/
def siteOf (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    (root : ResolvedDescription) (sizes : List Nat) : Site I Message where
  place := placeOf I root root.source.signature.verifiers
    (sizes ++ List.range root.source.signature.roles.length)
  bench := benchOf I root sizes
  indices := []
  read := read
  answers := answers

end

public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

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
view of no role follow a part from the claim, the detailed interaction of the export is in step
with the part: its packet is the wire, the output claim and the results of the frame after, and
it accepts exactly where the part accepts, with the output that the reader holds. -/
theorem FollowsAt.exported {read : Reader I Message} {answers : QueryImpl (Asks I) Id}
    {exported : Exported v} {sizes : List Nat} {group reader : View}
    {first : Frame I (Val I.carrier)} {last : Frame I After}
    {part : Part I Message (Val I.carrier) Transcript After}
    {next : Val I.carrier → Transcript → After}
    {fields : Val I.carrier → Transcript → List (Val I.carrier)} {claim : Val I.carrier}
    (grouped : exported.description.source.view
      exported.description.source.signature.verifiers = .ok group)
    (decided : exported.description.source.view [] = .ok reader)
    (runs : runsAt v exported.description exported.description.source.signature.verifiers
      (sizes.length + exported.description.source.signature.roles.length)
      (exported.description.source.signature.verifiers.length + 1) = true)
    (follows : FollowsAt (siteOf I read answers exported.description sizes) first last
      group.body.steps reader.body.steps part next fields claim)
    (given : first.live claim =
      (claim :: exported.description.source.signature.verifiers.map fun _ => .tuple []).reverse)
    (claimed : first.shown claim = [claim])
    {position : Nat} {results : List Nat} (ends : group.body.results = position :: results)
    {output : After → Val I.carrier} {kept : After → List (Val I.carrier)}
    (outputAt : ∀ after, (last.live after)[position]? = some (output after))
    (keptAt : ∀ after, valuesAt (last.live after) results = some (kept after))
    {shown : Nat} {others : List Nat} (decides : reader.body.results = shown :: others)
    {gives : After → Val I.carrier}
    (givesAt : ∀ after, (last.shown after)[shown]? = some (gives after)) :
    Hearing.InStep (fun packet transcript =>
        packet = .tuple [.tuple (fields claim transcript), output (next claim transcript),
          .tuple (kept (next claim transcript))] ∧
        ∀ result, (exported.detailed I read answers sizes).accepts claim packet result ↔
          part.accepts claim transcript (next claim transcript) ∧
            result = gives (next claim transcript))
      ((exported.detailed I read answers sizes).hearing claim) (part.hearing claim) := by
  have closed := FollowsAt.view (site := siteOf I read answers exported.description sizes) rfl
    follows given claimed ends outputAt keptAt decides givesAt
  simp only [Exported.detailed]
  rw [run_of_view _ _ _ _ grouped (by simpa using runs)]
  refine closed.weaken ?_
  rintro packet transcript ⟨rfl, judged⟩
  refine ⟨rfl, fun result => ?_⟩
  rw [linkedDecision_of_view _ _ _ _ decided (sized_of_runsAt runs)]
  exact judged result

/-- What the detailed interaction of an export hears to an end has three parts, its results as
many as the view of its public verifiers yields after the output claim. -/
theorem Exported.detailed_shaped {read : Reader I Message} {answers : QueryImpl (Asks I) Id}
    {exported : Exported v} {sizes : List Nat} {group : View}
    (grouped : exported.description.source.view
      exported.description.source.signature.verifiers = .ok group)
    (runs : runsAt v exported.description exported.description.source.signature.verifiers
      (sizes.length + exported.description.source.signature.roles.length)
      (exported.description.source.signature.verifiers.length + 1) = true)
    (claim : Val I.carrier) (path : Path Message (CoinTypeOf v) (CoinOf I))
    (packet : Val I.carrier)
    (reached : ((exported.detailed I read answers sizes).hearing claim).advance path =
      some (.done packet)) :
    ∃ fields given kept, packet = .tuple [fields, given, .tuple kept] ∧
      kept.length + 1 = group.body.results.length := by
  simp only [Exported.detailed] at reached
  rw [run_of_view _ _ _ _ grouped (by simpa using runs)] at reached
  exact View.run_shaped _ read group _ path packet reached

/-- The detailed interaction of an export agrees, at a claim, with the part that its steps
follow, closed by its last observation. -/
theorem Exported.detailed_agreeAt {read : Reader I Message} {answers : QueryImpl (Asks I) Id}
    {exported : Exported v} {sizes : List Nat}
    {part : Part I Message (Val I.carrier) Transcript After}
    {next : Val I.carrier → Transcript → After} {gives : After → Val I.carrier}
    {claim : Val I.carrier} {related : Val I.carrier → Transcript → Prop}
    (inStep : Hearing.InStep (fun packet transcript => related packet transcript ∧
        ∀ result, (exported.detailed I read answers sizes).accepts claim packet result ↔
          part.accepts claim transcript (next claim transcript) ∧
            result = gives (next claim transcript))
      ((exported.detailed I read answers sizes).hearing claim) (part.hearing claim)) :
    (exported.detailed I read answers sizes).AgreeAt claim (part.observed next gives) :=
  ⟨inStep.weaken fun _ _ judged result accepted => (judged.2 result).mp accepted,
    inStep.swap.weaken fun _ _ judged result accepted => (judged.2 result).mpr accepted⟩

/-- **The output of the packet is the decision's**, at every acceptance that a path reaches:
where the detailed interaction of an export is in step with a part as its root gives, and the
output that the reader holds at an accepted frame is the output that the group holds there. -/
theorem Exported.detailed_selects {read : Reader I Message} {answers : QueryImpl (Asks I) Id}
    {exported : Exported v} {sizes : List Nat}
    {part : Part I Message (Val I.carrier) Transcript After}
    {next : Val I.carrier → Transcript → After}
    {fields : Val I.carrier → Transcript → List (Val I.carrier)}
    {output gives : After → Val I.carrier} {kept : After → List (Val I.carrier)}
    (inStep : ∀ claim, Hearing.InStep (fun packet transcript =>
        packet = .tuple [.tuple (fields claim transcript), output (next claim transcript),
          .tuple (kept (next claim transcript))] ∧
        ∀ result, (exported.detailed I read answers sizes).accepts claim packet result ↔
          part.accepts claim transcript (next claim transcript) ∧
            result = gives (next claim transcript))
      ((exported.detailed I read answers sizes).hearing claim) (part.hearing claim))
    (same : ∀ claim transcript, part.accepts claim transcript (next claim transcript) →
      gives (next claim transcript) = output (next claim transcript)) :
    (exported.detailed I read answers sizes).Selects fun _ packet => outputOf packet := by
  intro claim path packet result reached accepted
  obtain ⟨transcript, -, rfl, judged⟩ := (inStep claim).swap.endAt path reached
  obtain ⟨passed, rfl⟩ := (judged result).mp accepted
  exact (same claim transcript passed).symm

end

end Demonstrandum.Source
