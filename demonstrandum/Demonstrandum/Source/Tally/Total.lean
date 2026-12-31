module

public import Quod.Description.Tally
public import Demonstrandum.Source.Hearing
public import Demonstrandum.Source.Program.Typed

/-!
# The tally of a checked description is there

The fold of a description (`Quod.Datum.ResolvedDescription.tally`) is none where the tally
refuses, and where the view is not one that the fold walks. A checked description whose public
verifiers only hear has no place of the second sort: at as many naturals as it has, a tally that
refuses nothing (`RefusesNothing`) has a value (`ResolvedDescription.tally_isSome`). So the
fold of such a description is none only of a tally that refuses something.

The check gives each part. The bounds and the naturals of the calls are in scope (`view_scoped`),
a shared action calls only a slot with no operation, and a call of a child gives as many naturals
as the child has (`view_reads`); that the group plays exactly the child's public verifiers is the
rule of a group that only hears; and the link ties each filler and each child to its slot.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {d : Description}

/-! ## The fold over a view -/

variable {S : Type} {t : Tally S}

/-- **A tally that refuses nothing.** -/
structure RefusesNothing (t : Tally S) : Prop where
  hear : ∀ type s, (t.hear type s).isSome
  draw : ∀ type s, (t.draw type s).isSome
  join : ∀ first second, (t.join first second).isSome

/-- What the link gives of the place where a view of a description is read: as many naturals as
the description has, silence at what fills a slot with no operation, and at each protocol slot a
child with the slot's public verifiers and a tally at as many naturals as the slot has. -/
structure PlaceFits (d : Description) (place : TallyPlace S) : Prop where
  naturals : place.naturals.length = d.signature.naturals
  quiet : ∀ (slot : Nat) (declared : Signature), d.slots[slot]? = some declared →
    declared.interface = ⟨[], []⟩ → place.quiet[slot]? = some true
  children : ∀ (protocol : Nat) (callee : DescriptionSignature),
    d.protocols[protocol]? = some callee →
    ∃ child : ChildTally S, place.children[protocol]? = some child ∧
      child.verifiers = callee.verifiers ∧
      ∀ (sizes : List Nat) (s : S), sizes.length = callee.naturals → (child.tally sizes s).isSome

theorem isSome_bind {α β : Type} {first : Option α} {rest : α → Option β}
    (here : first.isSome) (after : ∀ value, (rest value).isSome) : (first >>= rest).isSome := by
  obtain ⟨value, rfl⟩ := Option.isSome_iff_exists.mp here
  exact after value

/-- Sizes in scope have values, as many. -/
theorem mapM_at?_isSome {naturals indices : List Nat} : (sizes : List Size) →
    sizes.all (·.wellScoped naturals.length indices.length) = true →
    ∃ values, sizes.mapM (Size.at? naturals indices) = some values ∧
      values.length = sizes.length
  | [], _ => ⟨[], rfl, rfl⟩
  | size :: rest, inScope => by
    simp only [List.all_cons, Bool.and_eq_true] at inScope
    obtain ⟨values, found, long⟩ := mapM_at?_isSome rest inScope.2
    exact ⟨size.eval naturals indices :: values,
      by simp [Size.at?, inScope.1, found], by simp [long]⟩

theorem foldlM_isSome {β : Type} {fold : S → β → Option S}
    (each : ∀ s item, (fold s item).isSome) : (items : List β) → (s : S) →
    (items.foldlM fold s).isSome
  | [], _ => rfl
  | item :: rest, s => by
    rw [List.foldlM_cons]
    exact isSome_bind (each s item) fun _ => foldlM_isSome each rest _

/-- The positions of the marks of the players that a group has are the roles below the group. -/
theorem played_eq (group players : List Nat) :
    (((players.map group.contains).zipIdx.filter (·.1)).map (·.2)) = groupBelow group players := by
  simp [groupBelow, List.zipIdx_map, List.filter_map, Function.comp_def]

mutual

theorem Local.tally_isSome (total : RefusesNothing t) {place : TallyPlace S}
    (fits : PlaceFits d place) : (step : Local) → (indices : List Nat) →
    StepScoped d.place step indices.length → StepReads d place.group.contains step →
    step.passive d.protocols = .ok () → (s : S) → (step.tally t place indices s).isSome
  | .hear _, _, _, _, _, _ => total.hear _ _
  | .draw _, _, _, _, _, _ => total.draw _ _
  | .shared (.compute _ _), _, _, _, _, _ => rfl
  | .check _ _ _, _, _, _, _, _ => rfl
  | .shared (.call _ slot _ _), _, _, read, _, _ => by
    obtain ⟨declared, found, silent⟩ := read
    simp only [Local.tally, fits.quiet slot declared found silent, ↓reduceIte, Option.isSome_some]
  | .hearHandle _ statics, indices, inScope, _, _, s => by
    rw [StepScoped] at inScope
    obtain ⟨values, found, _⟩ := mapM_at?_isSome (naturals := place.naturals) (indices := indices)
      statics.naturals (by rw [fits.naturals]; exact inScope.1)
    simp only [Local.tally, found]
    exact total.hear _ _
  | .branch _ _ everyone _ arms, indices, inScope, read, only, s => by
    rw [StepScoped] at inScope
    simp only [Local.passive] at only
    split at only
    · exact LocalBlock.tallyArms_isSome total fits arms indices inScope read only s
    · cases only
  | .loop bound _ _ (.mk body _), indices, inScope, read, only, s => by
    rw [StepScoped] at inScope
    have counted : Size.at? place.naturals indices bound =
        some (bound.eval place.naturals indices) := by
      simp only [Size.at?, fits.naturals]
      exact ite_eq_left inScope.1
    simp only [Local.tally, counted, Option.bind_eq_bind, Option.bind_some]
    exact foldlM_isSome (fun before round => Local.tallies_isSome total fits body
      (round :: (_ - round - 1) :: indices) inScope.2 read only before) _ _
  | .invoke protocol naturals players _ _ _ _ _ _, indices, inScope, read, only, s => by
    rw [StepScoped] at inScope
    obtain ⟨rfl, callee, called, long⟩ := read
    obtain ⟨values, found, many⟩ := mapM_at?_isSome (naturals := place.naturals)
      (indices := indices) naturals (by rw [fits.naturals]; exact inScope)
    obtain ⟨child, linked, same, there⟩ := fits.children protocol callee called
    simp only [Local.passive, called, played_eq] at only
    split at only
    · rename_i plays
      simp only [Local.tally, linked, found, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left ((beq_iff_eq.mp plays).trans same.symm)]
      exact there _ _ (many.trans long)
    · cases only
  | .given _, _, _, _, only, _ | .say _ _, _, _, _, only, _ | .sayHandle _ _ _, _, _, _, only, _
  | .sendTo _ _ _ _, _, _, _, only, _ | .receiveFrom _ _ _, _, _, _, only, _
  | .pass _, _, _, _, only, _ | .own _, _, _, _, only, _
  | .perform _ _ _ _, _, _, _, only, _ => by cases only
termination_by structural step => step

theorem Local.tallies_isSome (total : RefusesNothing t) {place : TallyPlace S}
    (fits : PlaceFits d place) : (steps : List Local) → (indices : List Nat) →
    StepsScoped d.place steps indices.length → StepsRead d place.group.contains steps →
    Local.allPassive d.protocols steps = .ok () → (s : S) →
    (Local.tallies t place steps indices s).isSome
  | [], _, _, _, _, _ => rfl
  | step :: rest, indices, inScope, read, only, s => by
    rw [StepsScoped] at inScope
    simp only [Local.allPassive] at only
    obtain ⟨_, here, only⟩ := Check.of_bind only
    exact isSome_bind (Local.tally_isSome total fits step indices inScope.1 read.1 here s)
      fun _ => Local.tallies_isSome total fits rest indices inScope.2 read.2 only _
termination_by structural steps => steps

theorem LocalBlock.tallyArms_isSome (total : RefusesNothing t) {place : TallyPlace S}
    (fits : PlaceFits d place) : (arms : List LocalBlock) → (indices : List Nat) →
    ArmsScoped d.place arms indices.length → ArmsRead d place.group.contains arms →
    LocalBlock.armsPassive d.protocols arms = .ok () → (s : S) →
    (LocalBlock.tallyArms t place arms indices s).isSome
  | [], _, _, _, _, _ => rfl
  | [.mk arm _], indices, inScope, read, only, s => by
    rw [ArmsScoped] at inScope
    simp only [LocalBlock.armsPassive] at only
    obtain ⟨_, here, _⟩ := Check.of_bind only
    exact Local.tallies_isSome total fits arm indices inScope.1 read.1 here s
  | .mk arm _ :: next :: rest, indices, inScope, read, only, s => by
    rw [ArmsScoped] at inScope
    simp only [LocalBlock.armsPassive] at only
    obtain ⟨_, here, only⟩ := Check.of_bind only
    exact isSome_bind (Local.tallies_isSome total fits arm indices inScope.1 read.1 here s)
      fun _ => isSome_bind
        (LocalBlock.tallyArms_isSome total fits (next :: rest) indices inScope.2 read.2 only s)
        fun _ => total.join _ _
termination_by structural arms => arms

end

/-! ## What the link gives -/

variable {v : Vocabulary}

/-- A filler of a slot with no operation performs none. -/
theorem quiet_of_fits {n : Nat} {families : List Ty} {bindings : List (List OperationKey)} :
    (declared : List Signature) → (slots : List (Resolved × List Size)) →
    slots.length = declared.length →
    ((declared.zip slots).all fun entry =>
      leadingInScope n entry.2.1.signature.naturals entry.2.2 &&
        (entry.2.1.signature.atLeading n entry.2.2).fills
          (entry.1.atInstance n families bindings)) = true →
    ∀ (slot : Nat) (signature : Signature), declared[slot]? = some signature →
      signature.interface = ⟨[], []⟩ →
      (slots.map (·.1.signature.interface.keys.isEmpty))[slot]? = some true
  | [], _, _, _, _, _, found, _ => by simp at found
  | _ :: _, [], long, _, _, _, _, _ => by simp at long
  | first :: rest, (filler, leading) :: others, long, fits, 0, signature, found, silent => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Signature.fills,
      Signature.atLeading, Signature.atInstance, silent, Interface.at, Interface.within]
      at fits
    have none := fits.1.2.2.2
    cases keys : filler.signature.interface.keys with
    | nil => simp [keys]
    | cons key _ => simp [keys] at none
  | _ :: rest, _ :: others, long, fits, slot + 1, signature, found, silent => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at fits
    simp only [List.getElem?_cons_succ] at found
    simpa using quiet_of_fits rest others (by simpa using long) fits.2 slot signature found silent

/-- Roles that fill others are marked alike. -/
theorem marks_of_fills : (actual expected : List BoundRole) → actual.length = expected.length →
    ((actual.zip expected).all fun (haveRole, wantRole) => haveRole.fills wantRole) = true →
    actual.map (·.publicVerifier) = expected.map (·.publicVerifier)
  | [], [], _, _ => rfl
  | [], _ :: _, long, _ | _ :: _, [], long, _ => by simp at long
  | first :: rest, second :: others, long, fills => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, BoundRole.fills,
      beq_iff_eq] at fills
    simp only [List.map_cons, fills.1.1.1.1.1.1]
    rw [marks_of_fills rest others (by simpa using long)
      (by simpa only [BoundRole.fills] using fills.2)]

/-- The public verifiers of a signature are read off the marks of its roles. -/
theorem verifiers_of_marks {first second : DescriptionSignature}
    (same : first.roles.map (·.publicVerifier) = second.roles.map (·.publicVerifier)) :
    first.verifiers = second.verifiers := by
  have long : first.roles.length = second.roles.length := by simpa using congrArg List.length same
  unfold DescriptionSignature.verifiers
  rw [long]
  congr 1
  funext role
  rw [← List.getElem?_map, ← List.getElem?_map, same]

mutual

/-- **The tally of a checked description is there**: where its public verifiers only hear, a
tally that refuses nothing has a value at as many naturals as the description has. -/
theorem ResolvedDescription.tally_isSome (total : RefusesNothing t) :
    (root : ResolvedDescription) → root.checked v = true → root.passive = true →
    (sizes : List Nat) → sizes.length = naturalsOf root → (s : S) → (root.tally t sizes s).isSome
  | .mk d n families bindings slots packages protocols, checks, only, sizes, long, s => by
    simp only [ResolvedDescription.checked, Description.fits, Header.fits, Bool.and_eq_true,
      beq_iff_eq] at checks
    simp only [ResolvedDescription.passive, Bool.and_eq_true] at only
    simp only [naturalsOf] at long
    have linked := checks.1.1.1.1.1.2
    have filled := linked.1.1.1.1
    obtain ⟨own, below⟩ := only
    have own : d.passive = .ok () := by
      cases outcome : d.passive with
      | ok => rfl
      | error => rw [outcome] at own; cases own
    unfold Description.passive at own
    obtain ⟨layout, laidOut, own⟩ := Check.of_bind own
    dsimp only at own
    split at own
    swap
    · cases own
    split at own
    · rename_i view viewed
      have viewed : d.view d.signature.verifiers = .ok view := by
        unfold Description.view
        rw [laidOut]
        exact viewed
      rw [ResolvedDescription.tally_of_view t viewed ⟨by omega, by simp; omega⟩]
      exact Local.tallies_isSome total ⟨by simp; omega,
        quiet_of_fits d.slots slots filled.1.2 filled.2,
        childTallies_fit total protocols checks.2 below d.protocols (sizes.take n)
          (n := n) (by simp; omega) linked.1.2 linked.2⟩
        view.body.steps [] (view_scoped viewed) (view_reads viewed) own s
    · cases own

/-- The tallies of the linked children fit the protocol slots of the caller. -/
theorem childTallies_fit (total : RefusesNothing t) {n : Nat} {families : List Ty}
    {bindings : List (List OperationKey)} :
    (protocols : List (ResolvedDescription × List Size)) → checkedProtocols v protocols = true →
    passiveAll protocols = true → (declared : List DescriptionSignature) → (own : List Nat) →
    own.length = n → protocols.length = declared.length →
    ((declared.zip protocols).all fun (slot, value, leading) =>
      leadingInScope n value.contract.decision.naturals leading &&
        (value.contract.atLeading n leading).fills (slot.contract n families bindings)) = true →
    ∀ (protocol : Nat) (callee : DescriptionSignature), declared[protocol]? = some callee →
      ∃ child : ChildTally S, (childTallies t own protocols)[protocol]? = some child ∧
        child.verifiers = callee.verifiers ∧
        ∀ (sizes : List Nat) (s : S), sizes.length = callee.naturals →
          (child.tally sizes s).isSome
  | [], _, _, [], _, _, _, _, _, _, found => by simp at found
  | [], _, _, _ :: _, _, _, long, _, _, _, _ => by simp at long
  | _ :: _, _, _, [], _, _, _, _, _, _, found => by simp at found
  | (described, leading) :: others, checks, only, first :: rest, own, outer, long, fits, 0, callee,
      found => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    simp only [checkedProtocols, Bool.and_eq_true] at checks
    simp only [passiveAll, Bool.and_eq_true] at only
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, leadingInScope,
      ProtocolContract.fills, decide_eq_true_eq, beq_iff_eq] at fits
    obtain ⟨⟨⟨few, inScope⟩, ⟨decides, many⟩, fills⟩, _⟩ := fits
    refine ⟨_, by rw [childTallies, List.getElem?_cons_zero], ?_, fun sizes s given => ?_⟩
    · refine verifiers_of_marks ?_
      have marks := marks_of_fills _ _ many fills
      cases described
      simpa [ProtocolContract.atLeading, ResolvedDescription.contract, ResolvedDescription.source,
        DescriptionSignature.contract, BoundRole.atLeading, Role.atInstance, Function.comp_def]
        using marks
    · obtain ⟨leads, read, counted⟩ := mapM_at?_isSome (naturals := own) (indices := []) leading
        (by
          rw [outer]
          exact List.all_eq_true.mpr fun size member =>
            (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp inScope size member).1)
      simp only [read, Option.bind_eq_bind, Option.bind_some]
      refine ResolvedDescription.tally_isSome total described checks.1 only.1 _ ?_ s
      have naturals : described.contract.decision.naturals = naturalsOf described := by
        cases described
        rfl
      simp only [Signature.fills, Bool.and_eq_true, beq_iff_eq] at decides
      have equal := decides.1.1.1
      simp only [ProtocolContract.atLeading, Signature.atLeading, DescriptionSignature.contract,
        Signature.atInstance, DescriptionSignature.decision, naturals] at equal
      rw [naturals] at few
      simp only [List.length_append, counted, given]
      omega
  | (described, leading) :: others, checks, only, first :: rest, own, outer, long, fits,
      protocol + 1, callee, found => by
    simp only [checkedProtocols, Bool.and_eq_true] at checks
    simp only [passiveAll, Bool.and_eq_true] at only
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at fits
    simp only [List.getElem?_cons_succ] at found
    simpa only [childTallies, List.getElem?_cons_succ] using
      childTallies_fit total others checks.2 only.2 rest own outer (by simpa using long)
        (by simpa only [Bool.and_eq_true] using fits.2) protocol callee found

end

end

end Demonstrandum.Source
