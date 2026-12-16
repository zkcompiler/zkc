module

public import Demonstrandum.Source.Follows.Root

/-!
# A call that follows its child

A call is one step. The group runs what fills the child's place and keeps the three parts of
what it returns; the reader takes the child's entry of the transcript and asks the child's
decision. The rule (`FollowsAt.call`) is stated with the child any part whose transcript is the
packet that its run returns: nothing of the child is evaluated. It asks of the child that its
hearing is the call's, that a packet reached has its three parts and as many results as the call
keeps, that the reader's child judges the packet's wire as the part accepts the packet, and that
at an acceptance that a path reaches the output accepted is the packet's
(`Interaction.Selects`). The frame after holds the packet: a later step of the parent runs on
what the child's run returned, whether or not its decision accepts. Of the packet the group
holds as many results as the call keeps (`resultsAt`), so that where each later value stands
does not depend on the packet.

A linked child gives the first and the third of these by the link alone, with the child a
variable (`FollowsAt.linked`): the call at the place of a linked description is the linked
child's run for the roles below (`LocalPlace.call_filled`, `protocolRuns_at`), and the reader's
child is the linked child's decision (`linkedDecisions_at`); so the part is the child's detailed
interaction (`Exported.detailed`). What is left is about the two signatures and the parent's
own frame: the players are roles of the parent, the roles below are the child's public
verifiers, and the values named are the claim and no witness; and about the child, that its
public verifiers run at the addresses of the players as at `0, 1, …`, which is so as written
where the call names the child's roles in order, and otherwise is closed level by level of the
child's tree (`Quod.Datum.ResolvedDescription.run_moved`). The place keeps the addresses apart
from the naturals, so the live group and the reader size the call at the same naturals.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type} {Before : Type}

/-! ## The link -/

/-- The players of a call that are roles of a description at the addresses `0, 1, …` have
themselves as their addresses. -/
theorem addresses_range (roles : Nat) : (players : List Nat) →
    players.all (· < roles) = true → players.mapM ((List.range roles)[·]?) = some players
  | [], _ => rfl
  | player :: rest, within => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at within
    simp [List.mapM_cons, List.getElem?_range within.1, addresses_range roles rest within.2]

/-- A call at a place is what fills the child's place, at the sizes of the call followed by the
addresses of its players, and at the values named. -/
theorem LocalPlace.call_filled (place : LocalPlace I) (indices : List Nat)
    (held : List (Val I.carrier)) (protocol : Nat) (naturals : List Size)
    (players arguments : List Nat) (filler : Meaning I) (sizes addresses : List Nat)
    (values : List (Val I.carrier)) (filled : place.child protocol players = some filler)
    (sizedHere : naturals.mapM (sized place.naturals indices) = .ok sizes)
    (addressed : players.mapM (place.addresses[·]?) = some addresses)
    (found : valuesAt held arguments = some values) :
    place.call indices held protocol naturals players arguments =
      filler (sizes ++ addresses) values := by
  have all : (naturals ++ addresses.map Size.literal).mapM (sized place.naturals indices) =
      .ok (sizes ++ addresses) := by
    rw [List.mapM_append, sizedHere, sized_literals]
    rfl
  simp only [LocalPlace.call, addressed, callMeaning, filled, Option.toList,
    List.getElem?_cons_zero, all, found, inScope, bind, Except.bind, pure, Except.pure]

/-- The run that links a child at a position: the child's run, its leading sizes first. -/
theorem protocolRuns_at (own : List Nat) :
    (children : List (ResolvedDescription × List Size)) → (position : Nat) →
    (child : ResolvedDescription) → (leading : List Size) → (sizes : List Nat) →
    children[position]? = some (child, leading) →
    leading.mapM (sized own []) = .ok sizes →
    (protocolRuns I own children)[position]? =
      some fun group given values => child.run I group (sizes ++ given) values
  | [], _, _, _, _, found, _ => by simp at found
  | (first, lead) :: rest, 0, child, leading, sizes, found, sized => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    simp only [protocolRuns, List.getElem?_cons_zero, sized]
  | _ :: rest, position + 1, child, leading, sizes, found, sized => by
    simp only [List.getElem?_cons_succ] at found
    simpa only [protocolRuns, List.getElem?_cons_succ] using
      protocolRuns_at own rest position child leading sizes found sized

/-- The decision that links a child at a position: the child's decision, its leading sizes
first. -/
theorem linkedDecisions_at (own : List Nat) :
    (children : List (ResolvedDescription × List Size)) → (position : Nat) →
    (child : ResolvedDescription) → (leading : List Size) → (sizes : List Nat) →
    children[position]? = some (child, leading) →
    leading.mapM (sized own []) = .ok sizes →
    (linkedDecisions I own children)[position]? =
      some fun given claim transcript => linkedDecision I child (sizes ++ given) claim transcript
  | [], _, _, _, _, found, _ => by simp at found
  | (first, lead) :: rest, 0, child, leading, sizes, found, sized => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    simp only [linkedDecisions, List.getElem?_cons_zero, sized]
  | _ :: rest, position + 1, child, leading, sizes, found, sized => by
    simp only [List.getElem?_cons_succ] at found
    simpa only [linkedDecisions, List.getElem?_cons_succ] using
      linkedDecisions_at own rest position child leading sizes found sized

/-! ## A call, with the child a variable -/

/-- The first parts of a tuple of as many parts are its parts. -/
theorem partsOf_all (values : List (Val I.carrier)) :
    partsOf values.length (.tuple values) = .ok values := by
  cases values with
  | nil => rfl
  | cons head rest => simp [partsOf]

/-- **The frame after a call** that keeps a number of results: the group holds the results, the
output claim and the wire of what the child's run returned, the reader the output claim and the
wire. -/
@[expose] def Frame.called (first : Frame I Before) (kept : Nat) :
    Frame I (Before × Val I.carrier) where
  live after := (resultsAt kept after.2).reverse ++ outputOf after.2 :: wireOf after.2 ::
    first.live after.1
  shown after := outputOf after.2 :: wireOf after.2 :: first.shown after.1

/-- **A call follows its child.** The child is any part whose transcript is the packet that its
run returns. Of the child: its hearing is the call's, a packet that a path reaches has its three
parts and as many results as the call keeps, the reader's child judges the packet's wire as the
part accepts the packet, and at a reached acceptance the output is the packet's. -/
theorem FollowsAt.call (site : Site I Message) (first : Frame I Before)
    (protocol : Nat) (naturals : List Size) (players : List Nat) (claimAt : Nat)
    (witnesses : List Nat) (played : List Bool) (output wire : Ty) (results : List Ty)
    (readerPlayers : List Nat) (shownAt : Nat) (readerWitnesses : List Nat)
    (readerPlayed : List Bool) (readerOutput readerWire : Ty) (readerResults : List Ty)
    (child : Part I Message (Val I.carrier) (Val I.carrier) (Val I.carrier))
    (claim : Before → Val I.carrier) (frame : Before)
    (selected : child.Selects fun _ packet => outputOf packet)
    (returns : hearingOfBy I site.read (site.place.call site.indices (first.live frame)
        protocol naturals players (claimAt :: witnesses)) = child.hearing (claim frame))
    (shaped : ∀ path packet,
      (child.hearing (claim frame)).advance path = some (.done packet) →
      ∃ fields given kept, packet = .tuple [fields, given, .tuple kept] ∧
        kept.length = results.length)
    (decision : ChildDecision I) (sizes : List Nat)
    (linked : site.bench.children[protocol]? = some decision)
    (sizedHere : naturals.mapM (sized site.bench.naturals site.indices) = .ok sizes)
    (argument : (first.shown frame)[shownAt]? = some (claim frame))
    (judged : ∀ packet result,
      answeredBy I site.answers (decision sizes (claim frame) (wireOf packet)) = some result ↔
        child.accepts (claim frame) packet result) :
    FollowsAt site first
      (first.called results.length)
      [.invoke protocol naturals players claimAt witnesses played output wire results]
      [.invoke protocol naturals readerPlayers shownAt readerWitnesses readerPlayed readerOutput
        readerWire readerResults]
      (child.inFrame claim fun frame packet _ => (frame, packet))
      (fun frame packet => (frame, packet)) (fun _ packet => [wireOf packet]) frame := by
  unfold FollowsAt
  have run : Hearing.InStep (fun packet transcript => packet = transcript)
      (hearingOfBy I site.read (site.place.call site.indices (first.live frame) protocol naturals
        players (claimAt :: witnesses))) (child.hearing (claim frame)) :=
    returns ▸ Hearing.InStep.refl _
  simp only [Local.runs, Local.run, bind_assoc, hearingOfBy_bind, Interaction.inFrame]
  rw [← Hearing.bind_done (child.hearing (claim frame))]
  refine run.reached.bind ?_
  rintro _ packet ⟨rfl, path, _, reached⟩
  obtain ⟨fields, given, kept, rfl, lengthEq⟩ := shaped path _ reached
  have unpack : partsOf results.length (.tuple kept : Val I.carrier) = .ok kept :=
    lengthEq ▸ partsOf_all kept
  simp only [show partsOf 3 (.tuple [fields, given, .tuple kept] : Val I.carrier) =
    .ok [fields, given, .tuple kept] from rfl,
    bind, Except.bind, unpack, pure, Except.pure]
  have kept' : resultsAt results.length (.tuple [fields, given, .tuple kept] : Val I.carrier) =
      kept := lengthEq ▸ padded_all kept
  refine Hearing.InStep.done ⟨by simp only [Frame.called, kept']; rfl, ?_⟩
  intro before after result
  have judge := fun accepted => judged (.tuple [fields, given, .tuple kept]) accepted
  have chosen := fun accepted =>
    selected (claim frame) path (.tuple [fields, given, .tuple kept]) accepted reached
  change ∀ accepted, answeredBy I site.answers (decision sizes (claim frame) fields) =
    some accepted ↔ _ at judge
  change ∀ accepted, _ → given = accepted at chosen
  change answeredBy I site.answers (Local.decidesAll site.bench _ site.indices
    (.tuple (before ++ [fields] ++ after)) before.length (first.shown frame)) = _ ↔ _
  simp only [Local.decidesAll, Local.decides, entryAt_slice, linked, sizedHere, argument,
    pure_bind, answeredBy_bind, Option.bind_eq_some_iff, answeredBy_pure,
    Option.some.injEq, map_eq_bind_pure_comp, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨accepted, passed, rfl⟩, rfl⟩
    have yes := (judge accepted).mp passed
    have same := chosen accepted yes
    subst same
    exact ⟨⟨_, yes, trivial⟩, by simp [Frame.called, outputOf, wireOf]⟩
  · rintro ⟨⟨accepted, yes, _⟩, rfl⟩
    have same := chosen accepted yes
    subst same
    exact ⟨_, ⟨_, (judge _).mpr yes, rfl⟩, by simp [Frame.called, outputOf, wireOf]⟩

/-! ## A call of a linked child -/

/-- **A call of a linked child follows the child's detailed interaction**, with the child a
variable. The steps stand at the place and the bench of the parent, at any public naturals in
scope. Of the two signatures and the parent's frame: the players are roles of the parent; the
roles of the child that the parent's public verifiers play are the child's public verifiers; the
values named are the claim and no witness. Of the child: its public verifiers run at the
players as at the addresses `0, 1, …`, which is so as written where the call names the child's
roles in order; a packet reached has as many results as the call keeps, and at a reached
acceptance the output is the packet's. The live group and the reader size the call at the same
naturals, since a place keeps the addresses apart. -/
theorem FollowsAt.linked (site : Site I Message) (first : Frame I Before)
    (source : Description) (own : Nat) (families : List Ty) (bindings : List (List OperationKey))
    (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))
    (protocols : List (ResolvedDescription × List Size)) (given : List Nat)
    (placed : site.place = placeOf I (.mk source own families bindings slots packages protocols)
      source.signature.verifiers (given ++ List.range source.signature.roles.length))
    (benched : site.bench =
      benchOf I (.mk source own families bindings slots packages protocols) given)
    (counted : given.length = own + source.signature.naturals)
    (protocol : Nat) (naturals : List Size) (players : List Nat) (claimAt : Nat)
    (witnesses : List Nat) (played : List Bool) (output wire : Ty) (results : List Ty)
    (readerPlayers : List Nat) (shownAt : Nat) (readerWitnesses : List Nat)
    (readerPlayed : List Bool) (readerOutput readerWire : Ty) (readerResults : List Ty)
    (child : Exported v) (leading : List Size) (leadingSizes sizes : List Nat)
    (claim : Before → Val I.carrier) (frame : Before)
    (linked : protocols[protocol]? = some (child.description, leading))
    (leads : leading.mapM (sized (given.take own) []) = .ok leadingSizes)
    (sizedHere : naturals.mapM (sized (given.drop own) site.indices) = .ok sizes)
    (roles : players.all (· < source.signature.roles.length) = true)
    (below : groupBelow source.signature.verifiers players =
      child.description.source.signature.verifiers)
    (moved : child.description.run I child.description.source.signature.verifiers
        (leadingSizes ++ (sizes ++ players)) =
      child.description.run I child.description.source.signature.verifiers
        (leadingSizes ++
          (sizes ++ List.range child.description.source.signature.roles.length)))
    (named : valuesAt (first.live frame) (claimAt :: witnesses) =
      some (claim frame :: child.description.source.signature.verifiers.map fun _ => .tuple []))
    (argument : (first.shown frame)[shownAt]? = some (claim frame))
    (selected : (child.detailed I site.read site.answers (leadingSizes ++ sizes)).Selects
      fun _ packet => outputOf packet)
    (shaped : ∀ path packet,
      ((child.detailed I site.read site.answers (leadingSizes ++ sizes)).hearing
        (claim frame)).advance path = some (.done packet) →
      ∃ fields returned kept, packet = .tuple [fields, returned, .tuple kept] ∧
        kept.length = results.length) :
    FollowsAt site first
      (first.called results.length)
      [.invoke protocol naturals players claimAt witnesses played output wire results]
      [.invoke protocol naturals readerPlayers shownAt readerWitnesses readerPlayed readerOutput
        readerWire readerResults]
      ((child.detailed I site.read site.answers (leadingSizes ++ sizes)).inFrame claim
        fun frame packet _ => (frame, packet))
      (fun frame packet => (frame, packet)) (fun _ packet => [wireOf packet]) frame := by
  have fits : own ≤ given.length := by omega
  have taken : (given ++ List.range source.signature.roles.length).take own = given.take own :=
    List.take_append_of_le_length fits
  have dropped : (given ++ List.range source.signature.roles.length).drop own =
      given.drop own ++ List.range source.signature.roles.length :=
    List.drop_append_of_le_length fits
  have held : (given.drop own).length = source.signature.naturals := by
    rw [List.length_drop]
    omega
  have live : site.place.naturals = given.drop own := by
    rw [placed]
    simp only [placeOf, dropped, List.take_left' held]
  have addresses : site.place.addresses = List.range source.signature.roles.length := by
    rw [placed]
    simp only [placeOf, dropped, List.drop_left' held]
  refine FollowsAt.call site first protocol naturals players claimAt witnesses played output wire
    results readerPlayers shownAt readerWitnesses readerPlayed readerOutput readerWire
    readerResults _ claim frame selected ?_ shaped
    (fun given claim transcript =>
      linkedDecision I child.description (leadingSizes ++ given) claim transcript) sizes ?_
    (by rw [benched]; exact sizedHere) argument (fun _ _ => Iff.rfl)
  · rw [LocalPlace.call_filled site.place site.indices (first.live frame) protocol naturals
      players (claimAt :: witnesses)
      (fun given values => child.description.run I (groupBelow source.signature.verifiers players)
        (leadingSizes ++ given) values)
      sizes players _ ?_ (by rw [live]; exact sizedHere)
      (by rw [addresses]; exact addresses_range _ players roles) named]
    · simp only [Exported.detailed, below, moved, List.append_assoc]
    · rw [placed]
      simp only [placeOf, taken,
        protocolRuns_at (I := I) (given.take own) protocols protocol child.description leading
          leadingSizes linked leads, Option.map_some]
  · rw [benched]
    exact linkedDecisions_at (I := I) (given.take own) protocols protocol child.description
      leading leadingSizes linked leads

end

end Demonstrandum.Source
