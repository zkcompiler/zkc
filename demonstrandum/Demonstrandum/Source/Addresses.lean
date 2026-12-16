module

public import Demonstrandum.Source.Meaning

/-!
# A run at other addresses

A place keeps the address of each role apart from the naturals of the description, and of the
steps of a group only a private send and a call read an address. So steps with no private send
run alike at any addresses, where the calls that they make do (`Local.runs_moved`); and a call
does where what fills the child's place is given other addresses to the same effect
(`LocalPlace.call_moved`).

For a linked description this is one level of its tree (`ResolvedDescription.run_moved`): the
run of a group whose view has no private send is its run at any other addresses of as many
roles, where each child that the view calls runs alike, for the roles below, at any addresses of
as many players. At a tree in hand the levels are closed one by one, from the leaves. That every
tree whose public verifiers only hear closes so is not stated here: it asks of the link that a
linked child has the roles and the verifiers that its slot declares.
-/

namespace Quod.Datum

open Demonstrandum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## Steps with no private send -/

mutual

/-- Whether a local step reads no address but in a call that `calls` admits, by the slot and
the players that the call names: it is no private send, and neither is a step of its arms or of
its body. -/
def Local.channelFree (calls : Nat → List Nat → Bool) : Local → Bool
  | .hear _ | .draw _ | .given _ | .hearHandle _ _ | .say _ _ | .sayHandle _ _ _ | .pass _
  | .shared _ | .own _ | .perform _ _ _ _ | .check _ _ _ => true
  | .sendTo _ _ _ _ | .receiveFrom _ _ _ => false
  | .branch _ _ _ _ arms => LocalBlock.allChannelFree calls arms
  | .loop _ _ _ (.mk body _) => Local.allChannelFree calls body
  | .invoke protocol _ players _ _ _ _ _ _ => calls protocol players
termination_by structural step => step

/-- Whether local steps all read no address but in a call that `calls` admits. -/
def Local.allChannelFree (calls : Nat → List Nat → Bool) : List Local → Bool
  | [] => true
  | step :: rest => step.channelFree calls && Local.allChannelFree calls rest
termination_by structural steps => steps

/-- Whether the steps of every arm read no address but in a call that `calls` admits. -/
def LocalBlock.allChannelFree (calls : Nat → List Nat → Bool) : List LocalBlock → Bool
  | [] => true
  | .mk steps _ :: rest =>
    Local.allChannelFree calls steps && LocalBlock.allChannelFree calls rest
termination_by structural blocks => blocks

end

/-! ## The steps at other addresses -/

/-- A place at other addresses. -/
abbrev _root_.Demonstrandum.LocalPlace.movedTo (place : LocalPlace I) (addresses : List Nat) :
    LocalPlace I :=
  { place with addresses := addresses }

/-- The calls that `calls` admits are made alike at the addresses `moved`. -/
def _root_.Demonstrandum.LocalPlace.CallsAlike (place : LocalPlace I) (moved : List Nat)
    (calls : Nat → List Nat → Bool) : Prop :=
  ∀ protocol players, calls protocol players = true →
    ∀ indices held naturals arguments,
      (place.movedTo moved).call indices held protocol naturals players arguments =
        place.call indices held protocol naturals players arguments

variable (place : LocalPlace I) (moved : List Nat) (calls : Nat → List Nat → Bool)

mutual

/-- **A step with no private send runs alike at other addresses**, where its calls do. -/
theorem Local.run_moved (alike : place.CallsAlike moved calls) :
    (step : Local) → step.channelFree calls = true →
    ∀ indices held, step.run (place.movedTo moved) indices held = step.run place indices held
  | .hear _, _, _, _ => rfl
  | .draw _, _, _, _ => rfl
  | .given _, _, _, _ => rfl
  | .hearHandle _ _, _, _, _ => rfl
  | .say _ _, _, _, _ => rfl
  | .sayHandle _ _ _, _, _, _ => rfl
  | .pass _, _, _, _ => rfl
  | .shared _, _, _, _ => rfl
  | .own _, _, _, _ => rfl
  | .perform _ _ _ _, _, _, _ => rfl
  | .check _ _ _, _, _, _ => rfl
  | .sendTo _ _ _ _, free, _, _ => by simp [Local.channelFree] at free
  | .receiveFrom _ _ _, free, _, _ => by simp [Local.channelFree] at free
  | .branch form subject amongEveryone results arms, free, indices, held => by
    have arm : ∀ position values,
        LocalBlock.runArm (place.movedTo moved) amongEveryone arms 0 position indices values =
          LocalBlock.runArm place amongEveryone arms 0 position indices values :=
      fun position values =>
        LocalBlock.runArm_moved alike amongEveryone arms (by simpa [Local.channelFree] using free)
          0 position indices values
    simp only [Local.run, arm]
  | .loop bound carried over (.mk steps positions), free, indices, held => by
    have body : ∀ inner values,
        Local.runs (place.movedTo moved) steps inner values = Local.runs place steps inner values :=
      Local.runs_moved alike steps (by simpa [Local.channelFree] using free)
    simp only [Local.run, body]
  | .invoke protocol naturals players claim witnesses _ _ _ results, free, indices, held => by
    simp only [Local.run,
      alike protocol players (by simpa [Local.channelFree] using free) indices held naturals]

/-- **Steps with no private send run alike at other addresses**, where their calls do. -/
theorem Local.runs_moved (alike : place.CallsAlike moved calls) :
    (steps : List Local) → Local.allChannelFree calls steps = true →
    ∀ indices held,
      Local.runs (place.movedTo moved) steps indices held = Local.runs place steps indices held
  | [], _, _, _ => rfl
  | step :: rest, free, indices, held => by
    simp only [Local.allChannelFree, Bool.and_eq_true] at free
    have tail : ∀ values, Local.runs (place.movedTo moved) rest indices values =
        Local.runs place rest indices values :=
      Local.runs_moved alike rest free.2 indices
    simp only [Local.runs, Local.run_moved alike step free.1 indices held, tail]

/-- The arm at a position, of arms with no private send, runs alike at other addresses. -/
theorem LocalBlock.runArm_moved (alike : place.CallsAlike moved calls) (amongEveryone : Bool) :
    (arms : List LocalBlock) → LocalBlock.allChannelFree calls arms = true →
    ∀ index position indices held,
      LocalBlock.runArm (place.movedTo moved) amongEveryone arms index position indices held =
        LocalBlock.runArm place amongEveryone arms index position indices held
  | [], _, _, _, _, _ => rfl
  | .mk steps positions :: rest, free, index, 0, indices, held => by
    simp only [LocalBlock.allChannelFree, Bool.and_eq_true] at free
    simp only [LocalBlock.runArm, Local.runs_moved alike steps free.1 indices held]
  | .mk steps positions :: rest, free, index, position + 1, indices, held => by
    simp only [LocalBlock.allChannelFree, Bool.and_eq_true] at free
    simpa only [LocalBlock.runArm] using
      LocalBlock.runArm_moved alike amongEveryone rest free.2 (index + 1) position indices held

end

/-- **A view with no private send runs alike at other addresses**, where its calls do. -/
theorem View.run_moved (alike : place.CallsAlike moved calls) (view : View)
    (free : Local.allChannelFree calls view.body.steps = true) (values : List (Val I.carrier)) :
    view.run (place.movedTo moved) values = view.run place values := by
  simp only [View.run, Local.runs_moved place moved calls alike view.body.steps free]

/-! ## A call at other addresses -/

/-- Players have addresses exactly where each is a role. -/
theorem addressed_isSome (addresses : List Nat) : (players : List Nat) →
    (players.mapM (addresses[·]?)).isSome = players.all (· < addresses.length)
  | [] => rfl
  | player :: rest => by
    rw [List.mapM_cons, List.all_cons, ← addressed_isSome addresses rest]
    by_cases within : player < addresses.length
    · cases rest.mapM (addresses[·]?) <;> simp [within]
    · simp [within]

/-- The addresses of players are as many as the players. -/
theorem addressed_length {addresses : List Nat} : (players chosen : List Nat) →
    players.mapM (addresses[·]?) = some chosen → chosen.length = players.length
  | [], chosen, found => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at found
    subst found
    rfl
  | player :: rest, chosen, found => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at found
    obtain ⟨_, _, others, tail, rfl⟩ := found
    simp [addressed_length rest others tail]

/-- **A call is made alike at other addresses of as many roles**, where what fills the child's
place does the same at the naturals of the call followed by any addresses of as many players. -/
theorem _root_.Demonstrandum.LocalPlace.call_moved (same : moved.length = place.addresses.length)
    (protocol : Nat) (players : List Nat)
    (child : ∀ filler, place.child protocol players = some filler →
      ∀ sizes first second, first.length = players.length → second.length = players.length →
        filler (sizes ++ first) = filler (sizes ++ second))
    (indices : List Nat) (held : List (Val I.carrier)) (naturals : List Size)
    (arguments : List Nat) :
    (place.movedTo moved).call indices held protocol naturals players arguments =
      place.call indices held protocol naturals players arguments := by
  have both : (players.mapM (moved[·]?)).isSome = (players.mapM (place.addresses[·]?)).isSome := by
    rw [addressed_isSome, addressed_isSome, same]
  simp only [LocalPlace.call]
  cases there : players.mapM (moved[·]?) with
  | none =>
    cases here : players.mapM (place.addresses[·]?) with
    | none => rfl
    | some _ => simp [there, here] at both
  | some second =>
    cases here : players.mapM (place.addresses[·]?) with
    | none => simp [there, here] at both
    | some first =>
      have appended : ∀ chosen : List Nat,
          (naturals ++ chosen.map Size.literal).mapM (sized place.naturals indices) =
            (naturals.mapM (sized place.naturals indices)).map (· ++ chosen) := by
        intro chosen
        rw [List.mapM_append, sized_literals]
        cases naturals.mapM (sized place.naturals indices) <;> rfl
      simp only [callMeaning, appended]
      cases filled : place.child protocol players with
      | none => rfl
      | some filler =>
        cases naturals.mapM (sized place.naturals indices) with
        | error _ => rfl
        | ok sizes =>
          cases inScope (valuesAt held arguments) with
          | error _ => rfl
          | ok values =>
            exact congrFun (child filler filled sizes second first
              (addressed_length players second there) (addressed_length players first here))
              values

/-! ## A linked description at other addresses -/

/-- What links a child at a position: the child's run, its leading sizes first. -/
theorem protocolRuns_getElem? (own : List Nat) :
    (children : List (ResolvedDescription × List Size)) → (position : Nat) →
    (protocolRuns I own children)[position]? =
      children[position]?.map fun entry => fun group given values =>
        match entry.2.mapM (sized own []) with
        | .ok sizes => entry.1.run I group (sizes ++ given) values
        | .error which => exit which
  | [], _ => by simp [protocolRuns]
  | (_, _) :: _, 0 => by
    simp [protocolRuns]
    rfl
  | (_, _) :: rest, position + 1 => by
    simpa [protocolRuns] using protocolRuns_getElem? own rest position

/-- **A linked description runs alike at other addresses of its roles, one level of its
tree.** The view of the group has no private send, and each child that it calls runs alike, for
the roles below, at any addresses of as many players as the call names. Then the run of the
group at the naturals and the addresses of the roles is its run at any other addresses of as
many roles. -/
theorem ResolvedDescription.run_moved (source : Description) (own : Nat) (families : List Ty)
    (bindings : List (List OperationKey)) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size))
    (protocols : List (ResolvedDescription × List Size)) (group : List Nat)
    (calls : Nat → List Nat → Bool)
    (free : ∀ view, source.view group = .ok view →
      Local.allChannelFree calls view.body.steps = true)
    (children : ∀ protocol players, calls protocol players = true →
      ∀ child leading, protocols[protocol]? = some (child, leading) →
        ∀ sizes first second, first.length = players.length → second.length = players.length →
          child.run I (groupBelow group players) (sizes ++ first) =
            child.run I (groupBelow group players) (sizes ++ second))
    (sizes first second : List Nat) (firstCount : first.length = source.signature.roles.length)
    (secondCount : second.length = source.signature.roles.length) :
    (ResolvedDescription.mk source own families bindings slots packages protocols).run I group
        (sizes ++ first) =
      (ResolvedDescription.mk source own families bindings slots packages protocols).run I group
        (sizes ++ second) := by
  funext values
  simp only [ResolvedDescription.run]
  cases viewed : source.view group with
  | error _ => rfl
  | ok view =>
    have fits : (own ≤ (sizes ++ first).length) = (own ≤ (sizes ++ second).length) := by
      simp only [List.length_append, firstCount, secondCount]
    have tested : ((sizes ++ first).drop own).length = ((sizes ++ second).drop own).length := by
      simp only [List.length_drop, List.length_append, firstCount, secondCount]
    simp only [fits, tested]
    split
    · rename_i within
      split
      · rename_i passed
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_drop, List.length_append,
          secondCount] at passed
        simp only [List.length_append, secondCount] at within
        have held : (sizes.drop own).length = source.signature.naturals := by
          rw [List.length_drop]
          omega
        have inside : own ≤ sizes.length := by omega
        simp only [List.take_append_of_le_length inside, List.drop_append_of_le_length inside,
          List.take_left' held, List.drop_left' held]
        let place : LocalPlace I :=
          { environment :=
              ⟨families.map (Ty.family (sizes.take own) [] []), meanings I (sizes.take own) slots,
                packageMeanings I (sizes.take own) packages⟩
            child := fun protocol players =>
              (protocolRuns I (sizes.take own) protocols)[protocol]?.map
                (· (groupBelow group players))
            naturals := sizes.drop own
            addresses := second }
        refine View.run_moved place first calls (fun protocol players admitted => ?_) view
          (free view viewed) values
        refine LocalPlace.call_moved place first (firstCount.trans secondCount.symm) protocol
          players fun filler filled given one two oneCount twoCount => ?_
        change (protocolRuns I (sizes.take own) protocols)[protocol]?.map
          (· (groupBelow group players)) = some filler at filled
        simp only [protocolRuns_getElem?, Option.map_eq_some_iff] at filled
        obtain ⟨_, ⟨⟨child, leading⟩, found, rfl⟩, rfl⟩ := filled
        funext values
        cases leading.mapM (sized (sizes.take own) []) with
        | error _ => rfl
        | ok lead =>
          simp only [← List.append_assoc]
          exact congrFun (children protocol players admitted child leading found (lead ++ given)
            one two oneCount twoCount) values
      · rfl
    · rfl

end

end Quod.Datum
