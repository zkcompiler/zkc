module

public import Demonstrandum.Source.Program.Scope

/-!
# The call sites of the live code

The code of a local description numbers its calls in instruction order, across all arms and
loop bodies, and the slot of a call is the slot after the description's own at the number of
the call. A step only adds call sites after those before it: the sites at any point of the
code are the first sites of the whole code, which is what lets one filling of the slots serve
every call.
-/

namespace Demonstrandum.Source

open Quod.Datum

public section

theorem unpack_sites (level part : Nat) (types : List Ty) (scope : CodeScope) :
    (CodeScope.unpack level part types scope).2.sites = scope.sites :=
  (CodeScope.unpack_scope level part types scope).2.2

/-- The site that a call adds is the site at its number among any sites that begin with those
after the call. -/
theorem site_of_prefix {sites : Array CallSite} {site : CallSite} {final : List CallSite}
    (within : (sites.push site).toList <+: final) : final[sites.size]? = some site := by
  obtain ⟨more, rfl⟩ := within
  simp

mutual

/-- **A step only adds call sites**: the sites before its code are the first of those after. -/
theorem program_sites (addresses base : Nat) :
    (step : Local) → (scope : CodeScope) → (code : List Statement) → (after : CodeScope) →
    step.program addresses base scope = .ok (code, after) →
    scope.sites.toList <+: after.sites.toList
  | .hear _, scope, code, after, built | .draw _, scope, code, after, built
  | .given _, scope, code, after, built | .hearHandle _ _, scope, code, after, built
  | .receiveFrom _ _ _, scope, code, after, built | .check _ _ _, scope, code, after, built => by
    simp only [Local.program, pure, Except.pure] at built
    obtain ⟨_, rfl⟩ := Except.ok.inj built
    exact List.prefix_refl _
  | .say _ value, scope, code, after, built | .sendTo _ _ _ value, scope, code, after, built
  | .pass value, scope, code, after, built => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases leveled : scope.level value <;> simp only [leveled] at built
    · cases built
    obtain ⟨_, rfl⟩ := Except.ok.inj built
    exact List.prefix_refl _
  | .sayHandle _ _ payload, scope, code, after, built => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases placed : scope.position payload <;> simp only [placed] at built
    · cases built
    obtain ⟨_, rfl⟩ := Except.ok.inj built
    exact List.prefix_refl _
  | .shared action, scope, code, after, built | .own action, scope, code, after, built => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases coded : action.code scope <;> simp only [coded] at built
    · cases built
    obtain ⟨_, rfl⟩ := Except.ok.inj built
    exact List.prefix_refl _
  | .perform _ _ _ arguments, scope, code, after, built => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases mapped : arguments.mapM scope.position <;> simp only [mapped] at built
    · cases built
    obtain ⟨_, rfl⟩ := Except.ok.inj built
    exact List.prefix_refl _
  | .invoke _ _ _ _ _ _ _ _ _, scope, code, after, built => by
    rw [(Local.program_invoke built).2.1, Array.toList_push]
    exact List.prefix_append _ _
  | .branch form subject amongEveryone results arms, scope, code, after, built => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases selected : scope.position subject <;> simp only [selected] at built
    · cases built
    cases armed : LocalBlock.programArms addresses base
        (if amongEveryone then some (.variant (LocalBlock.transcripts arms)) else none)
        form.binds
        (.tuple ((if amongEveryone then some (Ty.variant (LocalBlock.transcripts arms))
          else none).toList ++ results)) 0 arms scope with
    | error _ => simp only [armed] at built; cases built
    | ok pair =>
      obtain ⟨bodies, sites⟩ := pair
      simp only [armed] at built
      have grown := programArms_sites addresses base _ form.binds _ arms 0 scope bodies sites armed
      obtain ⟨_, rfl⟩ := Except.ok.inj built
      rw [unpack_sites]
      cases amongEveryone <;> exact grown
  | .loop bound carried over (.mk steps positions), scope, code, after, built => by
    simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
    cases read : over.mapM scope.level <;> simp only [read] at built
    · cases built
    cases stepsBuilt : Local.programs addresses base steps
        (CodeScope.unpack (over.foldl (fun (inner : CodeScope) _ => inner.bind)
            { scope.extra with wire := [] }).depth 0 (carried.map (·.1.atCarried))
          (over.foldl (fun (inner : CodeScope) _ => inner.bind)
            { scope.extra with wire := [] }).extra).2 with
    | error _ => simp only [stepsBuilt] at built; cases built
    | ok pair =>
      obtain ⟨statements, last⟩ := pair
      simp only [stepsBuilt] at built
      have grown := programs_sites addresses base steps _ statements last stepsBuilt
      rw [unpack_sites] at grown
      have start : (over.foldl (fun (inner : CodeScope) _ => inner.bind)
          { scope.extra with wire := [] }).extra.sites = scope.sites :=
        foldl_bind_sites over _
      rw [start] at grown
      cases nextBuilt : positions.mapM last.extra.position <;> simp only [nextBuilt] at built
      · cases built
      cases initialBuilt : carried.mapM (fun pair => scope.position pair.2) <;>
        simp only [initialBuilt] at built
      · cases built
      obtain ⟨_, rfl⟩ := Except.ok.inj built
      show scope.sites.toList <+: (CodeScope.unpack _ _ _ _).2.sites.toList
      rw [unpack_sites]
      exact grown
termination_by structural step => step

/-- Steps only add call sites. -/
theorem programs_sites (addresses base : Nat) :
    (steps : List Local) → (scope : CodeScope) → (code : List Statement) →
    (after : CodeScope) → Local.programs addresses base steps scope = .ok (code, after) →
    scope.sites.toList <+: after.sites.toList
  | [], scope, code, after, built => by
    simp only [Local.programs, pure, Except.pure] at built
    obtain ⟨_, rfl⟩ := Except.ok.inj built
    exact List.prefix_refl _
  | step :: rest, scope, code, after, built => by
    simp only [Local.programs, bind, Except.bind, pure, Except.pure] at built
    cases first : step.program addresses base scope with
    | error _ => simp only [first] at built; cases built
    | ok head =>
      obtain ⟨front, middle⟩ := head
      simp only [first] at built
      cases others : Local.programs addresses base rest middle with
      | error _ => simp only [others] at built; cases built
      | ok tail =>
        obtain ⟨back, last⟩ := tail
        simp only [others] at built
        obtain ⟨_, rfl⟩ := Except.ok.inj built
        exact (program_sites addresses base step scope front middle first).trans
          (programs_sites addresses base rest middle _ _ others)
termination_by structural steps => steps

/-- The arms of a branch only add call sites. -/
theorem programArms_sites (addresses base : Nat) (variant : Option Ty) (payload : Nat)
    (type : Ty) :
    (arms : List LocalBlock) → (index : Nat) → (scope : CodeScope) → (bodies : List Body) →
    (sites : Array CallSite) →
    LocalBlock.programArms addresses base variant payload type index arms scope =
      .ok (bodies, sites) →
    scope.sites.toList <+: sites.toList
  | [], index, scope, bodies, sites, built => by
    simp only [LocalBlock.programArms, pure, Except.pure] at built
    obtain ⟨_, rfl⟩ := Except.ok.inj built
    exact List.prefix_refl _
  | .mk steps positions :: rest, index, scope, bodies, sites, built => by
    simp only [LocalBlock.programArms, bind, Except.bind, pure, Except.pure] at built
    cases stepsBuilt : Local.programs addresses base steps
        { (if payload == 0 then scope else scope.bind) with wire := [] } with
    | error _ => simp only [stepsBuilt] at built; cases built
    | ok pair =>
      obtain ⟨statements, last⟩ := pair
      simp only [stepsBuilt] at built
      have grown := programs_sites addresses base steps _ statements last stepsBuilt
      have start : ({ (if payload == 0 then scope else scope.bind) with wire := [] } :
          CodeScope).sites = scope.sites := by
        split <;> rfl
      rw [start] at grown
      split at built
      · cases built
      · split at built
        · cases built
        · rename_i others
          obtain ⟨_, rfl⟩ := Except.ok.inj built
          exact grown.trans (programArms_sites addresses base variant payload type rest
            (index + 1) { scope with sites := last.sites } _ _ others)
termination_by structural arms => arms

end

end

end Demonstrandum.Source
