module

public import Quod.Description.Hears

/-!
# The programs of a description

Check the requested roles before taking their set. Even a group with no members runs
a live program. The decision instead reads the recorded transcript, and the hearer is the
public verifier's live program as a hearing: it hears, draws and gives the transcript.

Code is generated from the layout that typing returns, and from nothing else: the live program
of a group is a fold of the group's view, the decision a fold of the view of no role, and the
hearer a fold of the erasure of the public verifier's view. An untyped description has no code.

Every generated definition starts with the source's ordinary slots. Each protocol
instruction supplies one further slot. Use the same list of child requests for
the signature of each appended slot and for its binding.
-/

namespace Quod.Datum

@[expose] public section

/-- Select a group for live execution, read the public record after the interaction, or hear
it live as the public verifier, given the claim where `claimed`. -/
inductive Request where
  | live (group : List Nat)
  | decide
  | hear (claimed : Bool)
  deriving DecidableEq, Hashable

/-- The roles of a child that a group plays, given the player of each of the child's roles:
the inverse image of the group, in formal order. Two child roles can have the same player. In
that case a group containing that player keeps both roles. -/
def groupBelow (group players : List Nat) : List Nat :=
  (players.zipIdx.filter fun (player, _) => group.contains player).map Prod.snd

/-- The request of a child at a call: for a group, the roles of the child that it plays. A
hearer's call gives the child's hearer its claim where `claimed`. -/
def Request.below (request : Request) (players : List Nat) (claimed : Bool := true) : Request :=
  match request with
  | .live group => .live (groupBelow group players)
  | .decide => .decide
  | .hear _ => .hear claimed

def Request.signature (request : Request) (signature : DescriptionSignature) : Signature :=
  match request with
  | .live group => signature.program (RoleSet.of signature group)
  | .decide => signature.decision
  | .hear claimed => signature.hearer claimed

/-- The slot to install for a static occurrence. -/
structure ProjectedCall where
  site : CallSite
  request : Request
  signature : Signature

/-- The generated definition and its protocol slots in instruction order. -/
structure Projection where
  code : Def
  children : List ProjectedCall

def Request.child (request : Request) (description : Description) (site : CallSite)
    (claimed : Bool := true) : Except ProjectError ProjectedCall := do
  let some callee := description.protocols[site.protocol]? | throw (.call site.protocol)
  unless site.players.length == callee.roles.length do throw (.call site.protocol)
  let asked := request.below site.players claimed
  pure ⟨site, asked, asked.signature callee⟩

/-- The body of the requested code, a fold of a local description of the layout, and its
calls, each with whether it gives the child its claim. -/
def Request.body (request : Request) (description : Description) (layout : Layout) :
    Except ProjectError (Body × Array (CallSite × Bool)) := do
  let base := description.slots.length
  -- A map of the list, not of the array: `Array.map` is a well-founded recursion, which does
  -- not unfold where a definition is reduced by `rfl`.
  let given (sites : Array CallSite) : Array (CallSite × Bool) := ⟨sites.toList.map ((·, true))⟩
  match request with
  | .live roles => do
    roles.forM (roleBelow description.signature.roles.length)
    let view ← layout.view roles
    let (body, sites) ← view.programBody description.signature
      (RoleSet.of description.signature roles) base
    pure (body, given sites)
  | .decide => do
    let view ← layout.view []
    let (body, sites) ← view.decisionBody base
    pure (body, given sites)
  | .hear claimed => do
    let view ← layout.view description.signature.verifiers
    let hearer ← (view.erase description.protocols).mapError .unheard
    if !claimed && Hears.readsClaim hearer then throw .readsClaim
    Hears.code base claimed hearer

/-- Type the description and construct the requested code from its layout. Ordinary
definition checking is a separate judgment. -/
def Request.generate (request : Request) (description : Description) :
    Except ProjectError Projection := do
  let layout ← description.layout.mapError .untyped
  let (body, sites) ← request.body description layout
  let children ← sites.toList.mapM fun (site, claimed) => request.child description site claimed
  let code : Def := {
    vocabulary := description.vocabulary
    families := description.families
    interfaces := description.interfaces
    slots := description.slots ++ children.map (·.signature)
    packages := []
    signature := request.signature description.signature
    body }
  pure ⟨code, children⟩

/-- The source slots keep their indices. Each subsequent signature belongs to the
corresponding call in the projection. -/
theorem Request.generate_header {request : Request} {source : Description} {result : Projection}
    (built : request.generate source = .ok result) :
    result.code.interfaces = source.interfaces ∧
    result.code.signature = request.signature source.signature ∧
    result.code.slots = source.slots ++ result.children.map (·.signature) ∧
    result.code.packages = [] := by
  unfold generate at built
  simp only [bind, Except.bind, pure, Except.pure] at built
  repeat' first | split at built | contradiction
  all_goals cases built; exact ⟨rfl, rfl, rfl, rfl⟩

/-- A valid group in formal order, preserving the full input for a malformed request.
Filtering an unchecked input could silently turn an invalid group into an observer. -/
def Request.canonical (signature : DescriptionSignature) : Request → Request
  | .decide => .decide
  | .hear claimed => .hear claimed
  | .live roles =>
    if roles.all (· < signature.roles.length) then .live (RoleSet.of signature roles).members
    else .live roles

private theorem valid_roles {n : Nat} {roles : List Nat} (valid : ∀ i ∈ roles, i < n) :
    roles.forM (roleBelow n) = .ok () := by
  induction roles with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨here, tail⟩ := List.forall_mem_cons.mp valid
    change (roleBelow n i >>= fun _ => rest.forM (roleBelow n)) = _
    rw [show roleBelow n i = .ok () from ite_eq_left here, ih tail]
    rfl

/-- Normalizing the request preserves both code and the entire sequence of child
requests, including the first error on invalid input. -/
theorem Request.generate_canonical (d : Description) (request : Request) :
    (request.canonical d.signature).generate d = request.generate d := by
  cases request with
  | decide => rfl
  | hear => rfl
  | live group =>
    rw [canonical]
    split
    · rename_i ok
      let members := (RoleSet.of d.signature group).members
      have valid : ∀ i ∈ group, i < d.signature.roles.length :=
        fun i h => of_decide_eq_true (List.all_eq_true.mp ok i h)
      have normalized : ∀ i ∈ members, i < d.signature.roles.length :=
        fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
      have same (i : Nat) : members.contains i = group.contains i := by
        apply Bool.eq_iff_iff.mpr
        simp only [members, RoleSet.of, List.contains_iff_mem, List.mem_filter, List.mem_range]
        exact ⟨And.right, fun h => ⟨valid i h, h⟩⟩
      have roles : RoleSet.of d.signature members = RoleSet.of d.signature group := by
        simp only [RoleSet.of, same]
      have contains : (members.contains : Nat → Bool) = group.contains := funext same
      have viewed (layout : Layout) : layout.view members = layout.view group := by
        unfold Layout.view
        rw [contains]
      have body : (live members).body d = (live group).body d := by
        funext layout
        simp only [Request.body, valid_roles normalized, valid_roles valid, roles, viewed]
      have child (site : CallSite) (claimed : Bool) :
          (live members).child d site claimed = (live group).child d site claimed := by
        simp only [Request.child, below, groupBelow, same]
      change (live members).generate d = _
      simp only [generate, body, child, signature, roles]
    · rfl

/-- The definition run by this group of roles during the interaction. -/
def project (description : Description) (roles : List Nat) : Except ProjectError Def :=
  ((Request.live roles).generate description).map (·.code)

/-- The definition that decides from the claim and transcript. -/
def decision (description : Description) : Except ProjectError Def :=
  (Request.decide.generate description).map (·.code)

end

end Quod.Datum
