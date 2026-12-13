module

public import Quod.Description.Decision
public import Quod.Description.Program

/-!
# The programs of a description

Check the requested roles before taking their set. Even a group with no members runs
a live program. The decision instead reads the recorded transcript.

Every generated definition starts with the source's ordinary slots. Each protocol
instruction supplies one further slot. Use the same list of child requests for
the signature of each appended slot and for its binding.
-/

namespace Quod.Datum

@[expose] public section

/-- Select a group for live execution, or read the public record after the interaction. -/
inductive Request where
  | live (group : List Nat)
  | decide
  deriving DecidableEq, Hashable

/-- The inverse image of the group, in formal order. Two child roles can have the same
player. In that case a group containing that player keeps both roles. -/
def Request.below (request : Request) (players : List Nat) : Request :=
  match request with
  | .live group => .live ((players.zipIdx.filter fun (player, _) => group.contains player).map Prod.snd)
  | .decide => .decide

def Request.signature (request : Request) (signature : DescriptionSignature) : Signature :=
  match request with
  | .live group => signature.program (RoleSet.of signature group)
  | .decide => signature.decision

/-- The slot to install for a static occurrence. -/
structure ProjectedCall where
  site : CallSite
  request : Request
  signature : Signature

/-- The generated definition and its protocol slots in instruction order. -/
structure Projection where
  code : Def
  children : List ProjectedCall

def Request.child (request : Request) (description : Description) (site : CallSite) :
    Except ProjectError ProjectedCall := do
  let some callee := description.protocols[site.protocol]? | throw (.call site.protocol)
  unless site.players.length == callee.roles.length do throw (.call site.protocol)
  let asked := request.below site.players
  pure ⟨site, asked, asked.signature callee⟩

/-- Check the structural requirements and construct the requested code. Joint typing
and ordinary definition checking are separate judgments. -/
def Request.generate (request : Request) (description : Description) :
    Except ProjectError Projection := do
  description.shape
  let (body, sites) ← match request with
    | .live roles => do
      roles.forM (roleBelow description.signature.roles.length)
      description.programBody (RoleSet.of description.signature roles)
    | .decide => description.decisionBody
  let children ← sites.toList.mapM (request.child description)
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
      have child : (live members).child d = (live group).child d := by
        funext site
        simp only [Request.child, below, same]
      change (live members).generate d = _
      simp only [generate, valid_roles normalized, valid_roles valid, child, signature, roles]
    · rfl

/-- The definition run by this group of roles during the interaction. -/
def project (description : Description) (roles : List Nat) : Except ProjectError Def :=
  ((Request.live roles).generate description).map (·.code)

/-- The definition that decides from the claim and transcript. -/
def decision (description : Description) : Except ProjectError Def :=
  (Request.decide.generate description).map (·.code)

end

end Quod.Datum
