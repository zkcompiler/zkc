module

import Quod.Description.RoleMap
import QuodTests.Description.Calls
meta import Quod.Description.RoleMap
meta import QuodTests.Description.Calls

/-!
Whether the players of a call site keep the child's verifier with the parent's, and the child
request that the parent's verifier makes at each site.

The parent's second role is its verifier, and its three sites invoke children whose second
role is their verifier: with the players in order, swapped, and both roles played by the
prover. Only the first keeps the verifier; the second gives the child's verifier role to the
prover, and the third gives it no role of the parent's verifier.
-/

namespace QuodTests.Description.RoleMap

open Quod.Datum QuodTests.Description.Calls

/-- The parent of the calls, with its second role a verifier. -/
def verifiedParent : Description := { parent with
  signature := { parent.signature with roles := [sender, receiver true] } }

/-- The parent's verifier roles. -/
def verifierRoles : List Nat := verifiedParent.signature.verifiers

example : verifierRoles = [1] := by decide
example : parent.signature.verifiers = [] := by decide
example : (signature 0 two).verifiers = [1] := by decide
example : (signature 0 two false).verifiers = [] := by decide

-- A child whose second role is its verifier: kept with the players in order, and not where
-- its verifier role goes to the prover, nor where the prover plays both roles, nor where the
-- parent's verifier plays both.
example : verifiedParent.signature.protects (signature 0 two) [0, 1] = true := by decide
example : verifiedParent.signature.protects (signature 0 two) [1, 0] = false := by decide
example : verifiedParent.signature.protects (signature 0 two) [0, 0] = false := by decide
example : verifiedParent.signature.protects (signature 0 two) [1, 1] = false := by decide

-- A child with no verifier is kept only where the parent's verifier plays none of its roles.
example : verifiedParent.signature.protects (signature 0 two false) [0, 0] = true := by decide
example : verifiedParent.signature.protects (signature 0 two false) [0, 1] = false := by decide

-- A parent with no verifier keeps no child that has one.
example : parent.signature.protects (signature 0 two) [0, 1] = false := by decide

-- Players that are not as many as the child's roles do not protect, even where the parent's
-- verifier roles taken back are the child's.
example : Request.below (.live verifierRoles) [0, 1, 0] = .live (signature 0 two).verifiers := by
  decide
example : verifiedParent.signature.protects (signature 0 two) [0, 1, 0] = false := by decide

-- The lemma: players that protect are as many as the child's roles, and the parent's verifier
-- roles taken back are the child's; and the converse.
example : [0, 1].length = (signature 0 two).roles.length ∧
    Request.below (.live verifierRoles) [0, 1] = .live (signature 0 two).verifiers :=
  DescriptionSignature.protects_iff.mp (by decide)
example : verifiedParent.signature.protects (signature 0 two) [0, 1] = true :=
  DescriptionSignature.protects_iff.mpr ⟨rfl, by decide⟩
example : ¬ ([1, 0].length = (signature 0 two).roles.length ∧
    Request.below (.live verifierRoles) [1, 0] = .live (signature 0 two).verifiers) :=
  fun kept => absurd (DescriptionSignature.protects_iff.mpr kept) (by decide)

/-- The site where the players are in order. -/
def inOrder : CallSite := ⟨0, [], [0, 1]⟩

/-- The site where the players are swapped. -/
def swapped : CallSite := ⟨1, [], [1, 0]⟩

-- At the site in order, the parent's verifier asks the child for its verifier program.
example : (Request.live verifierRoles).child verifiedParent inOrder =
    .ok ⟨inOrder, .live (signature 0 two).verifiers,
      (Request.live (signature 0 two).verifiers).signature (signature 0 two)⟩ :=
  (Request.child_verifier_iff (description := verifiedParent) rfl).mpr (by decide)

-- At the swapped site it asks for the program of the child's first role, the prover's.
example : (Request.live verifierRoles).child verifiedParent swapped ≠
    .ok ⟨swapped, .live (signature 0 three).verifiers,
      (Request.live (signature 0 three).verifiers).signature (signature 0 three)⟩ :=
  fun installed => absurd ((Request.child_verifier_iff (description := verifiedParent) rfl).mp
    installed) (by decide)

/-- A site whose players are one too many. -/
def tooMany : CallSite := ⟨0, [], [0, 1, 0]⟩

-- There the parent's verifier asks for no child program: the site is refused.
example : (Request.live verifierRoles).child verifiedParent tooMany = .error (.call 0) := rfl
example : (Request.live verifierRoles).child verifiedParent tooMany ≠
    .ok ⟨tooMany, .live (signature 0 two).verifiers,
      (Request.live (signature 0 two).verifiers).signature (signature 0 two)⟩ :=
  fun installed => absurd ((Request.child_verifier_iff (description := verifiedParent) rfl).mp
    installed) (by decide)

meta section

/-- The three sites of the parent, in the order of its steps. -/
def parentSites : List CallSite := [⟨0, [], [0, 1]⟩, ⟨1, [], [1, 0]⟩, ⟨0, [], [0, 0]⟩]

-- They are the sites of the parent's code. The parent with a verifier is not typed: its
-- verifier, which says nothing, plays the child's prover at the second site.
#guard ((Request.live []).generate parent).toOption.map (·.children.map (·.site)) =
  some parentSites
#guard verifiedParent.typed = .error (.role "interface")

/-- At each site of the parent, whether the players protect, and whether the child request of
the parent's verifier is the child's verifier request. -/
def protectedSites (source : Description) : Option (List (Bool × Bool)) :=
  parentSites.mapM fun site =>
    match (Request.live source.signature.verifiers).child source site with
    | .error _ => none
    | .ok call => (source.protocols[call.site.protocol]?).map fun callee =>
      (source.signature.protects callee call.site.players,
        call.request == .live callee.verifiers)

#guard protectedSites verifiedParent = some [(true, true), (false, false), (false, false)]
#guard parentSites.mapM (fun site =>
    ((Request.live verifierRoles).child verifiedParent site).toOption.map (·.request)) =
  some [.live [1], .live [0], .live []]
#guard protectedSites parent = some [(false, false), (false, false), (false, false)]

end

end QuodTests.Description.RoleMap
