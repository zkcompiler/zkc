module

public import Quod.Description.Project

/-!
# The role map of an invocation

A description invokes a child at a call site, whose players give each role of the child a
role of the parent. What a lemma of the child states is of its verifier roles: the
interaction that they hear and decide together. The lemma holds in the parent only where the
parent's verifier plays exactly the child's verifier roles: then what the parent's verifier
runs at the site is the child's verifier, and no role that is no verifier of the parent plays
a part of it. Taken back through the map, the parent's verifier roles are then the child's
verifier roles. This is the condition `protects`, read off the same inverse image that
projection asks the child for (`Request.below`).

SKELETON: real.
-/

namespace Quod.Datum

@[expose] public section

/-- Whether the players of a call site keep the child's verifier with the parent's: they give
each role of the child a role of the parent, and the roles of the child whose players are
verifier roles of the parent are exactly the child's verifier roles. A map that gives a
verifier role of the child to a role of the parent that is no verifier does not, nor one that
gives a role of the child that is no verifier to a verifier of the parent. -/
def DescriptionSignature.protects (parent child : DescriptionSignature) (players : List Nat) :
    Bool :=
  players.length == child.roles.length &&
    Request.below (.live parent.verifiers) players == .live child.verifiers

/-- Players protect where they are as many as the child's roles and the parent's verifier
roles taken back through them are the child's verifier roles. -/
theorem DescriptionSignature.protects_iff {parent child : DescriptionSignature}
    {players : List Nat} :
    parent.protects child players = true ↔ players.length = child.roles.length ∧
      Request.below (.live parent.verifiers) players = .live child.verifiers := by
  simp [DescriptionSignature.protects]

/-- The program that the parent's verifier asks of the child at a call site is the child's
verifier program exactly where the players of the site protect. -/
theorem Request.child_verifier_iff {description : Description} {site : CallSite}
    {callee : DescriptionSignature} (called : description.protocols[site.protocol]? = some callee) :
    (Request.live description.signature.verifiers).child description site =
        .ok ⟨site, .live callee.verifiers, (Request.live callee.verifiers).signature callee⟩ ↔
      description.signature.protects callee site.players = true := by
  rw [DescriptionSignature.protects_iff]
  by_cases arity : site.players.length = callee.roles.length
  · simp only [Request.child, called, arity, beq_self_eq_true, ite_true, pure, Except.pure,
      Except.ok.injEq, ProjectedCall.mk.injEq, true_and]
    constructor
    · exact And.left
    · intro kept
      rw [kept]
      exact ⟨rfl, rfl⟩
  · simp [Request.child, called, arity, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

end

end Quod.Datum
