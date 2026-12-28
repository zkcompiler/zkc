module

public import Quod.Description.Role

/-!
# The public hearer

The public verifiers of a description hear live by their own live code: the hearer is the live
program of the group of the public verifiers (`Request.live`), called at the claim, of which it
gives the public transcript (`hearerOver`). So what the public verifiers do live has one
generator, the one of every group (`View.programBody`), and one meaning, the one of every group.
What the group computes on the way, a public computation or the output claim, it computes live
as every group does, and the hearer gives none of it; a told check and a query are the
decision's.

A description has a hearer where its public verifiers only hear (`Description.passive`): every
role of theirs starts with no witness, and their view has only steps that hear, draw a coin of
their own or compute in public, branches among everyone, loops and calls of these. The test
refuses what a group that only hears cannot do: a step of the verifier's own, a value that the
verifier says or sends in private, a coin of a role outside, a branch of the verifier's roles
alone, and a call where the roles of the verifier do not play exactly the child's verifier.
-/

namespace Quod.Datum

@[expose] public section

/-- Why the public verifiers of a description do not only hear. -/
def passiveRefusal (what : String) : CheckError :=
  .role what

mutual

/-- Whether a local step is one of a group that only hears, or the refusal of what such a group
cannot do. The signatures of the protocol slots say who the verifier of a child is. -/
def Local.passive (protocols : List DescriptionSignature) : Local → Except CheckError Unit
  | .hear _ | .draw _ | .hearHandle _ _ | .shared _ | .check _ _ _ => pure ()
  | .given _ => throw (passiveRefusal "a coin of a role outside the verifier")
  | .say _ _ | .sayHandle _ _ _ => throw (passiveRefusal "a value that the verifier says")
  | .sendTo _ _ _ _ | .pass _ => throw (passiveRefusal "a private send of the verifier")
  | .receiveFrom _ _ _ => throw (passiveRefusal "a private send to the verifier")
  | .own _ | .perform _ _ _ _ => throw (passiveRefusal "a step of the verifier's own")
  | .branch _ _ amongEveryone _ arms =>
    if amongEveryone then LocalBlock.armsPassive protocols arms
    else throw (passiveRefusal "a branch of the verifier's roles alone")
  | .loop _ _ _ (.mk body _) => Local.allPassive protocols body
  | .invoke protocol _ _ _ _ played _ _ _ =>
    match protocols[protocol]? with
    | some callee =>
      if ((played.zipIdx.filter (·.1)).map (·.2)) == callee.verifiers then pure ()
      else throw (passiveRefusal "a call where the verifier does not play the child's verifier")
    | none => throw (.scope "called description")
termination_by structural step => step

/-- Whether local steps are all of a group that only hears. -/
def Local.allPassive (protocols : List DescriptionSignature) :
    List Local → Except CheckError Unit
  | [] => pure ()
  | step :: rest => do
    step.passive protocols
    Local.allPassive protocols rest
termination_by structural steps => steps

/-- Whether the arms of a branch are all of a group that only hears. -/
def LocalBlock.armsPassive (protocols : List DescriptionSignature) :
    List LocalBlock → Except CheckError Unit
  | [] => pure ()
  | .mk steps _ :: rest => do
    Local.allPassive protocols steps
    LocalBlock.armsPassive protocols rest
termination_by structural blocks => blocks

end

/-- Whether a view is of a group that only hears. -/
def View.passive (protocols : List DescriptionSignature) (view : View) :
    Except CheckError Unit :=
  Local.allPassive protocols view.body.steps

/-- **Whether the public verifiers of a description only hear**: every role of theirs starts
with no witness, and their view, from the layout, is of a group that only hears. The refusal of
typing, or of what such a group cannot do. -/
def Description.passive (description : Description) : Except CheckError Unit := do
  let layout ← description.layout
  let signature := description.signature
  unless ((RoleSet.of signature signature.verifiers).inside signature).all
      (·.witness == Core.unit) do
    throw (passiveRefusal "a witness of the verifier")
  match layout.view signature.verifiers with
  | .ok view => view.passive description.protocols
  | .error refusal => throw refusal.refusal

mutual

/-- **Whether the public verifiers of a linked description only hear**, and those of every
description that it links: a call of a child is a call of the child's public verifiers, so the
verifiers of the whole only hear where the child's do. -/
def ResolvedDescription.passive : ResolvedDescription → Bool
  | .mk d _ _ _ _ _ protocols => passed d.passive && passiveAll protocols

/-- Whether the public verifiers of every linked child only hear. -/
def passiveAll : List (ResolvedDescription × List Size) → Bool
  | [] => true
  | (child, _) :: rest => child.passive && passiveAll rest

end

/-! ## The hearer's code -/

/-- The code of the hearer over a live program of a signature, of `count` witnesses: the empty
tuple for each witness, the call of the program at the naturals but the addresses of the roles
and at the positions of the roles, of the claim and the witnesses, and the transcript of what
it gives. -/
def hearerCode (vocabulary : Vocabulary) (roles : Nat) (called : Signature) (count : Nat)
    (claim transcript : Ty) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [called]
  packages := []
  signature := ⟨called.naturals - roles, [claim], transcript, called.interface⟩
  body := .mk ((List.range count).map (fun _ => .compute Core.unit (.tuple [])) ++ [
    .call called.result 0
      ((List.range (called.naturals - roles)).map .parameter ++ (List.range roles).map .literal)
      (count :: List.range count),
    .compute transcript (.project 0 0)]) 0

/-- **The hearer** over the live program of the public verifiers of a description of `roles`
roles: of the claim, the transcript that the program gives at the claim and no witness, at the
program's naturals but the addresses of the roles, which it gives the program as their
positions. Its operations are the program's, and of the program's declarations it has those that it
mentions. None where the program is not of a claim and witnesses to a transcript, an output and
results. -/
def hearerOver (roles : Nat) (live : Resolved) : Option Resolved :=
  match live.signature.parameters, live.signature.result with
  | claim :: witnesses, .tuple [transcript, _, _] =>
    some (.mk (hearerCode live.source.vocabulary roles live.signature witnesses.length claim
      transcript).least 0 [] [] [(live, [])] [])
  | _, _ => none

/-- The hearer of a linked description: the hearer over the program of the group of its public
verifiers, where the verifiers of the linked tree only hear, the group has a program and the
hearer is checked. -/
def ResolvedDescription.hearer? (v : Vocabulary) (d : ResolvedDescription) : Option Resolved :=
  if d.passive then do
    let live ← d.roleProgram? v (.live d.source.signature.verifiers)
    let code ← hearerOver d.source.signature.roles.length live
    if code.checked v then some code else none
  else none

/-- What a hearer is: the verifiers of the tree only hear, and it is the checked hearer over
the program of the group of the public verifiers. -/
theorem ResolvedDescription.hearer_spec {v : Vocabulary} {d : ResolvedDescription}
    {hearer : Resolved} (found : d.hearer? v = some hearer) :
    d.passive = true ∧
      ∃ live, d.roleProgram? v (.live d.source.signature.verifiers) = some live ∧
        hearerOver d.source.signature.roles.length live = some hearer ∧
        hearer.checked v = true := by
  unfold hearer? at found
  split at found
  · rename_i passive
    refine ⟨passive, ?_⟩
    cases program : d.roleProgram? v (.live d.source.signature.verifiers) with
    | none => simp [program] at found
    | some live =>
      cases built : hearerOver d.source.signature.roles.length live with
      | none => simp [program, built] at found
      | some code =>
        simp only [program, built, Option.bind_eq_bind, Option.bind_some] at found
        split at found
        · rename_i checked
          cases found
          exact ⟨live, rfl, built, checked⟩
        · cases found
  · cases found

/-- Two vocabularies at which a description has a hearer give the same. -/
theorem ResolvedDescription.hearer_unique {v w : Vocabulary} {d : ResolvedDescription}
    {one other : Resolved} (here : d.hearer? v = some one) (there : d.hearer? w = some other) :
    one = other := by
  obtain ⟨-, _, first, over, -⟩ := hearer_spec here
  obtain ⟨-, _, second, over', -⟩ := hearer_spec there
  obtain rfl := roleProgram_unique first second
  exact Option.some.inj (over.symm.trans over')

/-- Statements that compute the empty tuple make no handle. -/
theorem Statement.makesNoHandleAll_units {α : Type} (count : List α) (rest : List Statement) :
    Statement.makesNoHandleAll
        (count.map (fun _ => Statement.compute Core.unit (.tuple [])) ++ rest) =
      Statement.makesNoHandleAll rest := by
  induction count with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons, List.cons_append, Statement.makesNoHandleAll, ih]
    rfl

/-- The hearer over a program that makes no handle makes none. -/
theorem hearerOver_makesNoHandle {roles : Nat} {live hearer : Resolved}
    (built : hearerOver roles live = some hearer) (plain : live.makesNoHandle = true) :
    hearer.makesNoHandle = true := by
  unfold hearerOver at built
  split at built
  · cases built
    simp only [Resolved.makesNoHandle, Def.least, hearerCode, Body.makesNoHandle,
      Statement.makesNoHandleAll_units,
      fillersMakeNoHandle, packagesMakeNoHandle, plain, Bool.and_true]
    rfl
  · cases built

end

end Quod.Datum
