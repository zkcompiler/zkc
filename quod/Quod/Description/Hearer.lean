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

/-- **The hearer** over the live program of the public verifiers of a description of `roles`
roles: of the claim, the transcript that the program gives at the claim and no witness, at the
program's naturals but the addresses of the roles, which it gives the program as their
positions. Its operations are the program's. None where the program is not of a claim and
witnesses to a transcript, an output and results. -/
def hearerOver (roles : Nat) (live : Resolved) : Option Resolved :=
  let called := live.signature
  match called.parameters, called.result with
  | claim :: witnesses, .tuple [transcript, output, results] =>
    let naturals := called.naturals - roles
    some (.mk {
      vocabulary := live.source.vocabulary
      families := []
      interfaces := []
      slots := [called]
      packages := []
      signature := ⟨naturals, [claim], transcript, called.interface⟩
      body := .mk (witnesses.map (fun _ => .compute Core.unit (.tuple [])) ++ [
        .call (.tuple [transcript, output, results]) 0
          ((List.range naturals).map .parameter ++ (List.range roles).map .literal)
          (witnesses.length :: List.range witnesses.length),
        .compute transcript (.project 0 0)]) 0 }
      0 [] [] [(live, [])] [])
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

end

end Quod.Datum
