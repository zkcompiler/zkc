module

public import Quod.Datum.Mention
public import Quod.Description.Description

/-!
# What a description mentions

A description mentions what its header, its signature, the signatures of the protocols that it calls
and its steps write by key, as a definition does (`Quod.Datum.Mention`). Typing names the first
mention that is not declared, and the least vocabulary of a description is computed from what it
mentions (`Quod.Description.Least`).
-/

namespace Quod.Datum

@[expose] public section

/-- What an announcement mentions: the operation that it names, if it names one. -/
def Announcement.mentions : Announcement → List Mention
  | .fixed key => [key.mention]
  | .sends _ => []

/-- What the record of a role mentions. -/
def Role.mentions (role : Role) : List Mention :=
  Ty.mentionsAll [role.witness, role.result] ++ role.own.mentions ++
    role.says.flatMap Announcement.mentions

/-- What the signature of a description mentions. -/
def DescriptionSignature.mentions (signature : DescriptionSignature) : List Mention :=
  Ty.mentionsAll [signature.claim, signature.output, signature.transcript] ++
    signature.roles.flatMap Role.mentions ++ signature.decisionInterface.mentions

/-- What an action mentions. -/
def Action.mentions : Action → List Mention
  | .compute type value => type.mentions ++ value.mentions
  | .call type _ _ _ => type.mentions

mutual

/-- What a step mentions, in the blocks inside it too. -/
def Step.mentions : Step → List Mention
  | .own _ action | .shared action => action.mentions
  | .perform _ type key statics _ => key.mention :: type.mentions ++ statics.mentions
  | .send _ type _ | .sendTo _ _ type _ | .coin _ type => type.mentions
  | .sendOracle _ kind statics _ => .kind kind :: statics.mentions
  | .tell _ _ _ => []
  | .branch _ _ _ results arms =>
    Ty.mentionsAll (results.map (·.type)) ++ Protocol.mentionsAll arms
  | .loop _ carried _ body => Ty.mentionsAll (carried.map (·.type)) ++ body.mentions
  | .invoke _ _ _ _ _ output results transcript =>
    Ty.mentionsAll (output :: transcript :: results)
termination_by structural step => step

/-- What a block mentions. -/
def Protocol.mentions : Protocol → List Mention
  | .mk steps _ => Step.mentionsAll steps
termination_by structural protocol => protocol

/-- What steps mention. -/
def Step.mentionsAll : List Step → List Mention
  | [] => []
  | step :: rest => step.mentions ++ Step.mentionsAll rest
termination_by structural steps => steps

/-- What blocks mention. -/
def Protocol.mentionsAll : List Protocol → List Mention
  | [] => []
  | protocol :: rest => protocol.mentions ++ Protocol.mentionsAll rest
termination_by structural protocols => protocols

end

/-- What a description mentions. -/
def Description.mentions (description : Description) : List Mention :=
  description.toHeader.mentions ++ description.signature.mentions ++
    description.protocols.flatMap DescriptionSignature.mentions ++ description.body.mentions

end

end Quod.Datum
