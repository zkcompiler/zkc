module

public import Quod.Datum.Check.Code
public import Quod.Description.Project

/-!
# The check of a description

A description is checked through what it gives. The program of each role alone, the program
of its public verifiers together and its decision exist (`project`, `decision`) and are
checked definitions (`Def.check`). So the rules of a statement are stated once, for a
definition, and hold of each action of a step by the program that keeps the step: that every
position is in scope and held by the role, that each binder has the type of its statement,
that a call is at the called description's signature, that the transcript, the claim and the
results have the declared types, and that a role performs and says no more than its record
lists, since the signature of a program is computed from the description's.

Beyond them, by rules on the description itself: its signature and the signatures that it
holds are written in scope of its own naturals, which a program does not decide, since a
program has the address of each role as a natural beside them; a step of one role performs no
operation of an interaction (`Core.isInteraction`), which is written as a step of its own; a
computation of every role that calls a slot calls one that leaves no operation unbound, since
each role and the decision compute it again and it has to be one value; and a role sends in
private to a role that its record lists.

The check says that a description is well formed. It does not say that the description is a
public-coin interaction, which is a class of descriptions and not a condition on all of them:
a setup that tells a key in private, a role that samples, a verifier that sends are well
formed. `Description.publicCoin` decides the class, on what is computed from the records:
the program of the public verifiers together leaves unbound nothing but hearing and coins
(`Core.heardOrDrawn`), and the decision nothing but queries of kinds. The formal library
proves, node by node, that its reading of a program as an interaction ends with no result at
every other operation.

Owed: no statement about an interaction takes the predicate as a hypothesis yet; and the
theorem that the program of a public-coin description performs those operations alone, which
follows from the law of checked code once a description is linked as a whole.

The program of another set of roles is not checked here: a statement that reads one checks
it.
-/

namespace Quod.Datum

@[expose] public section

mutual

/-- Whether a fact holds of a step and of every step inside it. -/
def Step.every (holds : Step → Bool) : Step → Bool
  | .branch roles form subject results arms =>
    holds (.branch roles form subject results arms) && Protocol.everyOf holds arms
  | .loop bound carried over body => holds (.loop bound carried over body) && body.every holds
  | .own role action => holds (.own role action)
  | .perform role type key statics arguments => holds (.perform role type key statics arguments)
  | .shared action => holds (.shared action)
  | .send sender type value => holds (.send sender type value)
  | .sendTo sender receiver type value => holds (.sendTo sender receiver type value)
  | .sendOracle sender kind statics payload => holds (.sendOracle sender kind statics payload)
  | .coin verifier type => holds (.coin verifier type)
  | .tell check naturals arguments => holds (.tell check naturals arguments)
  | .call protocol naturals roles claim witnesses output results transcript =>
    holds (.call protocol naturals roles claim witnesses output results transcript)
termination_by structural step => step

/-- Whether a fact holds of each step of a list and of every step inside it. -/
def Step.everyOf (holds : Step → Bool) : List Step → Bool
  | [] => true
  | step :: rest => step.every holds && Step.everyOf holds rest
termination_by structural steps => steps

/-- Whether a fact holds of every step of a block. -/
def Protocol.every (holds : Step → Bool) : Protocol → Bool
  | .mk steps _ => Step.everyOf holds steps
termination_by structural protocol => protocol

/-- Whether a fact holds of every step of each arm. -/
def Protocol.everyOf (holds : Step → Bool) : List Protocol → Bool
  | [] => true
  | protocol :: rest => protocol.every holds && Protocol.everyOf holds rest
termination_by structural protocols => protocols

end

/-- The rule of a step on its own: one role performs no operation of an interaction; a
computation of every role calls a slot that leaves no operation unbound; a role sends in
private to a role that its record lists. -/
def Description.admits (description : Description) : Step → Bool
  | .perform _ _ key _ _ => !Core.isInteraction key
  | .shared (.call _ slot _ _) =>
    (description.slots[slot]?.map fun signature =>
      signature.interface.keys.isEmpty && signature.interface.parameters.isEmpty).getD false
  | .sendTo sender receiver _ _ =>
    (description.signature.roles[sender]?.map (·.tells.contains receiver)).getD false
  | _ => true

/-- Whether an interface holds queries of kinds and nothing else: each of its keys is one, and
each of its parameters is bound to queries. -/
def Interface.queriesOnly (bounds : List InterfaceBound) (interface : Interface) : Bool :=
  interface.keys.all InterfaceBound.queries.admits &&
    interface.parameters.all fun parameter => bounds[parameter]? == some .queries

/-- Whether a description is a public-coin interaction: it has a public verifier; the program
of its public verifiers together leaves unbound nothing but what hears a role outside and
coins, with no parameter of an interface; and its decision leaves unbound nothing but
queries of kinds. The interface of the program is computed from the records of all the
roles, so this refuses, with a verifier that samples in private, sends a plain message or
asks before the decision, also one that gets a coin which another role draws and one that
receives in private. -/
def Description.publicCoin (description : Description) : Bool :=
  let signature := description.signature
  let heard := signature.interface (RoleSet.of signature signature.verifiers)
  !signature.verifiers.isEmpty &&
    heard.keys.all Core.heardOrDrawn && heard.parameters.isEmpty &&
    signature.decisionInterface.queriesOnly description.interfaces

/-- Whether a signature of a description is well formed in a vocabulary, over its own
naturals and the families of what holds it. A program's naturals are the description's and
then the address of each role, so the check of a program does not decide this of a role's
types. -/
def DescriptionSignature.scoped (vocabulary : Vocabulary) (families : List FamilySignature)
    (interfaces : Nat) (signature : DescriptionSignature) : Bool :=
  ([signature.claim, signature.output, signature.transcript] ++
      signature.roles.flatMap fun role => [role.witness, role.result]).all
    (vocabulary.forms signature.naturals families 0) &&
    signature.decisionInterface.wellScoped interfaces &&
    signature.roles.all (·.own.wellScoped interfaces)

/-- Why a description is refused where it has no program or no decision. -/
def ProjectError.refusal : ProjectError → CheckError
  | .notHeld _ => .role "a value that the role does not hold"
  | .noRole _ => .role "no such role"
  | .outsideBranch => .role "outside the branch"
  | .noHolder => .role "no holder"
  | .call _ => .scope "called description"
  | .results => .scope "results"

/-- Whether a definition that a description gives exists and is checked. -/
def checkGiven (found : Except ProjectError Def) : Except CheckError Unit :=
  match found with
  | .ok definition => definition.check
  | .error refused => .error refused.refusal

/-- The sets of roles whose programs the check of a description checks: each role alone, and
the public verifiers together where they are not one role. -/
def Description.checkedSets (description : Description) : List (List Nat) :=
  (List.range description.signature.roles.length).map ([·]) ++
    (if description.signature.verifiers.length = 1 then []
      else [description.signature.verifiers])

/-- Whether a description is one whose programs and decision are checked definitions, and
whose steps are ones on their own. -/
def Description.check (description : Description) : Except CheckError Unit := do
  description.vocabulary.check
  firstRefused
    [(description.signature.scoped description.vocabulary description.families
        description.interfaces.length, .scope "signature"),
     (description.protocols.all
        (·.scoped description.vocabulary description.families description.interfaces.length),
       .scope "called description"),
     (description.body.every description.admits, .role "step")]
  description.checkedSets.forM fun roles => checkGiven (project description roles)
  checkGiven (decision description)

end

end Quod.Datum
