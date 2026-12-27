module

public import Quod.Datum.Deployment
public import Quod.Datum.Goal
public import Quod.Description.Linked

/-!
# A scheme

A scheme is one datum (`Scheme`): its protocols and its relation with everything that they call,
what is chosen of its deployment, the numbers that its goals read, and the goals. A text says it.

It holds nothing that is generated. Its verifier and its prover are made, within the wrappers of its
deployment, of programs that projection gives of the protocols (`ResolvedDescription.roleProgram?`),
and a copy here would have to be compared with them. It is the datum at every static natural: an
instance is made of it at chosen ones, with the units of a library, and neither stands in it.
-/

namespace Quod.Datum

@[expose] public section

/-- **A scheme**, as its text says it, over the static naturals of its protocol. -/
structure Scheme where
  /-- The protocols: the one of the claim last, and before it one that generates keys, where the
  scheme has one. -/
  stages : List ResolvedDescription
  /-- Which witnesses a claim has: of a claim and a witness, to a Boolean. -/
  relation : Resolved
  /-- What is chosen of the deployment. -/
  choices : DeploymentChoices
  /-- The numbers that the goals read after the static naturals. They have no default, so a record
  whose goals read one cannot leave them out. -/
  numbers : List Number
  goals : List (Goal Resolved)

/-- The kinds of oracle message that the protocols of a scheme declare. -/
def Scheme.kinds (scheme : Scheme) : List KindDecl :=
  scheme.stages.flatMap (·.source.vocabulary.kinds)

end

end Quod.Datum
