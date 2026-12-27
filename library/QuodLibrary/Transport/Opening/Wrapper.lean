module

public import Quod.Datum.Least
public import QuodLibrary.Transport.Opening.Datum
public import QuodLibrary.Transport.Wrapper

/-!
# The deployment over the line with a commitment for each kind

A deployment over the line commits to each kind of oracle message by a use of a commitment
(`Quod.Datum.CommittingUse`): the kind, the code that checks an occurrence, and what a prover runs.
`committedDeployment` is that deployment at a list of uses, as the statement of a goal reads one
(`Demonstrandum.Deployment`). Its verifier is the verifier in hand at the uses
(`committedVerifier`), and its prover the sender in hand (`committedProver`). Both start from the
root of the deployment's purpose. Each use takes the unit as its setup: a deployment names no part
of the claim, so a use whose setup is another type is refused (`plainSetups`), and so is a stage
with a context.

**What it asks of the uses.** It makes a verifier where the code of each use serves its kind in the
vocabulary (`Quod.Datum.CommitmentCode.serves`), and a prover where what a prover runs of each
serves the kind beside the code (`Quod.Datum.CommittingCode.serves`). So no wrapper is made of code
that does not fit its kind. At no use it makes neither program: where nothing is committed to, the
deployment over the line is `QuodLibrary.Transport.lineDeployment`, whose verifier is another
program. The kinds that it says are committed to are those of the uses; that each kind of the
protocol is one of them is asked of the scheme (`Demonstrandum.CheckedScheme.kindsProvided`).

An author writes a deployment as other data, with the names of the units
(`Quod.Datum.DeploymentChoices`). What a catalogue that holds the line's unit makes of choices over
the line that commit to some kind is this deployment, at the uses that its units give
(`QuodLibrary.Transport.deployment_of_commitments`).

**The header.** Three items of a program stand under one header, which is chosen from the scheme's
vocabulary (`wrapperVocabulary`): the wrapper, the package of the commitments and the reader of the
setups. It has what the three mention (`verifierMentions`, `senderMentions`), as the types of the
claim, which the reader takes, and the operations that the sender leaves to its caller; what the
line declares at its sizes; and the kinds, with what the code of each commitment declares. So a
protocol declares nothing for its deployment, and what the vocabulary declares for the prover alone,
as for its private code, is in no header of the verifier. No program is refused for this choice: one
that is checked code with the whole vocabulary in the header is checked code with this one
(`QuodLibrary.Transport.Opening.Header`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum QuodLibrary.Commitment

@[expose] public section

/-- The reader of the setups at uses that each take the unit, with no vocabulary in its header; none
where a use takes another setup. -/
def plainSetups (naturals : Nat) (claim : Ty) (uses : List Use) : Option Def :=
  setupsDef? .none naturals claim uses (uses.map fun _ => none)

/-! ## The header of a wrapper -/

/-- What the items under the header of the verifier in hand mention: the wrapper, the package that
checks the commitments and the reader of the setups. A vocabulary is no part of what an item
mentions, and each has none here. -/
def verifierMentions (uses : List Use) (root : ByteArray) (profile width capacity : Nat)
    (reader : Def) : List Mention :=
  let keeper := checkingPackage .none uses
  (verifierDef .none (uses.map (·.kind)) (setupsType uses) keeper.signature root profile width
    capacity).mentions ++ keeper.mentions ++ reader.mentions

/-- What the items under the header of the sender in hand mention: the wrapper, which leaves some
operations to its caller, the package that commits and the reader of the setups. -/
def senderMentions (uses : List CommittingUse) (left : List OperationKey) (root : ByteArray)
    (profile width capacity : Nat) (reader : Def) : List Mention :=
  let keeper := committingPackage .none uses
  (senderDef .none ((checkedUses uses).map (·.kind)) (setupsType (checkedUses uses)) left
    keeper.signature root profile width capacity).mentions ++ keeper.mentions ++ reader.mentions

/-- **The header of a wrapper**: the declarations of a vocabulary that the items under the header
mention, those that the line has at its sizes, the kinds of the uses, those that the code of the
commitment of each has, and what these mention in turn. -/
def wrapperVocabulary (whole : Vocabulary) (width capacity : Nat) (uses : List Use)
    (items : List Mention) : Vocabulary :=
  whole.mentioned <| items ++ (vocabulary width capacity).declared.map (·.1) ++
    uses.flatMap fun use => .kind use.kind.key :: use.code.vocabulary.declared.map (·.1)

/-! ## The programs -/

/-- The verifier in hand at uses, around the hearer and the decision of a stage, with a vocabulary
in the header of its wrapper and the code of the reader of the setups. -/
def committedVerifierIn (vocabulary : Vocabulary) (uses : List Use) (purpose : List UInt8)
    (profile width capacity : Nat) (programs : Programs) (reader : Def) : Resolved :=
  verifierInHand vocabulary uses (lineRoot purpose) profile width capacity programs.hearer
    programs.decision (.mk { reader with vocabulary } 0 [] [] [] []) programs.naturals
    [programs.claim, programs.transcript, programs.output]

/-- The verifier in hand at uses, around the hearer and the decision of a stage, with the header
that is chosen out of a vocabulary. -/
def committedVerifier (whole : Vocabulary) (uses : List Use) (purpose : List UInt8)
    (profile width capacity : Nat) (programs : Programs) : Option Resolved :=
  (plainSetups programs.naturals programs.claim uses).map fun reader =>
    committedVerifierIn (wrapperVocabulary whole width capacity uses
        (verifierMentions uses (lineRoot purpose) profile width capacity reader))
      uses purpose profile width capacity programs reader

/-- The operations of a speaking group's program that are no interaction: the sender leaves them to
its caller. -/
def leftOf (speaker : Resolved) : List OperationKey :=
  speaker.signature.interface.keys.filter (!Core.isInteraction ·)

/-- The sender in hand at uses, around the speaking group's program and the decision of a stage,
with a vocabulary in the header of its wrapper and the code of the reader of the setups; none where
the program does not take a claim and one witness, or does not give a transcript, an output and
results. -/
def committedProverIn (vocabulary : Vocabulary) (uses : List CommittingUse) (purpose : List UInt8)
    (profile width capacity : Nat) (signature : DescriptionSignature)
    (decision speaker : Resolved) (reader : Def) : Option Resolved :=
  match speaker.signature.parameters, speaker.signature.result with
  | [_, witness], .tuple [_, _, results] =>
    some (senderInHand vocabulary uses (leftOf speaker) (lineRoot purpose) profile width capacity
      speaker decision (.mk { reader with vocabulary } 0 [] [] [] []) signature.naturals
      (List.range signature.roles.length)
      [signature.claim, witness, signature.transcript, signature.output, results])
  | _, _ => none

/-- The sender in hand at uses, around the speaking group's program and the decision of a stage,
with the header that is chosen out of a vocabulary. -/
def committedProver (whole : Vocabulary) (uses : List CommittingUse) (purpose : List UInt8)
    (profile width capacity : Nat) (signature : DescriptionSignature)
    (decision speaker : Resolved) : Option Resolved :=
  (plainSetups signature.naturals signature.claim (checkedUses uses)).bind fun reader =>
    committedProverIn (wrapperVocabulary whole width capacity (checkedUses uses)
        (senderMentions uses (leftOf speaker) (lineRoot purpose) profile width capacity reader))
      uses purpose profile width capacity signature decision speaker reader

/-! ## The deployment -/

/-- **The deployment over the line with commitments** at the uses of a vocabulary, a purpose, a
profile and the width and the capacity of a seed, where a primitive type has as many values as
`sizes` says. Of a stage with no context it makes the verifier in hand at the uses, where there is
one and the code of each serves its kind in the vocabulary, and the sender in hand at them, where
also what a prover runs of each use goes with the code. The two choose their headers out of the
vocabulary. It draws the coins that the deployment with no commitment draws at the same `sizes`
(`QuodLibrary.Transport.lineDeployment`). -/
def committedDeployment (whole : Vocabulary) (uses : List CommittingUse) (purpose : List UInt8)
    (profile width capacity : Nat) (sizes : Key → Option Nat) : Deployment where
  verifier context programs :=
    if context.isEmpty && !uses.isEmpty && uses.all (fun use => use.code.serves whole use.kind) then
      committedVerifier whole (checkedUses uses) purpose profile width capacity programs
    else none
  prover context signature decision speaker :=
    if context.isEmpty && !uses.isEmpty && uses.all (fun use => use.code.serves whole use.kind &&
        use.committing.serves use.code whole use.kind) then
      committedProver whole uses purpose profile width capacity signature decision speaker
    else none
  capacity := some capacity
  decodes := coinReduces sizes width
  kinds := uses.map (·.kind.key)

end

end QuodLibrary.Transport
