module

public import Demonstrandum.Source.Round.Callable
public import Demonstrandum.Source.Decision.Tree
public import Demonstrandum.Source.Ties
public import Demonstrandum.Bridge.Line.Transport
public import Demonstrandum.Theory.Line.Verifier
public import Demonstrandum.Theory.Compose.Inside

/-!
# The generated programs of a description

The verifier that is generated from a description is two programs: a hearer, which hears and
draws, and a decision (`ResolvedDescription.hearer?`, `ResolvedDescription.roleProgram?`). Read
over universal values (`Demonstrandum.valueInteraction`), the two are inside the interaction of
the export that is read off the description (`Exported.programs_inside`): the hearer hears as the
public verifiers of the description (`hearing_code`), and a transcript that the decision accepts
at a claim the decision fold of the description accepts there (`roleDecision_code`). It holds of a
description of any number of rounds, at every size, so no scheme proves it of its own programs.

Where the code of a description is its round (`Round.Code`), the hearer read at any reader of
messages is in step with the round read off the description at names
(`Round.Code.hearer_inStep`). That is the form for a scheme at an opening, whose interaction is
at names and not over universal values.

A record over the description is therefore one over the two programs. An export of the
description whose output claims have each a witness gives the record of soundness that the line
takes, with the errors of the export (`Exported.programsSound`). The author's part of one round
(`Round.Argument`) gives it with the author's errors, where the code of the description is its
round (`Round.Argument.programsSound`). The goal of a scheme over the line takes this record
(`QuodLibrary.Transport.goal_of_line`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **The generated hearer hears as the round of the description.** Read at any reader of
messages, the hearer that the compiler gives is in step with the round that is read off the
description at names, and its transcript is the entries of the round. With `roleDecision_code` it
is what a scheme proves of its two generated programs, at an opening as over the line, for every
export whose code is its round (`Round.Code`). At another number of sizes than the description has
naturals this says little: the hearer rejects every claim there, and so does a round that is the
code. -/
theorem Round.Code.hearer_inStep {exported : Exported v} {sizes : List Nat}
    (code : Round.Code I exported sizes) {hearer : Resolved}
    (found : exported.description.hearer? v = some hearer) {Message : Type}
    (read : Reader I Message) (claim : Val I.carrier) :
    Hearing.InStep (fun transcript values =>
        transcript = .tuple (Round.fields Round.byName _ [] values))
      (hearingOfBy I read (meaning I hearer sizes [claim]))
      (Round.hears (Round.Reading.names read) Round.byName (benchOf I exported.description sizes)
        (Round.scaleOf exported.description sizes)
        (Round.publicView exported.description).body.steps [] [claim]) := by
  rw [hearing_code read found claim, publicHearing_eq]
  have stepped := (code.runs read claim).map (change := Source.wireOf) (changeOther := id)
    (joined := fun transcript values =>
      transcript = Val.tuple (Round.fields Round.byName _ [] values))
    fun packet values ⟨output, kept, shaped, _⟩ => by rw [shaped]; rfl
  rwa [Hearing.map_id] at stepped

/-- **The generated programs are inside the interaction of the export**: the hearer hears as the
public verifiers of the description, and a transcript that the decision accepts at a claim the
decision fold of the description accepts there, whatever answers what it asks. -/
theorem Exported.programs_inside (answers : QueryImpl (Asks I) Id) {exported : Exported v}
    {sizes : List Nat} {hearer decision : Resolved}
    (heard : exported.description.hearer? v = some hearer)
    (decides : exported.description.roleProgram? v .decide = some decision) (claim : GroundTy) :
    (valueInteraction I hearer decision sizes claim).Inside
      ((exported.interaction I (decode I.carrier) answers sizes).acceptance.comap
        (encode I.carrier claim)) :=
  Interaction.inside_of_fewer (fun stated => hearing_code (decode I.carrier) heard _)
    fun stated _ transcript _ _ ⟨output, returned⟩ => by
      refine ⟨output, ?_⟩
      show answeredBy I answers (linkedDecision I exported.description sizes _ transcript) = _
      unfold answeredBy
      rw [← roleDecision_code decides, returned]
      exact answeredBy_pure output

variable [∀ type, SampleableType (CoinOf I type)]

/-- **The record of soundness of the generated programs, from an export of the description.**
Where every output claim has a witness, the claims that the input relation holds of are sound for
the two programs, with the errors of the export. What the input relation says of a claim of the
type is what the scheme calls valid (`owed`). -/
@[expose]
noncomputable def Exported.programsSound {answers : QueryImpl (Asks I) Id} {exported : Exported v}
    {sizes : List Nat} {hearer decision : Resolved}
    (heard : exported.description.hearer? v = some hearer)
    (decides : exported.description.roleProgram? v .decide = some decision)
    {Witness OutputWitness : Type}
    {relationIn : Val I.carrier → Witness → Prop}
    {relationOut : Val I.carrier → OutputWitness → Prop}
    (evidence : Export (exported.interaction I (decode I.carrier) answers sizes) relationIn
      relationOut)
    (witnessed : ∀ output, ∃ witness, relationOut output witness) (claim : GroundTy)
    {valid : El I.carrier claim → Prop}
    (owed : ∀ stated witness, relationIn (encode I.carrier claim stated) witness → valid stated) :
    RoundByRound (valueInteraction I hearer decision sizes claim)
      (fun stated (_ : Unit) => valid stated) (fun _ (_ : Unit) => True) (Backward.unit _ _ _ _)
      (fun stated => evidence.error (encode I.carrier claim stated)) :=
  let carried := ((evidence.atAcceptance fun _ _ output _ => witnessed output).record.comap
    (encode I.carrier claim)).ofInside (Exported.programs_inside answers heard decides claim)
  { carried with
    start := fun stated candidate held =>
      let ⟨witness, first, known, related⟩ := carried.start stated candidate held
      ⟨witness, first, owed stated known related⟩ }

/-- **The same from the author's part of one round**, where nothing is owed of the output claim
and the code of the description is its round: the errors are the author's. The number of sizes is
asked because the way goes through the export of the author's part (`Round.Argument.interaction`),
which is at the sizes of the description. -/
@[expose]
noncomputable def Round.Argument.programsSound (answers : QueryImpl (Asks I) Id)
    {exported : Exported v} {sizes : List Nat} {hearer decision : Resolved}
    (heard : exported.description.hearer? v = some hearer)
    (decides : exported.description.roleProgram? v .decide = some decision)
    (sized : sizes.length = naturalsOf exported.description)
    {valid : El I.carrier (Round.claimType exported.description sizes) → Prop}
    (argument : Round.Argument (.fixed answers) exported.description sizes valid fun _ => True)
    (code : Round.Code I exported sizes) :
    RoundByRound
      (valueInteraction I hearer decision sizes (Round.claimType exported.description sizes))
      (fun stated (_ : Unit) => valid stated) (fun _ (_ : Unit) => True)
      (Backward.unit _ _ _ _)
      (fun _ path => argument.errors.at (Path.messages path).length) :=
  have errors : (fun stated => (argument.interaction (decode I.carrier) answers code sized).error
      (encode I.carrier (Round.claimType exported.description sizes) stated)) =
      fun _ path => argument.errors.at (Path.messages path).length :=
    funext fun _ => funext fun path =>
      argument.interaction_error (decode I.carrier) answers code sized _ path
  errors ▸ Exported.programsSound heard decides
    (argument.interaction (decode I.carrier) answers code sized)
    (fun _ => ⟨(), fun _ _ => trivial⟩) _ fun stated _ owed => owed stated (decode_encode _ _ _)

end

end Demonstrandum.Source
