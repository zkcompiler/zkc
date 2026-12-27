module

import Demonstrandum.Source.Round.Callable
import Demonstrandum.Source.Round.Programs
import Demonstrandum.Source.Round.Prover
import Demonstrandum.Source.Round.Steps
import Quod.Description.Check
import Quod.Description.Linked
import QuodTests.Support.KernelRfl

/-!
# What a group holds of its own through a row

What everyone sees of a row of challenges is that each of its rounds draws. A group may hold more
of its own through the rounds, which everyone's view does not show. Four descriptions say where the
class of rounds draws the line, and a fifth where the class of the prover of a round does.

- **What a group carries is its own affair** (`holding`): through the rounds the verifier carries
  its last challenge, and the prover reads its witness round by round and computes with each item.
  Everyone sees one row. The description is in the class, so its code is its round at every number
  of rounds (`holding_code`).
- **The verifiers read no sequence** (`copying`): the first of two rows carries a copy of the claim
  for the verifier alone, and the second reads that copy round by round. Everyone sees two rows,
  the verifier only hears, and each step of everyone's view is a step of a round. The class refuses
  it for that reading, and rightly: **its code is not its round** (`copying_not_code`). At a claim
  that is no sequence the run of the verifier stops at the second row, where the round draws
  another challenge.
- **The class refuses more than it must** (`copyingRow`, `copyingSaid`): the verifier carries a copy
  of an earlier row, or of a sequence that the prover said, and a later row reads the copy. The
  class refuses both for that reading, as it refuses the copy of the claim. But **the code of each
  is its round** (`copyingRow_code`, `copyingSaid_code`): whatever is drawn or said, what these two
  copy is a sequence of as many items as the later row has rounds, here one.

What a caller asks of a round is here of the first description, whose round starts with a row: how
the round starts (`Demonstrandum.Source.Round.opens_of_round`), and the four things together
(`Demonstrandum.Source.Round.callableAt_of_round`), at every number of rounds.

**The class of the prover of a round draws its line elsewhere**
(`Demonstrandum.Source.Round.isSpoken`): in a row a role that speaks is given the challenges and
does nothing else. So the provers of the second, the third and the fourth are inside. That of the
first reads its witness round by round and computes there, and is outside (`holding_isSpoken`).
**This class too refuses more than it must** (`readingOwn`): the prover of the fifth does no more in
its row than read its witness, and that alone puts it outside (`readingOwn_isSpoken`). Its author's
part cannot be given either, for it has no rule for such a row (`readingOwn_incomplete`). But what
the prover reads is in no message, and its run passes its round, at every witness
(`readingOwn_passes`).

Two controls of what theorems on a round ask are here too. The hearer that projection gives is in
step with the round where the code of the description is that round
(`Demonstrandum.Source.Round.Code.hearer_inStep`), and that of the second description is not
(`copying_hearer_apart`). The code of a description of the class is its round at as many sizes as
the description has (`Demonstrandum.Source.Round.Code.of_round`), and that of the first is not at
one more (`holding_miscounted`).
-/

namespace DemonstrandumTests.Source.Round.Rows

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

/-! ## The descriptions -/

/-- The vocabulary: the language's own types and functions. -/
def vocabulary : Vocabulary := ⟨[], [], [], []⟩

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- A challenge: one of two. -/
def bit : Ty := .bounded (.literal 2)

/-- What a row leaves in the transcript, at a number of rounds: a challenge each round. -/
def drawn (count : Size) : Ty := .sequence (.tuple [bit]) count

/-- A prover that says nothing, with a witness of a type. -/
def prover (witness : Ty) : Role := ⟨false, witness, unit, ⟨[], []⟩, [], []⟩

/-- A prover that says, with a witness of a type. -/
def sayer (witness : Ty) : Role := ⟨false, witness, unit, ⟨[], []⟩, [.fixed Core.send.key], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- A description of a prover and of the verifier, with no slot. -/
def described (naturals : Nat) (first : Role) (claim transcript : Ty) (body : Protocol) :
    Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := { naturals := naturals, roles := [first, verifier], claim := claim,
                 output := unit, transcript := transcript, decisionInterface := ⟨[], []⟩ }
  body := body

/-- The first natural: the number of rounds of a row. -/
abbrev count : Size := .parameter 0

/-- **A row through which each side holds something of its own.** The verifier carries a bit, first
the claim and then the challenge of each round. The prover reads its witness, a sequence of
naturals, round by round, and doubles each. -/
def holding : Description :=
  described 1 (prover (.sequence .nat count)) bit (.tuple [drawn count]) (.mk [
    .loop count [⟨.roles [1], bit, 2⟩] [1] (.mk [
      .own 0 (.compute .nat (.function Core.natAdd.key ⟨[], []⟩ [1, 1])),
      .coin 1 bit] [0]),
    .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- It linked. -/
def holdingLinked : ResolvedDescription := .mk holding 0 [] [] [] [] []

/-- It is typed, and its public verifier only hears and draws. -/
def holdingExport : Exported vocabulary := ⟨holdingLinked, by decide +kernel⟩

/-- One round. -/
abbrev one : Size := .literal 1

/-- **Two rows of one round, the second of which the verifier reads its own copy of the claim
in.** The first carries that copy, for the verifier alone. The claim is a sequence of one
natural. -/
def copying : Description :=
  described 0 (prover unit) (.sequence .nat one) (.tuple [drawn one, drawn one]) (.mk [
    .loop one [⟨.roles [1], .sequence .nat one, 2⟩] [] (.mk [.coin 1 bit] [1]),
    .loop one [] [1] (.mk [.coin 1 bit] []),
    .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- It linked. -/
def copyingLinked : ResolvedDescription := .mk copying 0 [] [] [] [] []

/-- It is typed, and its public verifier only hears and draws. -/
def copyingExport : Exported vocabulary := ⟨copyingLinked, by decide +kernel⟩

/-- **Three rows of one round, the last of which the verifier reads its own copy of the first
in.** The second carries that copy, for the verifier alone. -/
def copyingRow : Description :=
  described 0 (prover unit) unit (.tuple [drawn one, drawn one, drawn one]) (.mk [
    .loop one [] [] (.mk [.coin 1 bit] []),
    .loop one [⟨.roles [1], drawn one, 0⟩] [] (.mk [.coin 1 bit] [1]),
    .loop one [] [1] (.mk [.coin 1 bit] []),
    .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- It linked. -/
def copyingRowLinked : ResolvedDescription := .mk copyingRow 0 [] [] [] [] []

/-- It is typed, and its public verifier only hears and draws. -/
def copyingRowExport : Exported vocabulary := ⟨copyingRowLinked, by decide +kernel⟩

/-- **A sequence said and two rows of one round, the second of which the verifier reads its own
copy of the sequence in.** The first row carries that copy, for the verifier alone. The prover says
a sequence of one natural, its witness. -/
def copyingSaid : Description :=
  described 0 (sayer (.sequence .nat one)) unit
    (.tuple [.sequence .nat one, drawn one, drawn one]) (.mk [
      .send 0 (.sequence .nat one) 1,
      .loop one [⟨.roles [1], .sequence .nat one, 0⟩] [] (.mk [.coin 1 bit] [1]),
      .loop one [] [1] (.mk [.coin 1 bit] []),
      .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- It linked. -/
def copyingSaidLinked : ResolvedDescription := .mk copyingSaid 0 [] [] [] [] []

/-- It is typed, and its public verifier only hears and draws. -/
def copyingSaidExport : Exported vocabulary := ⟨copyingSaidLinked, by decide +kernel⟩

/-- **A row of one round in which the prover reads its own witness**, a sequence of one natural,
and does nothing else but be given the challenge. -/
def readingOwn : Description :=
  described 0 (prover (.sequence .nat one)) unit (.tuple [drawn one]) (.mk [
    .loop one [] [1] (.mk [.coin 1 bit] []),
    .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- It linked. -/
def readingOwnLinked : ResolvedDescription := .mk readingOwn 0 [] [] [] [] []

/-- It is typed, and its public verifier only hears and draws. -/
def readingOwnExport : Exported vocabulary := ⟨readingOwnLinked, by decide +kernel⟩

/-! ## What a group carries -/

/-- What everyone sees of the first: one row. -/
example : (Round.publicView holdingLinked).body.steps =
    [.loop count [] [] (.mk [.given bit] []), .shared (.compute unit (.tuple []))] := rfl

/-- What the verifier sees: it carries the bit, and reads nothing. -/
example : (Round.verifiersView holdingLinked).body.steps =
    [.loop count [(bit, 1)] [] (.mk [.draw bit] [0]), .shared (.compute unit (.tuple []))] := rfl

/-- **The first is in the class.** -/
theorem holding_isRound : Round.isRound holdingLinked = true := by decide +kernel

/-- **Its code is its round**, at every number of rounds. -/
theorem holding_code (I : Interpretation vocabulary) (rounds : Nat) :
    Round.Code I holdingExport [rounds] :=
  .of_round holdingExport rfl holding_isRound

/-- **Control of `Round.Code.of_round`, that the sizes are as many as the description has**: at one
more the code of the first is not its round. Its run is a fault, and the round draws. -/
theorem holding_miscounted (I : Interpretation vocabulary) :
    ¬ Round.Code I holdingExport [1, 0] := by
  intro code
  have step := code.runs (Message := Unit) (fun _ _ => none) (.nat 0)
  have stops : hearingOfBy (Message := Unit) I (fun _ _ => none)
      (holdingExport.verifiersRun I [1, 0] (.nat 0)) = .reject := by
    kernel_rfl
  obtain ⟨next, draws⟩ : ∃ next, Round.hears (Round.Reading.names (I := I) (Message := Unit)
      fun _ _ => none) Round.byName (benchOf I holdingLinked [1, 0])
        (Round.scaleOf holdingLinked [1, 0]) (Round.publicView holdingLinked).body.steps []
        [.nat 0] = .coin ⟨.bounded 2, by decide +kernel⟩ next := ⟨_, rfl⟩
  rw [stops] at step
  cases draws ▸ step

section

variable {I : Interpretation vocabulary}

/-- `Round.opens_of_round` at a round that starts with a row, at every number of rounds: the
hearing starts with a coin where there is a round, and with what follows the row where there is
none. -/
example {Message : Type} (rounds : Nat) (read : Reader I Message) (claim : Val I.carrier) :
    Round.Opens (Round.scaleOf holdingLinked [rounds]) (Round.publicView holdingLinked).body.steps
      (Round.hears (Round.Reading.names read) Round.byName (benchOf I holdingLinked [rounds])
        (Round.scaleOf holdingLinked [rounds]) (Round.publicView holdingLinked).body.steps []
        [claim]) :=
  Round.opens_of_round holdingExport rfl holding_isRound read claim

/-- The decision of the first gives the empty tuple, at every number of rounds, whatever the
challenges and whatever answers. -/
theorem holding_outputAt {At : OracleLabel → Type} (known : Known I) (name : Round.Naming At)
    (rounds : Nat) (claim : Val I.carrier) (before : Handles OracleLabel At)
    (values : Round.Values I At (Round.wire holdingLinked [rounds])) :
    Round.outputAt I known holdingLinked [rounds] claim (Round.fields name _ before values) =
      pure (.tuple []) := by
  kernel_rfl

/-- So it asks nothing that has no answer. -/
theorem holding_settled {At : OracleLabel → Type} (known : Known I) (name : Round.Naming At)
    (rounds : Nat) (claim : Val I.carrier) (before : Handles OracleLabel At)
    (values : Round.Values I At (Round.wire holdingLinked [rounds])) :
    Settled (Round.outputAt I known holdingLinked [rounds] claim
      (Round.fields name _ before values)) := by
  rw [holding_outputAt]
  exact Option.some_ne_none _

/-- `Round.callableAt_of_round` at a round with a row, at every number of rounds, every claim and
every keeping of the run that a reader of the round has. -/
example {At : OracleLabel → Type} {Message Inner Kept : Type} (rounds : Nat) {read : Reader I Inner}
    {keeping : Keeping I Inner Message Kept} {reading : Round.Reading I Message At}
    {behind : Round.Behind I At} {stands : Kept → Handles OracleLabel At → Prop}
    (keeps : Round.Keeps read keeping reading behind stands) (claim : Val I.carrier × Kept)
    {before : Handles OracleLabel At} (stood : stands claim.2 before) :
    holdingExport.CallableAt I read keeping [rounds] claim :=
  Round.callableAt_of_round holdingExport rfl holding_isRound keeps stood fun values =>
    holding_settled _ behind.name rounds claim.1 before values

end

/-! ## What a prover holds of its own -/

/-- What the prover of the first sees: it reads its witness in the row and computes there. -/
example : (Round.speakingView holdingLinked).body.steps =
    [.loop count [] [0] (.mk [
        .own (.compute .nat (.function Core.natAdd.key ⟨[], []⟩ [0, 0])), .given bit] []),
      .shared (.compute unit (.tuple []))] := rfl

/-- **So it is outside the class of the prover of a round**, though the description is a round. -/
theorem holding_isSpoken : Round.isSpoken holdingLinked = false := by decide +kernel

/-- The provers of the other three are inside. -/
example : [copyingLinked, copyingRowLinked, copyingSaidLinked].map Round.isSpoken =
    [true, true, true] := by decide +kernel

/-! ## What the verifiers read -/

/-- What everyone sees of the second: two rows, -/
example : (Round.publicView copyingLinked).body.steps =
    [.loop one [] [] (.mk [.given bit] []), .loop one [] [] (.mk [.given bit] []),
      .shared (.compute unit (.tuple []))] := rfl

/-- each step of which is a step of a round, and its decision asks nothing. So what everyone sees
of it is that of a round of the class. -/
example : (Round.publicView copyingLinked).body.steps.all Round.isStep = true ∧
    copyingLinked.source.signature.decisionInterface = ⟨[], []⟩ :=
  ⟨by decide +kernel, rfl⟩

/-- What the verifier sees: it reads a sequence in the second row. -/
example : (Round.verifiersView copyingLinked).body.steps =
    [.loop one [(.sequence .nat one, 1)] [] (.mk [.draw bit] [1]),
      .loop one [] [1] (.mk [.draw bit] []), .shared (.compute unit (.tuple []))] := rfl

/-- **The second is not in the class**, -/
example : Round.isRound copyingLinked = false := by decide +kernel

/-- for its second loop alone. -/
example : (Round.verifiersView copyingLinked).body.steps.map Round.readsNothing =
    [true, false, true] := by decide +kernel

section

variable {I : Interpretation vocabulary}

/-- The type of a challenge, as a coin. -/
def coin : CoinTypeOf vocabulary := ⟨.bounded 2, by decide +kernel⟩

/-- At a claim that is no sequence the run of the verifier stops after one challenge, -/
theorem copying_stops :
    hearingOfBy (Message := Unit) I (fun _ _ => none)
        (copyingExport.verifiersRun I [] (.nat 0)) =
      .coin coin fun _ => .reject := by
  kernel_rfl

/-- where the round draws a second. -/
theorem copying_goes_on :
    ∃ next : CoinOf I coin → CoinOf I coin → Hearing Unit (CoinTypeOf vocabulary) (CoinOf I) _,
      Round.hears (Round.Reading.names (I := I) (Message := Unit) fun _ _ => none) Round.byName
        (benchOf I copyingLinked []) (Round.scaleOf copyingLinked [])
        (Round.publicView copyingLinked).body.steps [] [.nat 0] =
      .coin coin fun first => .coin coin (next first) :=
  ⟨_, rfl⟩

/-- **The code of the second is not its round**, whatever the interpretation. -/
theorem copying_not_code : ¬ Round.Code I copyingExport [] := by
  intro code
  have step := code.runs (Message := Unit) (fun _ _ => none) (.nat 0)
  obtain ⟨next, goes⟩ := copying_goes_on (I := I)
  rw [copying_stops] at step
  have step := goes ▸ step
  cases step with
  | coin _ inner => cases inner (0 : Fin 2)

/-- The hearer that projection gives of the second. -/
def copyingHearer : Resolved := (copyingLinked.hearer? vocabulary).get (by decide +kernel)

theorem copyingHearer_found : copyingLinked.hearer? vocabulary = some copyingHearer :=
  (Option.some_get _).symm

/-- **Control of `Round.Code.hearer_inStep`, that the code of the description is its round**: the
hearer that projection gives of the second is not in step with its round. -/
theorem copying_hearer_apart :
    ¬ Hearing.InStep (fun transcript values =>
        transcript = Val.tuple (Round.fields Round.byName _ [] values))
      (hearingOfBy (Message := Unit) I (fun _ _ => none) (meaning I copyingHearer [] [.nat 0]))
      (Round.hears (Round.Reading.names (I := I) (Message := Unit) fun _ _ => none) Round.byName
        (benchOf I copyingLinked []) (Round.scaleOf copyingLinked [])
        (Round.publicView copyingLinked).body.steps [] [.nat 0]) := by
  intro step
  obtain ⟨next, goes⟩ := copying_goes_on (I := I)
  have heard : hearingOfBy (Message := Unit) I (fun _ _ => none)
      (meaning I copyingHearer [] [.nat 0]) = .coin coin fun _ => .reject := by
    rw [hearing_code _ copyingHearer_found, publicHearing_eq]
    exact congrArg (Hearing.map wireOf) copying_stops
  rw [heard] at step
  have step := goes ▸ step
  cases step with
  | coin _ inner => cases inner (0 : Fin 2)

end

/-! ## What the class refuses and need not -/

/-- What everyone sees of the third: three rows, -/
example : (Round.publicView copyingRowLinked).body.steps =
    [.loop one [] [] (.mk [.given bit] []), .loop one [] [] (.mk [.given bit] []),
      .loop one [] [] (.mk [.given bit] []), .shared (.compute unit (.tuple []))] := rfl

/-- each step of which is a step of a round, and its decision asks nothing. -/
example : (Round.publicView copyingRowLinked).body.steps.all Round.isStep = true ∧
    copyingRowLinked.source.signature.decisionInterface = ⟨[], []⟩ :=
  ⟨by decide +kernel, rfl⟩

/-- **The third is not in the class**, -/
example : Round.isRound copyingRowLinked = false := by decide +kernel

/-- for its third loop alone. -/
example : (Round.verifiersView copyingRowLinked).body.steps.map Round.readsNothing =
    [true, true, false, true] := by decide +kernel

/-- What everyone sees of the fourth: a sequence heard and two rows, -/
example : (Round.publicView copyingSaidLinked).body.steps =
    [.hear (.sequence .nat one), .loop one [] [] (.mk [.given bit] []),
      .loop one [] [] (.mk [.given bit] []), .shared (.compute unit (.tuple []))] := rfl

/-- each step of which is a step of a round, and its decision asks nothing. -/
example : (Round.publicView copyingSaidLinked).body.steps.all Round.isStep = true ∧
    copyingSaidLinked.source.signature.decisionInterface = ⟨[], []⟩ :=
  ⟨by decide +kernel, rfl⟩

/-- **The fourth is not in the class**, -/
example : Round.isRound copyingSaidLinked = false := by decide +kernel

/-- for its second loop alone. -/
example : (Round.verifiersView copyingSaidLinked).body.steps.map Round.readsNothing =
    [true, true, false, true] := by decide +kernel

section

variable {I : Interpretation vocabulary}

/-- What a row of one round leaves in the transcript: its challenge. -/
def drew (challenge : CoinOf I coin) : Val I.carrier :=
  .sequence #[.tuple [encode I.carrier (.bounded 2) challenge]]

/-- The run of the verifier of the third draws three challenges, at every claim. -/
theorem copyingRow_run {Message : Type} (read : Reader I Message) (claim : Val I.carrier) :
    hearingOfBy I read (copyingRowExport.verifiersRun I [] claim) =
      .coin coin fun first => .coin coin fun second => .coin coin fun third =>
        .done (.tuple [.tuple [drew first, drew second, drew third], .tuple [],
          .tuple [.tuple []]]) := by
  kernel_rfl

/-- The decision of the third gives the empty tuple, whatever the challenges. -/
theorem copyingRow_outputAt (known : Known I) (claim : Val I.carrier)
    (values : Round.Values I (Name OracleLabel) (Round.wire copyingRowLinked [])) :
    Round.outputAt I known copyingRowLinked [] claim (Round.fields Round.byName _ [] values) =
      pure (.tuple []) := by
  kernel_rfl

/-- A decision that gives a value gives no other. -/
theorem same_output {given : OptionT Option (Val I.carrier)} {output result : Val I.carrier}
    (gives : given = pure output) (found : given = pure result) : output = result :=
  Option.some.inj (Option.some.inj (congrArg OptionT.run (gives.symm.trans found)))

/-- **The code of the third is its round**, though the class refuses it. -/
theorem copyingRow_code : Round.Code I copyingRowExport [] where
  runs read claim := by
    rw [copyingRow_run]
    exact .coin _ fun _ => .coin _ fun _ => .coin _ fun _ =>
      .done ⟨_, _, rfl, rfl, fun known _ => same_output (copyingRow_outputAt known claim _)⟩
  decides _ _ _ := by kernel_rfl
  typed known _ values _ given :=
    ⟨(), (same_output (copyingRow_outputAt known _ values) given).symm⟩

/-- The type of what the prover of the fourth says. -/
abbrev saidType : GroundTy := .sequence 1 fun _ => .nat

/-- The run of the verifier of the fourth hears a sequence and draws two challenges, at every
claim and every reader. It stops only at a message that the reader does not read at the type. -/
theorem copyingSaid_run {Message : Type} (read : Reader I Message) (claim : Val I.carrier) :
    hearingOfBy I read (copyingSaidExport.verifiersRun I [] claim) =
      .hear fun message => match read saidType message with
        | none => .reject
        | some value => .coin coin fun first => .coin coin fun second =>
          .done (.tuple [.tuple [encode I.carrier saidType value, drew first, drew second],
            .tuple [], .tuple [.tuple []]]) := by
  kernel_rfl

/-- The decision of the fourth gives the empty tuple, whatever is said and drawn. -/
theorem copyingSaid_outputAt (known : Known I) (claim : Val I.carrier)
    (values : Round.Values I (Name OracleLabel) (Round.wire copyingSaidLinked [])) :
    Round.outputAt I known copyingSaidLinked [] claim (Round.fields Round.byName _ [] values) =
      pure (.tuple []) := by
  kernel_rfl

/-- **The code of the fourth is its round**, though the class refuses it. -/
theorem copyingSaid_code : Round.Code I copyingSaidExport [] where
  runs read claim := by
    rw [copyingSaid_run]
    refine .hear fun message => ?_
    change Hearing.InStep _ _ ((read saidType message).elim _ _)
    cases read saidType message with
    | none => exact .reject
    | some value =>
      exact .coin _ fun _ => .coin _ fun _ =>
        .done ⟨_, _, rfl, rfl, fun known _ => same_output (copyingSaid_outputAt known claim _)⟩
  decides _ _ _ := by kernel_rfl
  typed known _ values _ given :=
    ⟨(), (same_output (copyingSaid_outputAt known _ values) given).symm⟩

/-! ## What the class of the prover refuses and need not -/

/-- What the prover of the fifth sees: it reads its witness in the row, and does no more. -/
example : (Round.speakingView readingOwnLinked).body.steps =
    [.loop one [] [0] (.mk [.given bit] []), .shared (.compute unit (.tuple []))] := rfl

/-- **That alone puts it outside the class of the prover**, though the description is a round. -/
theorem readingOwn_isSpoken : Round.isSpoken readingOwnLinked = false ∧
    Round.isRound readingOwnLinked = true := by decide +kernel

/-- The author's part has no rule for a row that a role reads in, so it cannot be given of the fifth
either, whatever is asked of what the prover returns. -/
theorem readingOwn_incomplete (natural : Nat)
    (holds : El I.carrier (Round.outputType readingOwnLinked []) →
      ElAll I.carrier (Round.resultTypes readingOwnLinked []) → Prop) :
    ¬ Round.Completes I readingOwnExport [] ()
      ((fun _ => natural, ()) : (Fin 1 → Nat) × Unit) holds :=
  fun completes => completes.owed

/-- The round of the fifth draws one challenge. What its transcript holds then is the row of that
challenge, and it gives the empty tuple. -/
theorem readingOwn_hears : ∃ values : CoinOf I coin → Round.Values I (Name OracleLabel)
      (Round.wire readingOwnLinked []),
    Round.hears (Round.Reading.names (decode I.carrier)) Round.byName
        (benchOf I readingOwnLinked []) (Round.scaleOf readingOwnLinked [])
        (Round.publicView readingOwnLinked).body.steps [] [.tuple []] =
      (.coin coin fun challenge => .done (values challenge)) ∧
    ∀ challenge, Round.fields Round.byName _ [] (values challenge) = [drew challenge] ∧
      Round.gives (.names (Round.nothingKnown I)) readingOwnLinked [] () (values challenge) =
        some () :=
  ⟨_, rfl, fun _ => ⟨by kernel_rfl, by kernel_rfl⟩⟩

/-- The run of its prover awaits one challenge, at every witness and every tape, and returns the row
of it. -/
theorem readingOwn_run (natural : Nat) (tape : Tape I) :
    (·.1) <$> (Round.Writing.values I).run tape
        (readingOwnLinked.run I (Round.speakers readingOwnLinked) [0, 1]
          [.tuple [], .sequence #[.nat natural]]) 0 =
      Speaking.await coin >>= fun challenge =>
        pure (.tuple [.tuple [drew challenge], .tuple [], .tuple [.tuple []]]) := by
  kernel_rfl

/-- **And its run passes its round**, though the class refuses it: over universal values, at the
addresses of its two roles, at every witness and every tape, whatever answers an operation of its
own. -/
theorem readingOwn_passes [∀ type, SampleableType (CoinOf I type)] (natural : Nat)
    (answer : QueryImpl (signature I) (OptionT ProbComp)) (tape : Tape I) :
    Round.Passes (.values I) readingOwnExport [] [0, 1] answer tape ()
      ((fun _ => natural, ()) : (Fin 1 → Nat) × Unit) fun _ _ => True :=
  have ⟨_, hears, ends⟩ := readingOwn_hears (I := I)
  (congrArg₂ (fun hearing speaker => FailsAtMost answer uniformly hearing speaker _ 0)
    hears (readingOwn_run natural tape)).mpr (.coin fun challenge => .pure ⟨(), ((), ()),
      congrArg (fun fields => Val.tuple [.tuple fields, .tuple [], .tuple [.tuple []]])
        (ends challenge).1.symm, (ends challenge).2, trivial⟩)

end

end DemonstrandumTests.Source.Round.Rows
