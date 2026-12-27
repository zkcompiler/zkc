module

import QuodSchemes.RepeatedRound.Code
import QuodSchemes.RepeatedRound.Loop
import QuodSchemes.RepeatedRound.Installation
import Demonstrandum.Source.Round.Programs
import Demonstrandum.Bridge.World.Coins
import VCVio.OracleComp.Constructions.SampleableType.Measure
import DemonstrandumTests.Support.KernelRfl

/-!
The controls of the repeated round as a loop of calls of its round
(`QuodSchemes.RepeatedRound.Loop`), at the size four, in the interpretation of the scheme's
assembly.

The kernel runs the protocol's verifier: at no round it is done at once with the empty sequence,
whatever the claim, and at two rounds a path of two values and two coins ends with the sequence
of the two transcripts. The control: at a claim that is no Boolean a path of a value and a coin
ends in a rejection.

The kernel runs the protocol's part (`repeatedPart`) too: at one round it hears the round and
ends with its packet; at two rounds the second round is heard at the claim that the first round's
check gives. The control: at a claim that is no Boolean a value and a coin end the part in a
rejection. The records of the scheme owe nothing of such a claim (`Loop.holds` asks only of a
claim that reads as a Boolean), so it is tried by runs alone.

The decision of a round at the false claim gives whether the value said is the coin drawn, and
at the true claim true (`round_decides`, which is the decision read off the description); the
kernel computes that at a claim that is no Boolean it gives nothing. The kernel computes the
decision of the protocol: at no round it accepts the true claim alone;
at one round and the false claim it accepts where the value said is the coin drawn; at two
rounds it accepts where some round's value is its coin. The controls: at a claim that is no
Boolean or at values not below the size, the protocol does not accept.

The protocol agrees with its part (`repeated_agree`). The control: at no round the protocol
accepts the false claim at no end, since its part checks the last claim (`none_false`).

The error of the protocol's export is at most one in the size, a quarter at the size four
(`repeatedEvidence_error_le`), and none at no round; that a player attains a quarter at one round
is shown in `QuodSchemesTests.RepeatedRound.Player`. The control of the relation of
completeness: the false claim is related to no value.

The protocol's tally of blocks is as many as rounds (`blocks_tally`), so the scheme's hearer has at
most as many blocks (`atMost`), and it hears a value first at a round or more
(`repeated_hears`). At the true claim a bound of fewer blocks of the scheme's hearer than rounds is
false, at one round and at two: the kernel's run of the verifier stands at a coin after a value
heard, and again after a round and a value heard, and a hearing that stands at a coin after a path
has the blocks of the path and that coin's (`Demonstrandum.Hearing.blocks_along`).

The scheme's hearer and decision are inside the interaction of the protocol's export
(`Demonstrandum.Source.Exported.programs_inside`), and the hearer that projection gives a round is
in step with the round read off its description
(`Demonstrandum.Source.Round.Code.hearer_inStep`). The controls are of the premise that a program
is the one that projection gives. With code that accepts everything in the place of the decision
the two programs are not inside (`accepting_outside`), and code that hears nothing in the place of
the round's hearer (`roundHearer`) is not in step with the round (`silent_apart`).
-/

namespace QuodSchemesTests.RepeatedRound.Loop

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol QuodSchemes.RepeatedRound.Loop

/-- The interpretation of the scheme's assembly. -/
abbrev L := model.interpretation

/-- The coins are drawn by the uniform sampler of every coin type. -/
instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  sampling.uniform type

/-- The coin type of a challenge below the size four. -/
abbrev four : CoinTypeOf vocabulary := challengeCoin 3

/-- A value below the size four. -/
abbrev coinOf (value : Nat) (below : value < 4 := by decide) : Fin (challengeSize 3) :=
  ⟨value, by rw [challengeSize_eq]; exact below⟩

/-- The transcript of a round of the value said and the coin drawn. -/
abbrev roundOf (said drawn : Nat) : Val L.carrier := .tuple [.nat said, .nat drawn]

/-- A claim that is no Boolean. -/
abbrev five : Val L.carrier := .nat 5

theorem five_notBool (bit : Bool) : five ≠ .bool bit := nofun

/-- The transcript of the protocol, of the transcripts of its rounds: their sequence, one item a
round. -/
abbrev wireOfRounds (rounds : List (Val L.carrier)) : Val L.carrier :=
  .tuple [.sequence (rounds.map fun transcript => .tuple [transcript]).toArray]

/-- The packet of a round, of its transcript and its output claim. -/
abbrev packetOf (transcript next : Val L.carrier) : Val L.carrier :=
  .tuple [transcript, next, .tuple [.tuple []]]

/-! ## The verifier's run -/

-- At no round, also at a claim that is no Boolean, the kernel's run of the verifier is done at
-- once with the empty sequence.
example : publicHearing L (decode L.carrier) Repeated.linked [0, 3] five =
    .done (wireOfRounds []) := by
  kernel_rfl

-- At two rounds and the false claim, the kernel's run of the verifier along the values zero and
-- two said and the coins one and two drawn ends with the sequence of the two transcripts.
example : (publicHearing L (decode L.carrier) Repeated.linked [2, 3] (.bool false)).advance
      [.heard (.nat 0), .coin four (coinOf 1), .heard (.nat 2), .coin four (coinOf 2)] =
    some (.done (wireOfRounds [roundOf 0 1, roundOf 2 2])) := by
  kernel_rfl

-- The control: at a claim that is no Boolean, at one round and at two, a value and a coin end in
-- a rejection.
example : (publicHearing L (decode L.carrier) Repeated.linked [1, 3] five).advance
    [.heard (.nat 0), .coin four (coinOf 1)] = some .reject := by
  kernel_rfl
example : (publicHearing L (decode L.carrier) Repeated.linked [2, 3] five).advance
    [.heard (.nat 0), .coin four (coinOf 1)] = some .reject := by
  kernel_rfl

/-! ## The hearing of the protocol's part -/

-- At one round the part hears the round, and its transcript is the round's packet: the kernel's
-- run of the part along a value said and a coin drawn ends with it.
example : ((repeatedPart (decode L.carrier) noAnswers 1 3).hearing (.bool false, ())).advance
      [.heard (.nat 0), .coin four (coinOf 1)] =
    some (.done ((((packetOf (roundOf 0 1) (.bool false), ()), ()), ()), .tuple [], ())) := by
  kernel_rfl

-- At two rounds the part hears the first round and then the second, at the claim that the first
-- round's check gives: the true claim after a round whose value is its coin, and the false claim
-- after a round whose value is not.
example : ((repeatedPart (decode L.carrier) noAnswers 2 3).hearing (.bool false, ())).advance
      [.heard (.nat 0), .coin four (coinOf 0), .heard (.nat 2), .coin four (coinOf 1)] =
    some (.done ((((packetOf (roundOf 0 0) (.bool true), ()),
      (packetOf (roundOf 2 1) (.bool true), ()), ()), ()), .tuple [], ())) := by
  kernel_rfl
example : ((repeatedPart (decode L.carrier) noAnswers 2 3).hearing (.bool false, ())).advance
      [.heard (.nat 0), .coin four (coinOf 1), .heard (.nat 2), .coin four (coinOf 1)] =
    some (.done ((((packetOf (roundOf 0 1) (.bool false), ()),
      (packetOf (roundOf 2 1) (.bool false), ()), ()), ()), .tuple [], ())) := by
  kernel_rfl

-- **Control of the claim**: at a claim that is no Boolean the part hears a value and a coin and
-- then rejects, at one round and at two, since the round's check gives nothing there.
example : ((repeatedPart (decode L.carrier) noAnswers 1 3).hearing (five, ())).advance
    [.heard (.nat 0), .coin four (coinOf 1)] = some .reject := by
  kernel_rfl
example : ((repeatedPart (decode L.carrier) noAnswers 2 3).hearing (five, ())).advance
    [.heard (.nat 0), .coin four (coinOf 1)] = some .reject := by
  kernel_rfl

/-! ## The decision -/

/-- The decision of the protocol, read as deciding, at a count of rounds and the size four. -/
abbrev decided (count : Nat) (claim : Val L.carrier) (rounds : List (Val L.carrier)) :
    Option (Val L.carrier) :=
  answeredBy L noAnswers (linkedDecision L Repeated.linked [count, 3] claim (wireOfRounds rounds))

/-- The decision of a round, read as deciding, at the size four. -/
abbrev roundDecided (claim transcript : Val L.carrier) : Option (Val L.carrier) :=
  answeredBy L noAnswers (linkedDecision L Round.linked [3] claim transcript)

/-- The decision of a round at the false claim: whether the value said is the coin drawn. -/
theorem round_false (said drawn : Fin (challengeSize 3)) :
    roundDecided (.bool false) (.tuple [.nat said.val, .nat drawn.val]) =
      some (.bool (said == drawn)) :=
  (congrArg (answeredBy L noAnswers) (round_decides 3 false said drawn)).trans
    (answeredBy_pure _)

/-- The decision of a round at the true claim: true, whatever its two values below the size. -/
theorem round_true (said drawn : Fin (challengeSize 3)) :
    roundDecided (.bool true) (.tuple [.nat said.val, .nat drawn.val]) = some (.bool true) :=
  (congrArg (answeredBy L noAnswers) (round_decides 3 true said drawn)).trans (answeredBy_pure _)

-- The kernel computes the same decisions of a round; at the true claim it is true also at values
-- that are not below the size.
example : roundDecided (.bool false) (roundOf 2 2) = some (.bool true) := by kernel_rfl
example : roundDecided (.bool false) (roundOf 2 1) = some (.bool false) := by kernel_rfl
example : roundDecided (.bool true) (roundOf 7 7) = some (.bool true) := by kernel_rfl

-- **Control of the round's check**: the decision of a round at a claim that is no Boolean gives
-- nothing, where the value said is the coin drawn and where it is not.
example : roundDecided five (roundOf 0 0) = none := by kernel_rfl
example : roundDecided five (roundOf 0 1) = none := by kernel_rfl

-- At no round the true claim is accepted with the empty tuple; the false claim and a claim that
-- is no Boolean are not.
example : decided 0 (.bool true) [] = some (.tuple []) := by kernel_rfl
example : decided 0 (.bool false) [] = none := by kernel_rfl
example : decided 0 five [] = none := by kernel_rfl

-- At one round and the false claim, the protocol accepts where the value said is the coin.
example : decided 1 (.bool false) [roundOf 2 2] = some (.tuple []) := by kernel_rfl

/-- **Control of the last claim**: at one round, the false claim and a coin that is not the value
said, the last claim is false, and the protocol does not accept. -/
theorem last_false : decided 1 (.bool false) [roundOf 2 1] = none := by kernel_rfl

-- At two rounds and the false claim, the protocol accepts where the second round's value is its
-- coin, or the first round's, after which the second round is at the true claim; and not where
-- neither is.
example : decided 2 (.bool false) [roundOf 0 1, roundOf 0 0] = some (.tuple []) := by
  kernel_rfl
example : decided 2 (.bool false) [roundOf 0 0, roundOf 0 1] = some (.tuple []) := by
  kernel_rfl
example : decided 2 (.bool false) [roundOf 0 1, roundOf 0 2] = none := by
  kernel_rfl

-- **Control of the round's check**: at a claim that is no Boolean the first round's check gives
-- nothing, and the protocol does not accept.
example : decided 2 five [roundOf 0 0, roundOf 0 0] = none := by
  kernel_rfl

-- At values that are the same but not below the size the decision of a round gives nothing at
-- the false claim, and the protocol does not accept it.
example : roundDecided (.bool false) (roundOf 7 7) = none := by
  kernel_rfl
example : decided 1 (.bool false) [roundOf 7 7] = none := by
  kernel_rfl

/-! ## The protocol and its part -/

-- `repeated_agree` at no round, one and two.
example : (repeatedExport.interaction L (decode L.carrier) noAnswers [0, 3]).Agree
    ((repeatedPart (decode L.carrier) noAnswers 0 3).observed (repeatedNext 0) fun after =>
      after.2).unkept :=
  repeated_agree _ noAnswers 0 3
example : (repeatedExport.interaction L (decode L.carrier) noAnswers [1, 3]).Agree
    ((repeatedPart (decode L.carrier) noAnswers 1 3).observed (repeatedNext 1) fun after =>
      after.2).unkept :=
  repeated_agree _ noAnswers 1 3
example : (repeatedExport.interaction L (decode L.carrier) noAnswers [2, 3]).Agree
    ((repeatedPart (decode L.carrier) noAnswers 2 3).observed (repeatedNext 2) fun after =>
      after.2).unkept :=
  repeated_agree _ noAnswers 2 3

/-- **Control of the check of the last claim**: at no round the protocol accepts the false claim
at no end and with no output, since its part checks the claim that the rounds leave. -/
theorem none_false (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L))
    (transcript output : Val L.carrier)
    (reached : ((repeatedExport.interaction L (decode L.carrier) noAnswers [0, 3]).hearing
      (.bool false)).advance path = some (.done transcript)) :
    ¬ (repeatedExport.interaction L (decode L.carrier) noAnswers [0, 3]).accepts (.bool false)
      transcript output := by
  intro accepted
  obtain ⟨later, _, inside⟩ :=
    ((repeated_agree (decode L.carrier) noAnswers 0 3).1 (.bool false)).swap.endAt path reached
  obtain ⟨after, passed, -⟩ := inside output accepted
  have held : (Val.bool false : Val L.carrier) = .bool true := passed.1.1.2.1
  cases held

/-! ## The records -/

-- `repeatedEvidence_error_le`: the error of the protocol's export is at most a quarter at the
-- size four.
theorem error_quarter (count : Nat) (claim : Val L.carrier)
    (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers count 3).error claim path ≤ 1 / 4 :=
  (repeatedEvidence_error_le noAnswers count 3 claim path).trans_eq (by
    rw [challengeSize_eq]; norm_num)

example (claim : Val L.carrier) (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers 1 3).error claim path ≤ 1 / 4 ∧
      (repeatedEvidence noAnswers 2 3).error claim path ≤ 1 / 4 :=
  ⟨error_quarter 1 claim path, error_quarter 2 claim path⟩

-- At no round the error is none: the protocol hears nothing, and what follows the rounds has no
-- error.
example (claim : Val L.carrier) (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers 0 3).error claim path = 0 :=
  rfl

/-- **Control of the relation**: the false claim is related to no value, so completeness bounds
no run at it; the run there is rejected where the coin is not the value said (`last_false`). -/
theorem false_unrelated (value : Fin (challengeSize 3)) :
    ¬ holdsWith (I := L) 3 (.bool false) value :=
  nofun

/-! ## The shape of the hearing -/

-- `atMost` at no round, one and two.
example (stated : El L.carrier .bool) : ((valueInteraction L hearer decision
    [0, 3] .bool).hearing stated).blocksAtMost 0 := atMost 0 3 stated
example (stated : El L.carrier .bool) : ((valueInteraction L hearer decision
    [1, 3] .bool).hearing stated).blocksAtMost 1 := atMost 1 3 stated
example (stated : El L.carrier .bool) : ((valueInteraction L hearer decision
    [2, 3] .bool).hearing stated).blocksAtMost 2 := atMost 2 3 stated

-- `repeated_hears` at one round and at two.
example : ∀ claim : Val L.carrier, ∃ next, (repeatedExport.interaction L (decode L.carrier)
    noAnswers [1, 3]).hearing claim = .hear next :=
  repeated_hears (decode L.carrier) noAnswers 0 3
example : ∀ claim : Val L.carrier, ∃ next, (repeatedExport.interaction L (decode L.carrier)
    noAnswers [2, 3]).hearing claim = .hear next :=
  repeated_hears (decode L.carrier) noAnswers 1 3

-- The control of `repeated_hears`: at no round the verifier's run is done at once (above), so
-- it hears nothing.

/-- A bound that is false of the protocol at a Boolean claim is false of the scheme's hearer. -/
theorem hearer_blocks {count bound : Nat} (stated : El L.carrier .bool)
    (more : ¬ ((repeatedExport.interaction L (decode L.carrier) noAnswers [count, 3]).hearing
      (encode L.carrier .bool stated)).blocksAtMost bound) :
    ¬ ((valueInteraction L hearer decision [count, 3] .bool).hearing stated).blocksAtMost
      bound := by
  rw [hearing_same]
  exact more

/-- **Control of `atMost`**: at one round and the true claim the scheme's hearer has a
block; a bound of no block is false. The kernel's run of the verifier stands at a coin after a
value heard. -/
theorem one_round_blocks : ¬ ((valueInteraction L hearer decision
    [1, 3] .bool).hearing true).blocksAtMost 0 := by
  refine hearer_blocks (count := 1) true fun bounded => ?_
  have stands : ((publicHearing L (decode L.carrier) Repeated.linked [1, 3] (.bool true)).advance
      [.heard (.nat 0)]).map Hearing.atCoin = some true := by
    kernel_rfl
  obtain ⟨later, reached, atCoin⟩ := Option.map_eq_some_iff.mp stands
  exact absurd ((Hearing.blocks_along _ _ later 0 reached atCoin).1 bounded) (by decide)

/-- **Control of `atMost`**: at two rounds and the true claim the scheme's hearer has two
blocks; a bound of one block is false. The kernel's run of the verifier stands at a coin after a
round and a value heard. -/
theorem two_round_blocks : ¬ ((valueInteraction L hearer decision
    [2, 3] .bool).hearing true).blocksAtMost 1 := by
  refine hearer_blocks (count := 2) true fun bounded => ?_
  have stands : ((publicHearing L (decode L.carrier) Repeated.linked [2, 3] (.bool true)).advance
      [.heard (.nat 0), .coin four (coinOf 0), .heard (.nat 0)]).map Hearing.atCoin =
        some true := by
    kernel_rfl
  obtain ⟨later, reached, atCoin⟩ := Option.map_eq_some_iff.mp stands
  exact absurd ((Hearing.blocks_along _ _ later 1 reached atCoin).1 bounded) (by decide)

/-! ## The generated programs -/

-- `Exported.programs_inside` at two rounds: the scheme's hearer and decision are inside the
-- interaction of the protocol's export.
example : (valueInteraction L hearer decision [2, 3] .bool).Inside
    ((repeatedExport.interaction L (decode L.carrier) noAnswers [2, 3]).acceptance.comap
      (encode L.carrier .bool)) :=
  Exported.programs_inside (exported := repeatedExport) noAnswers stagePrograms.heard
    stagePrograms.decided rfl .bool

/-- Code of two sizes, a claim and a transcript that accepts at once. -/
def acceptsAll : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [.bool, .tuple []], .tuple [], ⟨[], []⟩⟩
  body := .mk [.compute (.tuple []) (.tuple [])] 0
/-- That code in hand. -/
def accepting : Resolved := .mk acceptsAll 0 [] [] [] []

/-- **Control of the premise on the decision** (`Exported.programs_inside`): with code that
accepts everything in the place of the decision that projection gives, the two programs are not
inside the interaction of the protocol's export. At no round the hearer is done at once, that code
accepts the false claim there, and the export accepts it at no end (`none_false`). -/
theorem accepting_outside : ¬ (valueInteraction L hearer accepting [0, 3] .bool).Inside
    ((repeatedExport.interaction L (decode L.carrier) noAnswers [0, 3]).acceptance.comap
      (encode L.carrier .bool)) := by
  intro inside
  have done : publicHearing L (decode L.carrier) Repeated.linked [0, 3] (.bool false) =
      .done (wireOfRounds []) := by
    kernel_rfl
  have heard : (valueInteraction L hearer accepting [0, 3] .bool).hearing false =
      publicHearing L (decode L.carrier) Repeated.linked [0, 3] (.bool false) :=
    hearing_code (decode L.carrier) stagePrograms.heard (sizes := [0, 3]) rfl _
  have reached : ((valueInteraction L hearer accepting [0, 3] .bool).hearing false).advance [] =
      some (.done (wireOfRounds [])) := by
    rw [heard, done]
    rfl
  obtain ⟨later, found, carries⟩ := (inside false).swap.endAt [] reached
  have accepted : ∃ output, meaning L accepting [0, 3]
      [encode L.carrier .bool false, wireOfRounds []] = pure output :=
    ⟨.tuple [], by kernel_rfl⟩
  obtain ⟨output, taken⟩ := carries () accepted
  exact none_false [] later output found taken

/-- The hearer that projection gives a round of the protocol. -/
def roundHearer : Resolved := (Round.linked.hearer? vocabulary).get (by decide +kernel)

theorem roundHearer_found : Round.linked.hearer? vocabulary = some roundHearer :=
  (Option.some_get _).symm

-- `Round.Code.hearer_inStep` at a round of the protocol: the hearer that projection gives it is
-- in step with the round read off its description.
example (claim : Val L.carrier) :
    Hearing.InStep (fun transcript values =>
        transcript = Val.tuple (Round.fields Round.byName _ [] values))
      (hearingOfBy L (decode L.carrier) (meaning L roundHearer [3] [claim]))
      (Round.hears (Round.Reading.names (decode L.carrier)) Round.byName
        (benchOf L Round.linked [3]) (Round.scaleOf Round.linked [3])
        (Round.publicView Round.linked).body.steps [] [claim]) :=
  (round_code 3).hearer_inStep roundHearer_found rfl (decode L.carrier) claim

/-- Code of one size and a claim that hears nothing. -/
def hearsNothing : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.bool], .tuple [], ⟨[], []⟩⟩
  body := .mk [.compute (.tuple []) (.tuple [])] 0
/-- That code in hand. -/
def silent : Resolved := .mk hearsNothing 0 [] [] [] []

/-- **Control of the premise on the hearer** (`Round.Code.hearer_inStep`): code that hears
nothing, in the place of the hearer that projection gives, is not in step with the round, which
hears a value first. -/
theorem silent_apart : ¬ Hearing.InStep (fun transcript values =>
      transcript = Val.tuple (Round.fields Round.byName _ [] values))
    (hearingOfBy L (decode L.carrier) (meaning L silent [3] [.bool false]))
    (Round.hears (Round.Reading.names (decode L.carrier)) Round.byName
      (benchOf L Round.linked [3]) (Round.scaleOf Round.linked [3])
      (Round.publicView Round.linked).body.steps [] [.bool false]) := by
  rw [show hearingOfBy L (decode L.carrier) (meaning L silent [3] [.bool false]) =
    .done (.tuple []) by kernel_rfl]
  intro stepped
  cases stepped

end QuodSchemesTests.RepeatedRound.Loop
