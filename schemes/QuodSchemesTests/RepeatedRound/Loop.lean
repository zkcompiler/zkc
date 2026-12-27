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

The protocol's part (`repeatedPart`) at one round and a Boolean claim is in step with the round
read off its description and ends with its packet (`one_heard`); at two rounds the second round
is heard at the claim that the first round's check gives (`two_heard`). The kernel runs both once,
which shows the verifier's result in a packet: `Demonstrandum.Source.Round.Code` tells the number
of the results and not their values. The control: at a claim that is no Boolean a round hears a
value and a coin and then rejects (`refused_round`), so the part at a round or more does
(`part_refused`).

The decision of a round at the false claim gives whether the value said is the coin drawn, at
the true claim true, and at a claim that is no Boolean nothing. The kernel computes the decision
of the protocol: at no round it accepts the true claim alone;
at one round and the false claim it accepts where the value said is the coin drawn; at two
rounds it accepts where some round's value is its coin. The controls: at a claim that is no
Boolean or at values not below the size, the protocol does not accept.

The protocol agrees with its part (`repeated_agree`). The control: at no round the protocol
accepts the false claim at no end, since its part checks the last claim (`none_false`). At a round
or more and a claim that is no Boolean it hears a value and a coin and then rejects, as its part
does (`protocol_refused`): no path takes it to an end there (`refused_ends`), and one block bounds
it (`refused_blocks`), at every count of rounds. The scheme's hearer is given a Boolean, so the
protocol alone is read at such a claim.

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
the two programs are not inside (`accepting_outside`), nor are they with code that hears nothing in
the place of the hearer (`silent_outside`), and that code in the place of the round's hearer
(`roundHearer`) is not in step with the round (`silent_apart`).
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

section Part

variable {Message : Type} (read : Reader L Message)

/-- The round read off its description, as the code hears it. -/
abbrev roundHeard (claim : Val L.carrier) :=
  Round.hears (Round.Reading.names read) Round.byName (benchOf L Round.linked [3])
    (Round.scaleOf Round.linked [3]) (Round.publicView Round.linked).body.steps [] [claim]

/-- The values of a round: the value said and the coin drawn. -/
abbrev Heard := Round.Values L (Name OracleLabel) (Round.wire Round.linked [3])

/-- The claim after a round at a Boolean claim: the claim holds, or the value said is the coin. -/
abbrev nextClaim (claim : Bool) (values : Heard) : Bool :=
  claim || (show Fin (challengeSize 3) from values.1) == values.2.1

/-- A packet of a round at a Boolean claim: the entries of its wire, the claim after it, and the
results of its verifiers. -/
def Packs (claim : Bool) (values : Heard) (packet : AtKept L Unit) : Prop :=
  ∃ kept, packet = (.tuple [.tuple (Round.fields Round.byName _ [] values),
    .bool (nextClaim claim values), .tuple kept], ())

/-- The code of a round is in step with the round read off its description, and ends with a packet
of its values. -/
theorem round_heard (claim : Bool) :
    Hearing.InStep (fun packet values => Packs claim values packet)
      ((roundAt read noAnswers 3).hearing (.bool claim, ())) (roundHeard read (.bool claim)) :=
  ((round_code 3).inStep rfl (Round.keeps_names read noAnswers) (claim := (.bool claim, ()))
    (before := []) trivial).weaken fun packet values ⟨_, kept, packed, _, _, gives⟩ =>
      ⟨kept, Prod.ext (packed.trans (by
        rw [gives (Round.nothingKnown L) (.bool (nextClaim claim values))
          (Round.outputAt_of_gives (.names (Round.nothingKnown L))
            (round_gives _ 3 claim values.1 values.2.1))]
        rfl)) rfl⟩

/-- At one round the part hears the round, and its transcript is the round's packet. -/
theorem one_heard (claim : Bool) :
    Hearing.InStep (fun transcript values => ∃ packet, Packs claim values packet ∧
        transcript = (((packet, ()), ()), Val.tuple [], ()))
      ((repeatedPart read noAnswers 1 3).hearing (.bool claim, ()))
      (roundHeard read (.bool claim)) := by
  unfold repeatedPart roundsPart
  rw [calledRounds_eq, ← Hearing.bind_done (roundHeard read (.bool claim))]
  dsimp only [calledInFrame, Interaction.seq, Interaction.inFrame, Interaction.iterate]
  simp only [Hearing.map_eq_bind]
  erw [Hearing.bind_assoc, Hearing.bind_assoc]
  exact (round_heard read claim).bind fun packet _ packs => .done ⟨packet, packs, rfl⟩

/-- At two rounds the part hears the first round and then the second, at the claim that the
first round's check gives. -/
theorem two_heard (claim : Bool) :
    Hearing.InStep (fun transcript (values : Heard × Heard) => ∃ first second,
        Packs claim values.1 first ∧ Packs (nextClaim claim values.1) values.2 second ∧
        transcript = (((first, second, ()), ()), Val.tuple [], ()))
      ((repeatedPart read noAnswers 2 3).hearing (.bool claim, ()))
      ((roundHeard read (.bool claim)).bind fun first =>
        (roundHeard read (.bool (nextClaim claim first))).bind fun second =>
          .done (first, second)) := by
  unfold repeatedPart roundsPart
  rw [calledRounds_eq]
  dsimp only [calledInFrame, Interaction.seq, Interaction.inFrame, Interaction.iterate]
  simp only [Hearing.map_eq_bind]
  erw [Hearing.bind_assoc, Hearing.bind_assoc]
  refine (round_heard read claim).bind fun first values packs => ?_
  obtain ⟨kept, rfl⟩ := packs
  erw [Hearing.map_eq_bind, Hearing.bind_assoc, Hearing.bind_assoc]
  exact (round_heard read (nextClaim claim values)).bind fun second _ packs =>
    .done ⟨_, second, ⟨kept, rfl⟩, packs, rfl⟩

-- The kernel's run of the part along the values said and the coins drawn, at one round and at
-- two: each round's packet has the empty tuple as the result of its verifier.
example : ((repeatedPart (decode L.carrier) noAnswers 1 3).hearing (.bool false, ())).advance
      [.heard (.nat 0), .coin four (coinOf 1)] =
    some (.done ((((packetOf (roundOf 0 1) (.bool false), ()), ()), ()), .tuple [], ())) := by
  kernel_rfl
example : ((repeatedPart (decode L.carrier) noAnswers 2 3).hearing (.bool false, ())).advance
      [.heard (.nat 0), .coin four (coinOf 0), .heard (.nat 2), .coin four (coinOf 1)] =
    some (.done ((((packetOf (roundOf 0 0) (.bool true), ()),
      (packetOf (roundOf 2 1) (.bool true), ()), ()), ()), .tuple [], ())) := by
  kernel_rfl

/-- A hearing of a value and a coin that then rejects, whatever the two are. -/
def refusal {Ended : Type} : Hearing Message (CoinTypeOf vocabulary) (CoinOf L) Ended :=
  .hear fun message => match read (.bounded (challengeSize 3)) message with
    | none => .reject
    | some _ => .coin four fun _ => .reject

/-- **Control of the claim**: at a claim that is no Boolean, a round hears a value and a coin and
then rejects, since its check gives nothing there. -/
theorem refused_round {claim : Val L.carrier} (notBool : ∀ bit, claim ≠ .bool bit) :
    roundHeard read claim = refusal read := by
  refine congrArg Hearing.hear (funext fun message => ?_)
  show Option.elim (read (.bounded (challengeSize 3)) message) _ _ = _
  cases read (.bounded (challengeSize 3)) message with
  | none => rfl
  | some said =>
    refine congrArg (Hearing.coin four) (funext fun drawn => ?_)
    cases claim with
    | bool bit => exact absurd rfl (notBool bit)
    | _ => rfl

/-- What follows a hearing in step with a refusal is in step with one: neither has an end. -/
theorem refusal_follows {First Second Third : Type} {related : First → Third → Prop}
    {hearing : Hearing Message (CoinTypeOf vocabulary) (CoinOf L) First}
    (inStep : Hearing.InStep related hearing (refusal read))
    (after : First → Hearing Message (CoinTypeOf vocabulary) (CoinOf L) Second) :
    Hearing.InStep (fun _ (_ : Unit) => False) (hearing.bind after) (refusal read) := by
  have none_ends {Ended Other : Type} (next : Ended → Hearing Message _ _ Other) :
      Hearing.InStep (fun _ (_ : Unit) => False) ((refusal read).bind next) (refusal read) := by
    refine .hear fun message => ?_
    beta_reduce
    cases read (.bounded (challengeSize 3)) message with
    | none => exact .reject
    | some _ => exact .coin four fun _ => .reject
  have ended := inStep.trans (Hearing.bind_done (refusal read) ▸ none_ends .done)
    (joined := fun _ _ => False) fun _ _ _ _ absurd => absurd
  exact (ended.bind (joined := fun _ (_ : Unit) => False) (after := after) (afterOther := .done)
    fun _ _ absurd => absurd.elim).trans (none_ends _) fun _ _ _ absurd _ => absurd

/-- **Control of the claim**: at a round or more and a claim that is no Boolean, the part hears a
value and a coin and then rejects, as its first round does. -/
theorem part_refused (count : Nat) {claim : Val L.carrier} (notBool : ∀ bit, claim ≠ .bool bit) :
    Hearing.InStep (fun _ (_ : Unit) => False)
      ((repeatedPart read noAnswers (count + 1) 3).hearing (claim, ())) (refusal read) := by
  have first := (round_code 3).inStep rfl (Round.keeps_names read noAnswers)
    (claim := (claim, ())) (before := []) trivial
  rw [show (Round.interaction (Round.Reading.names read) _ [] roundExport.description [3]).hearing
    (claim, ()).1 = refusal read from refused_round read notBool] at first
  unfold repeatedPart roundsPart
  rw [calledRounds_eq]
  dsimp only [calledInFrame, Interaction.seq, Interaction.inFrame, Interaction.iterate]
  simp only [Hearing.map_eq_bind]
  erw [Hearing.bind_assoc, Hearing.bind_assoc]
  exact refusal_follows read first _

end Part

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

/-- The decision of a round at the true claim: true, whatever its two values. -/
theorem round_true (said drawn : Val L.carrier) :
    roundDecided (.bool true) (.tuple [said, drawn]) = some (.bool true) := by
  kernel_rfl

/-- **Control of the round's check**: the decision of a round at a claim that is no Boolean gives
nothing, whatever its two values. -/
theorem round_five (said drawn : Val L.carrier) :
    roundDecided five (.tuple [said, drawn]) = none := by
  kernel_rfl

-- The kernel computes the decision of a round at the false claim.
example : roundDecided (.bool false) (roundOf 2 2) = some (.bool true) := by kernel_rfl
example : roundDecided (.bool false) (roundOf 2 1) = some (.bool false) := by kernel_rfl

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

section Refused

variable {Message : Type} (read : Reader L Message) (count : Nat) {claim : Val L.carrier}
  (notBool : ∀ bit, claim ≠ .bool bit)
include notBool

/-- **Control of the claim**: at a round or more and a claim that is no Boolean, the protocol
hears a value and a coin and then rejects, as its part does. -/
theorem protocol_refused :
    Hearing.InStep (fun _ (_ : Unit) => False)
      ((repeatedExport.interaction L read noAnswers [count + 1, 3]).hearing claim)
      (refusal read) := by
  have inStep := (repeated_agree read noAnswers (count + 1) 3).1 claim
  unfold Interaction.InsideAt at inStep
  rw [Interaction.unkept_hearing] at inStep
  exact inStep.trans (part_refused read count notBool) fun _ _ _ _ absurd => absurd

/-- No path takes the protocol at a round or more and such a claim to an end. -/
theorem refused_ends (path : Path Message (CoinTypeOf vocabulary) (CoinOf L))
    (transcript : Val L.carrier) :
    ((repeatedExport.interaction L read noAnswers [count + 1, 3]).hearing claim).advance path ≠
      some (.done transcript) := fun reached =>
  have ⟨_, _, absurd⟩ := (protocol_refused read count notBool).swap.endAt path reached
  absurd

/-- One block bounds the protocol at such a claim, at every count of rounds. -/
theorem refused_blocks :
    ((repeatedExport.interaction L read noAnswers [count + 1, 3]).hearing claim).blocksAtMost
      1 := by
  refine (protocol_refused read count notBool).blocksAtMost fun message => ?_
  beta_reduce
  cases read (.bounded (challengeSize 3)) message with
  | none => trivial
  | some _ => exact fun _ => trivial

end Refused

-- `refused_blocks` at two rounds and the claim five.
example : ((repeatedExport.interaction L (decode L.carrier) noAnswers [2, 3]).hearing
    five).blocksAtMost 1 :=
  refused_blocks _ 1 five_notBool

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

-- `Exported.programs_inside` at every list of sizes, of any length: the scheme's hearer and its
-- decision are inside the interaction of the protocol's export.
example (sizes : List Nat) : (valueInteraction L hearer decision sizes .bool).Inside
    ((repeatedExport.interaction L (decode L.carrier) noAnswers sizes).acceptance.comap
      (encode L.carrier .bool)) :=
  Exported.programs_inside (exported := repeatedExport) noAnswers stagePrograms.heard
    stagePrograms.decided .bool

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
    hearing_code (decode L.carrier) stagePrograms.heard _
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

/-- Code of some sizes and a claim that hears nothing. -/
def hearsNothing (sizes : Nat) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨sizes, [.bool], .tuple [], ⟨[], []⟩⟩
  body := .mk [.compute (.tuple []) (.tuple [])] 0
/-- That code in hand. -/
def silent (sizes : Nat) : Resolved := .mk (hearsNothing sizes) 0 [] [] [] []

/-- **Control of the premise on the hearer** (`Exported.programs_inside`): with code that hears
nothing in the place of the hearer that projection gives, the two programs are not inside the
interaction of the protocol's export, which hears a value first at one round. -/
theorem silent_outside : ¬ (valueInteraction L (silent 2) decision [1, 3] .bool).Inside
    ((repeatedExport.interaction L (decode L.carrier) noAnswers [1, 3]).acceptance.comap
      (encode L.carrier .bool)) := by
  intro inside
  have stepped := inside true
  obtain ⟨next, hears⟩ :=
    repeated_hears (decode L.carrier) noAnswers 0 3 (encode L.carrier .bool true)
  have ends : (valueInteraction L (silent 2) decision [1, 3] .bool).hearing true =
      .done (.tuple []) := by
    kernel_rfl
  have outer : ((repeatedExport.interaction L (decode L.carrier) noAnswers [1, 3]).acceptance.comap
      (encode L.carrier .bool)).hearing true = .hear next := hears
  unfold Interaction.InsideAt at stepped
  rw [ends, outer] at stepped
  cases stepped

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
  (round_code 3).hearer_inStep roundHearer_found (decode L.carrier) claim

/-- **Control of the premise on the hearer** (`Round.Code.hearer_inStep`): code that hears
nothing, in the place of the hearer that projection gives, is not in step with the round, which
hears a value first. -/
theorem silent_apart : ¬ Hearing.InStep (fun transcript values =>
      transcript = Val.tuple (Round.fields Round.byName _ [] values))
    (hearingOfBy L (decode L.carrier) (meaning L (silent 1) [3] [.bool false]))
    (Round.hears (Round.Reading.names (decode L.carrier)) Round.byName
      (benchOf L Round.linked [3]) (Round.scaleOf Round.linked [3])
      (Round.publicView Round.linked).body.steps [] [.bool false]) := by
  rw [show hearingOfBy L (decode L.carrier) (meaning L (silent 1) [3] [.bool false]) =
    .done (.tuple []) by kernel_rfl]
  intro stepped
  cases stepped

end QuodSchemesTests.RepeatedRound.Loop
