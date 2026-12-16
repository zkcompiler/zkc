module

import QuodSchemes.RepeatedRound.Loop
import QuodSchemes.RepeatedRound.Installation
import Demonstrandum.Bridge.Coins
import VCVio.OracleComp.Constructions.SampleableType.Measure
import DemonstrandumTests.Support.KernelRfl

/-!
The controls of the repeated round as a loop of calls of its round
(`QuodSchemes.RepeatedRound.Loop`), at the size four, in the interpretation of the scheme's
assembly, whose installation gives the law of the unit's equality of bytes.

The kernel runs the protocol's verifier: at no round it is done at once with the empty sequence,
whatever the claim, and at two rounds a path of two values and two coins ends with the sequence
of the two transcripts. The control: at a claim that is no Boolean a path of a value and a coin
ends in a rejection.

The protocol's part (`repeatedPart`) at one round hears the round and ends with its packet; at
two rounds the second round is heard at the claim that the first round's check gives
(`one_heard`, `two_heard`). The control: at a claim that is no Boolean the part hears a value and
a coin and then rejects (`refused_round`), so no path takes the protocol to an end there
(`refused_ends`).

The decision of a round at the false claim gives whether the value said is the coin drawn, at
the true claim true, and at a claim that is no Boolean nothing. The kernel computes the decision
of the protocol: at no round it accepts the true claim alone;
at one round and the false claim it accepts where the value said is the coin drawn; at two
rounds it accepts where some round's value is its coin. The controls: at a claim that is no
Boolean or at values not below the size, the protocol does not accept.

The protocol agrees with its part (`repeated_agree`). The control: at no round the protocol
accepts the false claim at no end, since its part checks the last claim (`none_false`).

The error of the protocol's export is at most one in the size, a quarter at the size four
(`repeatedEvidence_error_le`), and none at no round; that a player attains a quarter at one round
is shown in `QuodSchemesTests.RepeatedRound.Player`. The prover of the record of completeness
(`repeatedComplete`) says its value where a round starts, at one round and at two, and nothing at
no round and after the last round; what it says is a value below the size
(`repeatedComplete_says`). The control: the false claim is related to no value.

The protocol has at most as many blocks as rounds (`repeated_blocks`) and hears a value first at
a round or more (`repeated_hears`). At the true claim a bound of fewer blocks than rounds is
false, at one round and at two; at a claim that is no Boolean the protocol rejects after its
first block, so one block bounds it at two rounds.
-/

namespace QuodSchemesTests.RepeatedRound.Loop

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol QuodSchemes.RepeatedRound.Loop

/-- The interpretation of the scheme's assembly. -/
abbrev L := model.interpretation

/-- The coins are drawn by the uniform sampler of every coin type. -/
instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  sampling.uniform type

/-- The law of the unit's equality of bytes at the scheme's assembly: the installation's. -/
theorem same : SameBytes L :=
  (lineTable_installs table found rfl assembly_valid
    (List.mem_singleton_self _)).installation.functions.same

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
example : publicHearing L (decode L.carrier) repeatedLinked [0, 3] five =
    .done (wireOfRounds []) := by
  kernel_rfl

-- At two rounds and the false claim, the kernel's run of the verifier along the values zero and
-- two said and the coins one and two drawn ends with the sequence of the two transcripts.
example : (publicHearing L (decode L.carrier) repeatedLinked [2, 3] (.bool false)).advance
      [.heard (.nat 0), .coin four (coinOf 1), .heard (.nat 2), .coin four (coinOf 2)] =
    some (.done (wireOfRounds [roundOf 0 1, roundOf 2 2])) := by
  kernel_rfl

-- The control: at a claim that is no Boolean, at one round and at two, a value and a coin end in
-- a rejection.
example : (publicHearing L (decode L.carrier) repeatedLinked [1, 3] five).advance
    [.heard (.nat 0), .coin four (coinOf 1)] = some .reject := by
  kernel_rfl
example : (publicHearing L (decode L.carrier) repeatedLinked [2, 3] five).advance
    [.heard (.nat 0), .coin four (coinOf 1)] = some .reject := by
  kernel_rfl

/-! ## The hearing of the protocol's part -/

/-- At one round the part hears the round, and its transcript is the round's packet. -/
theorem one_heard {Message : Type} (read : Reader L Message) (claim : Val L.carrier) :
    (repeatedPart read noAnswers 1 3).hearing claim =
      roundThen 3 read claim fun next transcript =>
        .done (((packetOf transcript next, ()), ()), .tuple []) := by
  unfold repeatedPart roundsPart
  rw [calledRounds_eq]
  dsimp only [calledInFrame, Interaction.seq, Interaction.inFrame, Interaction.iterate]
  simp only [roundDetailed_heard, Hearing.map_eq_bind, roundThen_bind, Hearing.bind,
    Interaction.identity, checkPart, valuePart, givenHearing, outputOf, id]
  erw [roundThen_bind, roundThen_bind]
  rfl

/-- At two rounds the part hears the first round and then the second, at the claim that the
first round's check gives. -/
theorem two_heard {Message : Type} (read : Reader L Message) (claim : Val L.carrier) :
    (repeatedPart read noAnswers 2 3).hearing claim =
      roundThen 3 read claim fun next first =>
        roundThen 3 read next fun last second =>
          .done (((packetOf first next, packetOf second last, ()), ()), .tuple []) := by
  unfold repeatedPart roundsPart
  rw [calledRounds_eq]
  dsimp only [calledInFrame, Interaction.seq, Interaction.inFrame, Interaction.iterate]
  simp only [roundDetailed_heard, Hearing.map_eq_bind, roundThen_bind, Hearing.bind,
    Interaction.identity, checkPart, valuePart, givenHearing, outputOf, id]
  erw [roundThen_bind, roundThen_bind]
  refine roundThen_congr 3 read claim fun _ _ next _ => ?_
  erw [Hearing.map_eq_bind, roundThen_bind, roundThen_bind, roundThen_bind]
  rfl

/-- **Control of the claim**: at a claim that is no Boolean, a round hears a value and a coin and
then rejects, whatever follows it, since its check gives nothing there. -/
theorem refused_round {Message α : Type} (read : Reader L Message) {claim : Val L.carrier}
    (notBool : ∀ bit, claim ≠ .bool bit)
    (after : Val L.carrier → Val L.carrier →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf L) α) :
    roundThen 3 read claim after = roundRefusal 3 read := by
  refine congrArg Hearing.hear (funext fun message => ?_)
  cases read (.bounded (challengeSize 3)) message with
  | none => rfl
  | some said =>
    refine congrArg (Hearing.coin four) (funext fun drawn => ?_)
    rw [passed_faults 3 notBool]

example {Message : Type} (read : Reader L Message) :
    (repeatedPart read noAnswers 1 3).hearing five = roundRefusal 3 read := by
  rw [one_heard, refused_round read five_notBool]
  rfl

theorem two_refused {Message : Type} (read : Reader L Message) :
    (repeatedPart read noAnswers 2 3).hearing five = roundRefusal 3 read := by
  rw [two_heard, refused_round read five_notBool]
  rfl

/-- No path takes the protocol at two rounds and a claim that is no Boolean to an end: its part
has none there, and the two are in step. -/
theorem refused_ends (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L))
    (transcript : Val L.carrier) :
    ((repeatedExport.interaction L (decode L.carrier) noAnswers [2, 3]).hearing five).advance
      path ≠ some (.done transcript) := by
  intro reached
  obtain ⟨later, ended, -⟩ :=
    ((repeated_agree (decode L.carrier) noAnswers 2 3).1 five).swap.endAt path reached
  have refused : (roundRefusal 3 (decode L.carrier)).advance path = some (.done later) :=
    two_refused (decode L.carrier) ▸ ended
  exact roundRefusal_done refused

/-! ## The decision -/

/-- The decision of the protocol, read as deciding, at a count of rounds and the size four. -/
abbrev decided (count : Nat) (claim : Val L.carrier) (rounds : List (Val L.carrier)) :
    Option (Val L.carrier) :=
  answeredBy L noAnswers (linkedDecision L repeatedLinked [count, 3] claim (wireOfRounds rounds))

/-- The decision of a round, read as deciding, at the size four. -/
abbrev roundDecided (claim transcript : Val L.carrier) : Option (Val L.carrier) :=
  answeredBy L noAnswers (linkedDecision L roundLinked [3] claim transcript)

/-- The decision of a round at the false claim: whether the value said is the coin drawn. -/
theorem round_false (said drawn : Fin (challengeSize 3)) :
    roundDecided (.bool false) (.tuple [.nat said.val, .nat drawn.val]) =
      some (.bool (said == drawn)) :=
  (congrArg (answeredBy L noAnswers) (round_decides same 3 false said drawn)).trans
    (answeredBy_pure _)

/-- The decision of a round at the true claim: true, whatever its two values. -/
theorem round_true (said drawn : Val L.carrier) :
    roundDecided (.bool true) (.tuple [said, drawn]) = some (.bool true) :=
  (congrArg (answeredBy L noAnswers) (round_decides_true 3 said drawn)).trans (answeredBy_pure _)

/-- **Control of the round's check**: the decision of a round at a claim that is no Boolean gives
nothing, whatever its two values. -/
theorem round_five (said drawn : Val L.carrier) :
    roundDecided five (.tuple [said, drawn]) = none :=
  round_faults noAnswers 3 five_notBool said drawn

-- The kernel computes the same decisions of a round.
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

-- At values that are the same but not below the size the round's check gives nothing, and the
-- protocol does not accept the false claim.
example : passed (I := L) 3 (.bool false) (.nat 7) (.nat 7) = none := by
  kernel_rfl
example : decided 1 (.bool false) [roundOf 7 7] = none := by
  kernel_rfl

/-! ## The protocol and its part -/

-- `repeated_agree` at no round, one and two.
example : (repeatedExport.interaction L (decode L.carrier) noAnswers [0, 3]).Agree
    ((repeatedPart (decode L.carrier) noAnswers 0 3).observed (repeatedNext 0) fun after =>
      after.2) :=
  repeated_agree _ noAnswers 0 3
example : (repeatedExport.interaction L (decode L.carrier) noAnswers [1, 3]).Agree
    ((repeatedPart (decode L.carrier) noAnswers 1 3).observed (repeatedNext 1) fun after =>
      after.2) :=
  repeated_agree _ noAnswers 1 3
example : (repeatedExport.interaction L (decode L.carrier) noAnswers [2, 3]).Agree
    ((repeatedPart (decode L.carrier) noAnswers 2 3).observed (repeatedNext 2) fun after =>
      after.2) :=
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
  have held : (Val.bool false : Val L.carrier) = .bool true := (inside output accepted).1.1.2.1
  cases held

/-! ## The records -/

-- `repeatedEvidence_error_le`: the error of the protocol's export is at most a quarter at the
-- size four.
theorem error_quarter (count : Nat) (claim : Val L.carrier)
    (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers count 3 same).error claim path ≤ 1 / 4 :=
  (repeatedEvidence_error_le noAnswers count 3 same claim path).trans_eq (by
    rw [challengeSize_eq]; norm_num)

example (claim : Val L.carrier) (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers 1 3 same).error claim path ≤ 1 / 4 ∧
      (repeatedEvidence noAnswers 2 3 same).error claim path ≤ 1 / 4 :=
  ⟨error_quarter 1 claim path, error_quarter 2 claim path⟩

-- At no round the error is none: the protocol hears nothing, and what follows the rounds has no
-- error.
example (claim : Val L.carrier) (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers 0 3 same).error claim path = 0 :=
  rfl

/-- The value two, below the size four. -/
abbrev two : Fin (challengeSize 3) := coinOf 2

-- At one round the prover of the protocol's record of completeness says its value at the empty
-- path.
example : (repeatedComplete (I := L) noAnswers 1 3).speak (.bool true) two [] = some (.nat 2) := by
  kernel_rfl

-- At two rounds it says its value again after the first round.
example : (repeatedComplete (I := L) noAnswers 2 3).speak (.bool true) two
    [.heard (.nat 2), .coin four (coinOf 1)] = some (.nat 2) := by
  kernel_rfl

-- `repeatedComplete_says` at those values.
example : ∃ value : Fin (challengeSize 3), (Val.nat 2 : Val L.carrier) = .nat value.val :=
  repeatedComplete_says noAnswers 1 3 (.bool true) two [] (.nat 2) (by kernel_rfl)
example : ∃ value : Fin (challengeSize 3), (Val.nat 2 : Val L.carrier) = .nat value.val :=
  repeatedComplete_says noAnswers 2 3 (.bool true) two [.heard (.nat 2), .coin four (coinOf 1)]
    (.nat 2) (by kernel_rfl)

-- The prover says nothing at no round, and nothing after the last round.
example : (repeatedComplete (I := L) noAnswers 0 3).speak (.bool true) two [] = none := by
  kernel_rfl
example : (repeatedComplete (I := L) noAnswers 1 3).speak (.bool true) two
    [.heard (.nat 2), .coin four (coinOf 1)] = none := by
  kernel_rfl

/-- **Control of the relation**: the false claim is related to no value, so the record of
completeness bounds no run at it; the honest run there is rejected where the coin is not the
value said (`last_false`). -/
theorem false_unrelated (value : Fin (challengeSize 3)) :
    ¬ holdsWith (I := L) 3 (.bool false) value :=
  nofun

/-! ## The shape of the hearing -/

-- `repeated_blocks` at no round, one and two. The statements bind the claim, so that the
-- elaborator does not unfold the hearing at the scheme's interpretation.
example : ∀ claim : Val L.carrier, ((repeatedExport.interaction L (decode L.carrier) noAnswers
    [0, 3]).hearing claim).blocksAtMost 0 :=
  repeated_blocks (decode L.carrier) noAnswers 0 3
example : ∀ claim : Val L.carrier, ((repeatedExport.interaction L (decode L.carrier) noAnswers
    [1, 3]).hearing claim).blocksAtMost 1 :=
  repeated_blocks (decode L.carrier) noAnswers 1 3
example : ∀ claim : Val L.carrier, ((repeatedExport.interaction L (decode L.carrier) noAnswers
    [2, 3]).hearing claim).blocksAtMost 2 :=
  repeated_blocks (decode L.carrier) noAnswers 2 3

-- `repeated_hears` at one round and at two.
example : ∀ claim : Val L.carrier, ∃ next, (repeatedExport.interaction L (decode L.carrier)
    noAnswers [1, 3]).hearing claim = .hear next :=
  repeated_hears (decode L.carrier) noAnswers 0 3
example : ∀ claim : Val L.carrier, ∃ next, (repeatedExport.interaction L (decode L.carrier)
    noAnswers [2, 3]).hearing claim = .hear next :=
  repeated_hears (decode L.carrier) noAnswers 1 3

-- The control of `repeated_hears`: at no round the verifier's run is done at once (above), so
-- it hears nothing.

/-- **Control of `repeated_blocks`**: at one round and the true claim the protocol has a block; a
bound of no block is false. -/
theorem one_round_blocks : ¬ ((repeatedExport.interaction L (decode L.carrier) noAnswers
    [1, 3]).hearing (.bool true)).blocksAtMost 0 := by
  intro bounded
  have part := ((repeated_agree (decode L.carrier) noAnswers 1 3).2 (.bool true)).blocksAtMost
    bounded
  change ((repeatedPart (decode L.carrier) noAnswers 1 3).hearing (.bool true)).blocksAtMost 0
    at part
  rw [one_heard] at part
  exact part (.nat 0)

/-- **Control of `repeated_blocks`**: at two rounds and the true claim the protocol has two
blocks; a bound of one block is false. -/
theorem two_round_blocks : ¬ ((repeatedExport.interaction L (decode L.carrier) noAnswers
    [2, 3]).hearing (.bool true)).blocksAtMost 1 := by
  intro bounded
  have part := ((repeated_agree (decode L.carrier) noAnswers 2 3).2 (.bool true)).blocksAtMost
    bounded
  change ((repeatedPart (decode L.carrier) noAnswers 2 3).hearing (.bool true)).blocksAtMost 1
    at part
  rw [two_heard] at part
  have first := part (.nat 0) (coinOf 0)
  beta_reduce at first
  rw [passed_true] at first
  exact first (.nat 0)

-- At a claim that is no Boolean the protocol rejects after its first block, so at two rounds one
-- block bounds it.
example : ((repeatedExport.interaction L (decode L.carrier) noAnswers [2, 3]).hearing
    five).blocksAtMost 1 := by
  refine ((repeated_agree (decode L.carrier) noAnswers 2 3).1 five).blocksAtMost ?_
  change ((repeatedPart (decode L.carrier) noAnswers 2 3).hearing five).blocksAtMost 1
  rw [two_heard, refused_round _ five_notBool]
  intro message
  beta_reduce
  split
  · trivial
  · exact fun _ => trivial

end QuodSchemesTests.RepeatedRound.Loop
