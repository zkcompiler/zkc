module

import QuodSchemes.RepeatedRound.Loop
import QuodSchemes.RepeatedRound.Installation
import Demonstrandum.Bridge.Coins
import VCVio.OracleComp.Constructions.SampleableType.Measure
import DemonstrandumTests.Support.KernelRfl

/-!
The controls of the repeated round as its rounds in turn (`QuodSchemes.RepeatedRound.Loop`), at
the size four, in the interpretation of the scheme's assembly, whose installation gives the law of
the unit's equality of bytes.

The hearing of the protocol (`repeated_hearing`) at no round is the empty sequence at once,
whatever the claim; at one round it is the round heard and its transcript alone in the sequence;
at two rounds the second round is heard at the claim that the first round's check gives. The
kernel runs the verifier along a path at two rounds to the sequence of the two transcripts. The
control: at a claim that is no Boolean, the protocol at a round or more hears a value and a coin
and then rejects, since the round's check gives nothing there; no path reaches an end.

The decision (`repeated_decision`) is the decisions of the rounds in turn and then the check of
the last claim (`lastChecked`). At no round it accepts the true claim alone. At one round and the
false claim it accepts where the value said is the coin drawn; where it is not, the last claim is
false and the protocol does not accept. At two rounds it accepts where some round's value is its
coin, and the kernel computes the same decisions. The control: at a transcript at which a round's
check gives nothing, at a claim that is no Boolean or at values not below the size, the protocol
does not accept.

The protocol agrees with its rounds in turn (`repeated_agree`). The control: the rounds without
the check of the last claim accept the false claim at no round, where the protocol does not, so
the two do not agree.

The error of the protocol's export is that of its rounds in turn, at most one in the size, a
quarter at the size four (`repeatedEvidence_error_le`), and none at no round; that a player
attains a quarter at one round is shown in `QuodSchemesTests.RepeatedRound.Player`. The prover of
the record of completeness (`repeatedComplete`) says its value where a round starts, at one round
and at two, and nothing at no round and after the last round; what it says is a value below the
size (`repeatedComplete_says`). The control: the false claim is related to no value.

The protocol has at most as many blocks as rounds (`repeated_blocks`). At the true claim a bound
of fewer blocks than rounds is false, at one round and at two; at a claim that is no Boolean the
protocol rejects after its first block, so one block bounds it at two rounds.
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

/-- The hearing of the protocol's interaction is its public hearing, through its rounds in turn.
-/
theorem exported_public (count : Nat) (claim : Val L.carrier) :
    (repeatedExport.interaction L (decode L.carrier) noAnswers [count, 3]).hearing claim =
      publicHearing L (decode L.carrier) repeatedLinked [count, 3] claim := by
  rw [repeated_hearing_inTurn, inTurn_hearing, repeated_hearing, Hearing.map_map]
  rfl

/-! ## The hearing -/

/-- At no round the protocol hears nothing: the empty sequence, at once, whatever the claim. -/
theorem none_heard {Message : Type} (read : Reader L Message) (claim : Val L.carrier) :
    publicHearing L read repeatedLinked [0, 3] claim = .done (wireOfRounds []) :=
  repeated_hearing read 0 3 claim

/-- At one round the protocol hears the round, and its transcript is the round's alone in the
sequence. -/
theorem one_heard {Message : Type} (read : Reader L Message) (claim : Val L.carrier) :
    publicHearing L read repeatedLinked [1, 3] claim =
      roundThen 3 read claim fun _ transcript => .done (wireOfRounds [transcript]) := by
  rw [repeated_hearing, roundsHearing, Hearing.map_eq_bind, roundThen_bind]
  rfl

/-- At two rounds the protocol hears the first round and then the second, at the claim that the
first round's check gives. -/
theorem two_heard {Message : Type} (read : Reader L Message) (claim : Val L.carrier) :
    publicHearing L read repeatedLinked [2, 3] claim =
      roundThen 3 read claim fun next first =>
        roundThen 3 read next fun _ second => .done (wireOfRounds [first, second]) := by
  rw [repeated_hearing, roundsHearing, Hearing.map_eq_bind, roundThen_bind]
  refine roundThen_congr 3 read claim fun _ _ next _ => ?_
  simp only [roundsHearing, Hearing.map_eq_bind, Hearing.bind_assoc, roundThen_bind]
  rfl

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

/-- **Control of the claim**: at a claim that is no Boolean, the protocol at a round or more hears
a value and a coin and then rejects, since the round's check gives nothing there. -/
theorem refused_heard {Message : Type} (read : Reader L Message) (count : Nat)
    {claim : Val L.carrier} (notBool : ∀ bit, claim ≠ .bool bit) :
    publicHearing L read repeatedLinked [count + 1, 3] claim = roundRefusal 3 read := by
  rw [repeated_hearing, roundsHearing, Hearing.map_eq_bind, roundThen_bind]
  refine congrArg Hearing.hear (funext fun message => ?_)
  beta_reduce
  cases read (.bounded (challengeSize 3)) message with
  | none => rfl
  | some said =>
    refine congrArg (Hearing.coin four) (funext fun drawn => ?_)
    rw [passed_faults 3 notBool]

example {Message : Type} (read : Reader L Message) :
    publicHearing L read repeatedLinked [1, 3] five = roundRefusal 3 read :=
  refused_heard read 0 five_notBool
example {Message : Type} (read : Reader L Message) :
    publicHearing L read repeatedLinked [2, 3] five = roundRefusal 3 read :=
  refused_heard read 1 five_notBool

-- No path takes the protocol at such a claim to an end.
example {Message : Type} (read : Reader L Message)
    (path : Path Message (CoinTypeOf vocabulary) (CoinOf L)) (transcript : Val L.carrier) :
    (publicHearing L read repeatedLinked [2, 3] five).advance path ≠
      some (.done transcript) := by
  rw [refused_heard read 1 five_notBool]
  exact roundRefusal_done

/-! ## The decision -/

/-- The decision of the protocol, read as deciding, at a count of rounds and the size four. -/
abbrev decided (count : Nat) (claim : Val L.carrier) (rounds : List (Val L.carrier)) :
    Option (Val L.carrier) :=
  answeredBy L noAnswers (linkedDecision L repeatedLinked [count, 3] claim (wireOfRounds rounds))

/-- The decision of a round, read as deciding, at the size four. -/
abbrev roundDecided (claim transcript : Val L.carrier) : Option (Val L.carrier) :=
  answeredBy L noAnswers (linkedDecision L roundLinked [3] claim transcript)

/-- At no round the decision is the check of the claim as it is. -/
theorem none_decided (claim : Val L.carrier) : decided 0 claim [] = lastChecked claim :=
  repeated_decision noAnswers 0 3 claim ()

/-- At one round the decision is the round's decision and then the check of its output claim. -/
theorem one_decided (claim first : Val L.carrier) :
    decided 1 claim [first] = (roundDecided claim first).bind lastChecked := by
  refine (repeated_decision noAnswers 1 3 claim (first, ())).trans ?_
  change ((roundDecided claim first).bind some).bind lastChecked = _
  rw [Option.bind_fun_some]

/-- At two rounds the decision is the two rounds' decisions in turn, the second at the output
claim of the first, and then the check of the last claim. -/
theorem two_decided (claim first second : Val L.carrier) :
    decided 2 claim [first, second] =
      ((roundDecided claim first).bind fun next => roundDecided next second).bind lastChecked := by
  refine (repeated_decision noAnswers 2 3 claim (first, second, ())).trans ?_
  change ((roundDecided claim first).bind fun next =>
    (roundDecided next second).bind some).bind lastChecked = _
  simp only [Option.bind_fun_some]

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

/-- The decision of a round at a claim that is no Boolean: nothing. -/
theorem round_five (said drawn : Val L.carrier) :
    roundDecided five (.tuple [said, drawn]) = none :=
  round_faults noAnswers 3 five_notBool said drawn

-- At no round the true claim is accepted with the empty tuple; the false claim and a claim that
-- is no Boolean are not.
example : decided 0 (.bool true) [] = some (.tuple []) := none_decided _
example : decided 0 (.bool false) [] = none := none_decided _
example : decided 0 five [] = none := none_decided _

-- At one round and the false claim, the protocol accepts where the value said is the coin.
example : decided 1 (.bool false) [roundOf 2 2] = some (.tuple []) := by
  rw [one_decided, round_false (coinOf 2) (coinOf 2)]
  rfl

/-- **Control of the last claim**: at one round, the false claim and a coin that is not the value
said, the last claim is false, and the protocol does not accept. -/
theorem last_false : decided 1 (.bool false) [roundOf 2 1] = none := by
  rw [one_decided, round_false (coinOf 2) (coinOf 1)]
  rfl

-- At two rounds and the false claim, the protocol accepts where the second round's value is its
-- coin, or the first round's, after which the second round is at the true claim; and not where
-- neither is.
example : decided 2 (.bool false) [roundOf 0 1, roundOf 0 0] = some (.tuple []) := by
  rw [two_decided, round_false (coinOf 0) (coinOf 1)]
  show (roundDecided (.bool false) (roundOf 0 0)).bind lastChecked = _
  rw [round_false (coinOf 0) (coinOf 0)]
  rfl
example : decided 2 (.bool false) [roundOf 0 0, roundOf 0 1] = some (.tuple []) := by
  rw [two_decided, round_false (coinOf 0) (coinOf 0)]
  show (roundDecided (.bool true) (roundOf 0 1)).bind lastChecked = _
  rw [round_true]
  rfl
example : decided 2 (.bool false) [roundOf 0 1, roundOf 0 2] = none := by
  rw [two_decided, round_false (coinOf 0) (coinOf 1)]
  show (roundDecided (.bool false) (roundOf 0 2)).bind lastChecked = _
  rw [round_false (coinOf 0) (coinOf 2)]
  rfl

-- The kernel computes the same decisions through no theorem.
example : decided 2 (.bool false) [roundOf 0 1, roundOf 0 0] = some (.tuple []) := by
  kernel_rfl
example : decided 2 (.bool false) [roundOf 0 1, roundOf 0 2] = none := by
  kernel_rfl

/-- **Control of the round's check**: at a claim that is no Boolean the first round's check gives
nothing, and the protocol does not accept, whatever the values. -/
theorem check_none (said drawn second : Val L.carrier) :
    decided 2 five [.tuple [said, drawn], second] = none := by
  rw [two_decided, round_five]
  rfl

-- At values that are the same but not below the size the round's check gives nothing, and the
-- protocol does not accept the false claim.
example : passed (I := L) 3 (.bool false) (.nat 7) (.nat 7) = none := by
  kernel_rfl
example : decided 1 (.bool false) [roundOf 7 7] = none := by
  kernel_rfl

/-! ## The protocol and its rounds in turn -/

-- `repeated_agree` at no round, one and two.
example : (repeatedExport.interaction L (decode L.carrier) noAnswers [0, 3]).Agree
    (inTurn noAnswers 0 3) :=
  repeated_agree noAnswers 0 3
example : (repeatedExport.interaction L (decode L.carrier) noAnswers [1, 3]).Agree
    (inTurn noAnswers 1 3) :=
  repeated_agree noAnswers 1 3
example : (repeatedExport.interaction L (decode L.carrier) noAnswers [2, 3]).Agree
    (inTurn noAnswers 2 3) :=
  repeated_agree noAnswers 2 3

/-- **Control of the check of the last claim**: the rounds alone, at no round, accept the false
claim, which the protocol does not accept, so they are not inside it there. -/
theorem rounds_alone_outside : ¬ (roundsOf (I := L) noAnswers 0 3 0).InsideAt (.bool false)
    (repeatedExport.interaction L (decode L.carrier) noAnswers [0, 3]) := by
  intro inside
  unfold Interaction.InsideAt at inside
  rw [repeated_hearing_inTurn, inTurn_hearing] at inside
  change Hearing.InStep _ (.done ()) (.done (wireOfRounds [])) at inside
  cases inside with
  | done related =>
    have accepted := (repeated_accepts noAnswers 0 3 (.bool false) ((), ()) (.bool false)).mp
      (related (.bool false) rfl)
    cases accepted.2

theorem rounds_alone_disagree :
    ¬ (repeatedExport.interaction L (decode L.carrier) noAnswers [0, 3]).Agree
      (roundsOf noAnswers 0 3 0) :=
  fun agree => rounds_alone_outside (agree.2 (.bool false))

/-! ## The records -/

-- `repeatedEvidence_error` and `repeatedEvidence_error_le`: the error of the protocol's export is
-- that of its rounds in turn, at most a quarter at the size four.
example (count : Nat) (claim : Val L.carrier)
    (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers same count 3).error claim path =
      (inTurnExport noAnswers same count 3).error claim path :=
  congrFun (congrFun (repeatedEvidence_error noAnswers same count 3) claim) path

theorem error_quarter (count : Nat) (claim : Val L.carrier)
    (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers same count 3).error claim path ≤ 1 / 4 :=
  (repeatedEvidence_error_le noAnswers same count 3 claim path).trans_eq (by
    rw [challengeSize_eq]; norm_num)

example (claim : Val L.carrier) (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers same 1 3).error claim path ≤ 1 / 4 ∧
      (repeatedEvidence noAnswers same 2 3).error claim path ≤ 1 / 4 :=
  ⟨error_quarter 1 claim path, error_quarter 2 claim path⟩

-- At no round the error is none: the protocol hears nothing, and what follows the rounds has no
-- error.
example (claim : Val L.carrier) (path : Path (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L)) :
    (repeatedEvidence noAnswers same 0 3).error claim path = 0 :=
  rfl

/-- The value two, below the size four. -/
abbrev two : Fin (challengeSize 3) := coinOf 2

-- `repeatedComplete_speak_carry`: at one round the prover of the protocol's record of
-- completeness says its value at the empty path, as that of its rounds in turn does.
example : (repeatedComplete (I := L) noAnswers 1 3).speak (.bool true) two [] = some (.nat 2) ∧
    (inTurnComplete (I := L) noAnswers 1 3).speak (.bool true) two [] = some (.nat 2) := by
  rw [(repeatedComplete_speak_carry noAnswers 1 3).1, and_self]
  kernel_rfl

-- At two rounds it says its value again after the first round.
example : (repeatedComplete (I := L) noAnswers 2 3).speak (.bool true) two
    [.heard (.nat 2), .coin four (coinOf 1)] = some (.nat 2) := by
  rw [(repeatedComplete_speak_carry noAnswers 2 3).1]
  kernel_rfl

-- `repeatedComplete_says` at those values.
example : ∃ value : Fin (challengeSize 3), (Val.nat 2 : Val L.carrier) = .nat value.val :=
  repeatedComplete_says noAnswers 1 3 (.bool true) two [] (.nat 2) (by
    rw [(repeatedComplete_speak_carry noAnswers 1 3).1]
    kernel_rfl)
example : ∃ value : Fin (challengeSize 3), (Val.nat 2 : Val L.carrier) = .nat value.val :=
  repeatedComplete_says noAnswers 2 3 (.bool true) two [.heard (.nat 2), .coin four (coinOf 1)]
    (.nat 2) (by
      rw [(repeatedComplete_speak_carry noAnswers 2 3).1]
      kernel_rfl)

-- The prover says nothing at no round, and nothing after the last round.
example : (repeatedComplete (I := L) noAnswers 0 3).speak (.bool true) two [] = none := by
  rw [(repeatedComplete_speak_carry noAnswers 0 3).1]
  kernel_rfl
example : (repeatedComplete (I := L) noAnswers 1 3).speak (.bool true) two
    [.heard (.nat 2), .coin four (coinOf 1)] = none := by
  rw [(repeatedComplete_speak_carry noAnswers 1 3).1]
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
  @repeated_blocks L noAnswers 0 3
example : ∀ claim : Val L.carrier, ((repeatedExport.interaction L (decode L.carrier) noAnswers
    [1, 3]).hearing claim).blocksAtMost 1 :=
  @repeated_blocks L noAnswers 1 3
example : ∀ claim : Val L.carrier, ((repeatedExport.interaction L (decode L.carrier) noAnswers
    [2, 3]).hearing claim).blocksAtMost 2 :=
  @repeated_blocks L noAnswers 2 3

/-- **Control of `repeated_blocks`**: at one round and the true claim the protocol has a block; a
bound of no block is false. -/
theorem one_round_blocks : ¬ ((repeatedExport.interaction L (decode L.carrier) noAnswers
    [1, 3]).hearing (.bool true)).blocksAtMost 0 := by
  rw [exported_public, one_heard]
  intro bounded
  exact bounded (.nat 0)

/-- **Control of `repeated_blocks`**: at two rounds and the true claim the protocol has two
blocks; a bound of one block is false. -/
theorem two_round_blocks : ¬ ((repeatedExport.interaction L (decode L.carrier) noAnswers
    [2, 3]).hearing (.bool true)).blocksAtMost 1 := by
  rw [exported_public, two_heard]
  intro bounded
  have first := bounded (.nat 0) (coinOf 0)
  beta_reduce at first
  rw [passed_true] at first
  exact first (.nat 0)

-- At a claim that is no Boolean the protocol rejects after its first block, so at two rounds one
-- block bounds it.
example : ((repeatedExport.interaction L (decode L.carrier) noAnswers [2, 3]).hearing
    five).blocksAtMost 1 := by
  rw [exported_public, refused_heard _ 1 five_notBool]
  intro message
  beta_reduce
  split
  · trivial
  · exact fun _ => trivial

end QuodSchemesTests.RepeatedRound.Loop
