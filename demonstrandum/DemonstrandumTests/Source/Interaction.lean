module

import Demonstrandum.Source.Interaction
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Reach
import DemonstrandumTests.Support.Sources

/-! The interaction of a description and its acceptance, on descriptions written by hand. The
acceptance reads the transcript entry by entry and runs the told checks; it agrees with the
decision that projection gives on accepted transcripts, on a failed check, on the wrong arm of
a branch, on a case out of range, on a malformed transcript, through a call, and on values
that all compute by a call, that a loop carries or reads over, that a branch yields or that a
child outputs, which is the owed statement at these instances; it differs where the naturals
are fewer than the description's. The program of the public verifier, read as a hearing, ends
as the hearing on the source does along paths of a description of the class, and goes on where
the source ends outside it. -/

namespace DemonstrandumTests.Source.Interaction

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources

/-- The interpretation of the tests. -/
abbrev I := interpretation

/-- A Boolean coin type. -/
def boolCoin : CoinTypeOf vocabulary := ⟨.bool, rfl⟩

/-- The decision that projection gives, as a decision; none where there is no decision. -/
def decided (root : ResolvedDescription) (sizes : List Nat) (claim transcript : Val I.carrier) :
    OptionT (OracleComp (Asks I)) (Option (Val I.carrier)) :=
  match root.program? vocabulary .decide with
  | some decision => decidingOf I (meaning I decision sizes [claim, transcript])
  | none => pure none

/-- The acceptance, as a decision. -/
def accepted (root : ResolvedDescription) (sizes : List Nat) (claim transcript : Val I.carrier) :
    OptionT (OracleComp (Asks I)) (Option (Val I.carrier)) :=
  decidingOf I (acceptance I root sizes claim transcript)

/-- The output claim of the descriptions of the tests. -/
abbrev unitValue : Val I.carrier := .tuple []

/-! ## The acceptance against the decision -/

-- The challenge: the told check passes where the second bit equals the coin.
example : decided challengeLinked [] unitValue (.tuple [.bool true, .bool false, .bool false]) =
    pure (some unitValue) := by kernel_rfl
example : accepted challengeLinked [] unitValue (.tuple [.bool true, .bool false, .bool false]) =
    pure (some unitValue) := by kernel_rfl

-- A failed check rejects.
example : decided challengeLinked [] unitValue (.tuple [.bool true, .bool true, .bool false]) =
    failure := by kernel_rfl
example : accepted challengeLinked [] unitValue (.tuple [.bool true, .bool true, .bool false]) =
    failure := by kernel_rfl

-- A transcript with an entry missing has no output.
example : decided challengeLinked [] unitValue (.tuple [.bool true, .bool true]) = pure none := by
  kernel_rfl
example : accepted challengeLinked [] unitValue (.tuple [.bool true, .bool true]) = pure none := by
  kernel_rfl

/-- A transcript of two rounds of `echo`. -/
def twoRounds (said drawn saidAgain drawnAgain : Bool) : Val I.carrier :=
  .tuple [.sequence #[.tuple [.bool said, .bool drawn], .tuple [.bool saidAgain, .bool drawnAgain]]]

-- The rounds: a false claim passes where every drawn bit equals the said one.
example : decided echoLinked [2] (.bool false) (twoRounds true true false false) =
    pure (some unitValue) := by kernel_rfl
example : accepted echoLinked [2] (.bool false) (twoRounds true true false false) =
    pure (some unitValue) := by kernel_rfl
example : decided echoLinked [2] (.bool false) (twoRounds true true false true) = failure := by
  kernel_rfl
example : accepted echoLinked [2] (.bool false) (twoRounds true true false true) = failure := by
  kernel_rfl

-- A true claim passes every round.
example : decided echoLinked [2] (.bool true) (twoRounds true false false true) =
    pure (some unitValue) := by kernel_rfl
example : accepted echoLinked [2] (.bool true) (twoRounds true false false true) =
    pure (some unitValue) := by kernel_rfl

-- A round rejects before a round that is missing is read, in both.
example : decided echoLinked [2] (.bool false)
    (.tuple [.sequence #[.tuple [.bool true, .bool false]]]) = failure := by kernel_rfl
example : accepted echoLinked [2] (.bool false)
    (.tuple [.sequence #[.tuple [.bool true, .bool false]]]) = failure := by kernel_rfl

-- A round that passes, then one missing: no output.
example : decided echoLinked [2] (.bool false)
    (.tuple [.sequence #[.tuple [.bool true, .bool true]]]) = pure none := by kernel_rfl
example : accepted echoLinked [2] (.bool false)
    (.tuple [.sequence #[.tuple [.bool true, .bool true]]]) = pure none := by kernel_rfl

-- A transcript that is no tuple: no output.
example : decided echoLinked [2] (.bool false) (.bool true) = pure none := by kernel_rfl
example : accepted echoLinked [2] (.bool false) (.bool true) = pure none := by kernel_rfl

/-- A transcript of `twoCoins` with the heard variant and the entry of the branch. -/
def twoCoinsHeard (variant arm : Val I.carrier) : Val I.carrier :=
  .tuple [.tuple [], .bool true, .bool false, variant, arm]

-- The arm that the heard variant selects, with the inner arm that its payload selects.
example : decided (alone twoCoins) [] unitValue (twoCoinsHeard (.inject 1 (.bool true))
    (.inject 1 (.tuple [.inject 1 (.tuple [.bool true])]))) = pure (some unitValue) := by
  kernel_rfl
example : accepted (alone twoCoins) [] unitValue (twoCoinsHeard (.inject 1 (.bool true))
    (.inject 1 (.tuple [.inject 1 (.tuple [.bool true])]))) = pure (some unitValue) := by
  kernel_rfl

-- The entry of another arm rejects, outside and inside.
example : decided (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 0 (.tuple []))) = failure := by kernel_rfl
example : accepted (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 0 (.tuple []))) = failure := by kernel_rfl
example : decided (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 1 (.tuple [.inject 0 (.tuple [])]))) =
    failure := by kernel_rfl
example : accepted (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 1 (.tuple [.inject 0 (.tuple [])]))) =
    failure := by kernel_rfl

-- A case beyond the arms: no output.
example : decided (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 2 (.tuple []))) = pure none := by kernel_rfl
example : accepted (alone twoCoins) [] unitValue
    (twoCoinsHeard (.inject 1 (.bool true)) (.inject 2 (.tuple []))) = pure none := by kernel_rfl

-- A branch on the claim.
example : decided (alone onClaim) [] (.bool true) (.tuple [.inject 1 (.tuple [.bool false])]) =
    pure (some unitValue) := by kernel_rfl
example : accepted (alone onClaim) [] (.bool true) (.tuple [.inject 1 (.tuple [.bool false])]) =
    pure (some unitValue) := by kernel_rfl
example : decided (alone onClaim) [] (.bool true) (.tuple [.inject 0 (.tuple [])]) = failure := by
  kernel_rfl
example : accepted (alone onClaim) [] (.bool true) (.tuple [.inject 0 (.tuple [])]) = failure := by
  kernel_rfl

-- Unlike: a call, which is the acceptance of the child on its entry.
example : decided callerLinked [] unitValue (.tuple [.tuple [.tuple [], .bool true]]) =
    pure (some unitValue) := by kernel_rfl
example : accepted callerLinked [] unitValue (.tuple [.tuple [.tuple [], .bool true]]) =
    pure (some unitValue) := by kernel_rfl
example : decided callerLinked [] unitValue (.tuple [.bool true]) = pure none := by kernel_rfl
example : accepted callerLinked [] unitValue (.tuple [.bool true]) = pure none := by kernel_rfl

-- A computation of all roles that stops: neither has an output.
example : decided (alone stopping) [] unitValue (.tuple [.bool true, .bool false]) = pure none := by
  kernel_rfl
example : accepted (alone stopping) [] unitValue (.tuple [.bool true, .bool false]) =
    pure none := by kernel_rfl

/-! ### Values carried, read over, yielded and called -/

-- A value that all compute by a call, which a told check reads.
example : decided sharedCallLinked [] unitValue (.tuple [.bool true, .bool true]) =
    pure (some unitValue) := by kernel_rfl
example : accepted sharedCallLinked [] unitValue (.tuple [.bool true, .bool true]) =
    pure (some unitValue) := by kernel_rfl
example : decided sharedCallLinked [] unitValue (.tuple [.bool true, .bool false]) = failure := by
  kernel_rfl
example : accepted sharedCallLinked [] unitValue (.tuple [.bool true, .bool false]) =
    failure := by kernel_rfl
example : decided sharedCallLinked [] unitValue (.tuple [.bool true]) = pure none := by kernel_rfl
example : accepted sharedCallLinked [] unitValue (.tuple [.bool true]) = pure none := by
  kernel_rfl

-- A loop that carries a public value, read after the loop: only the last round counts.
example : decided carriedLoopLinked [2] unitValue (twoRounds true false true true) =
    pure (some unitValue) := by kernel_rfl
example : accepted carriedLoopLinked [2] unitValue (twoRounds true false true true) =
    pure (some unitValue) := by kernel_rfl
example : decided carriedLoopLinked [2] unitValue (twoRounds true true true false) = failure := by
  kernel_rfl
example : accepted carriedLoopLinked [2] unitValue (twoRounds true true true false) =
    failure := by kernel_rfl
example : decided carriedLoopLinked [2] unitValue
    (.tuple [.sequence #[.tuple [.bool true, .bool true]]]) = pure none := by kernel_rfl
example : accepted carriedLoopLinked [2] unitValue
    (.tuple [.sequence #[.tuple [.bool true, .bool true]]]) = pure none := by kernel_rfl

-- At no round the carried value is its start.
example : decided carriedLoopLinked [0] unitValue (.tuple [.sequence #[]]) =
    pure (some unitValue) := by kernel_rfl
example : accepted carriedLoopLinked [0] unitValue (.tuple [.sequence #[]]) =
    pure (some unitValue) := by kernel_rfl

/-- A transcript of `overLoop` at two rounds: the heard sequence and the rounds' coins. -/
def overRounds (first second drawn drawnAgain : Bool) : Val I.carrier :=
  .tuple [.sequence #[.bool first, .bool second],
    .sequence #[.tuple [.bool drawn], .tuple [.bool drawnAgain]]]

-- A loop over a heard sequence, with a told check on the round's item.
example : decided overLoopLinked [2] unitValue (overRounds true false true false) =
    pure (some unitValue) := by kernel_rfl
example : accepted overLoopLinked [2] unitValue (overRounds true false true false) =
    pure (some unitValue) := by kernel_rfl
example : decided overLoopLinked [2] unitValue (overRounds true false true true) = failure := by
  kernel_rfl
example : accepted overLoopLinked [2] unitValue (overRounds true false true true) =
    failure := by kernel_rfl
example : decided overLoopLinked [2] unitValue (.tuple [.sequence #[.bool true],
    .sequence #[.tuple [.bool true], .tuple [.bool true]]]) = pure none := by kernel_rfl
example : accepted overLoopLinked [2] unitValue (.tuple [.sequence #[.bool true],
    .sequence #[.tuple [.bool true], .tuple [.bool true]]]) = pure none := by kernel_rfl

-- A branch that yields a public value, which a told check reads after it.
example : decided yieldingBranchLinked [] unitValue (.tuple [.bool false, .inject 0 (.tuple [])]) =
    pure (some unitValue) := by kernel_rfl
example : accepted yieldingBranchLinked [] unitValue
    (.tuple [.bool false, .inject 0 (.tuple [])]) = pure (some unitValue) := by kernel_rfl
example : decided yieldingBranchLinked [] unitValue
    (.tuple [.bool true, .inject 1 (.tuple [.bool true])]) = pure (some unitValue) := by
  kernel_rfl
example : accepted yieldingBranchLinked [] unitValue
    (.tuple [.bool true, .inject 1 (.tuple [.bool true])]) = pure (some unitValue) := by
  kernel_rfl
example : decided yieldingBranchLinked [] unitValue
    (.tuple [.bool true, .inject 1 (.tuple [.bool false])]) = failure := by kernel_rfl
example : accepted yieldingBranchLinked [] unitValue
    (.tuple [.bool true, .inject 1 (.tuple [.bool false])]) = failure := by kernel_rfl
example : decided yieldingBranchLinked [] unitValue (.tuple [.bool true, .inject 1 (.tuple [])]) =
    pure none := by kernel_rfl
example : accepted yieldingBranchLinked [] unitValue
    (.tuple [.bool true, .inject 1 (.tuple [])]) = pure none := by kernel_rfl

-- A branch on a natural beyond the arms takes the last.
example : decided (alone naturalBranch) [] unitValue
    (.tuple [.nat 5, .inject 1 (.tuple [.bool true])]) = pure (some unitValue) := by kernel_rfl
example : accepted (alone naturalBranch) [] unitValue
    (.tuple [.nat 5, .inject 1 (.tuple [.bool true])]) = pure (some unitValue) := by kernel_rfl
example : decided (alone naturalBranch) [] unitValue (.tuple [.nat 5, .inject 0 (.tuple [])]) =
    failure := by kernel_rfl
example : accepted (alone naturalBranch) [] unitValue (.tuple [.nat 5, .inject 0 (.tuple [])]) =
    failure := by kernel_rfl
example : decided (alone naturalBranch) [] unitValue (.tuple [.nat 5, .inject 1 (.tuple [])]) =
    pure none := by kernel_rfl
example : accepted (alone naturalBranch) [] unitValue (.tuple [.nat 5, .inject 1 (.tuple [])]) =
    pure none := by kernel_rfl

-- A call of a child at a natural of its own and one of its instance, whose output a told
-- check reads.
example : decided countedCallerLinked [] unitValue
    (.tuple [.tuple [.sequence #[.tuple [.bool true], .tuple [.bool false]]]]) =
    pure (some unitValue) := by kernel_rfl
example : accepted countedCallerLinked [] unitValue
    (.tuple [.tuple [.sequence #[.tuple [.bool true], .tuple [.bool false]]]]) =
    pure (some unitValue) := by kernel_rfl
example : decided countedCallerLinked [] unitValue
    (.tuple [.tuple [.sequence #[.tuple [.bool true]]]]) = pure none := by kernel_rfl
example : accepted countedCallerLinked [] unitValue
    (.tuple [.tuple [.sequence #[.tuple [.bool true]]]]) = pure none := by kernel_rfl

-- The two agree outside the class as well: a step of the verifier's own, and a branch on a
-- value that all compute.
example : decided (alone ownStep) [] unitValue (.tuple [.bool true, .bool false]) =
    pure (some unitValue) := by kernel_rfl
example : accepted (alone ownStep) [] unitValue (.tuple [.bool true, .bool false]) =
    pure (some unitValue) := by kernel_rfl
example : decided (alone computedBranch) [] unitValue (.tuple [.inject 0 (.tuple [])]) =
    failure := by kernel_rfl
example : accepted (alone computedBranch) [] unitValue (.tuple [.inject 0 (.tuple [])]) =
    failure := by kernel_rfl

-- Refused: at fewer naturals than the description has, the decision has no output and the
-- acceptance reads a loop of no round, so the owed statement asks for all the naturals.
example : decided echoLinked [] (.bool false) (.tuple [.sequence #[]]) = pure none := by
  kernel_rfl
example : accepted echoLinked [] (.bool false) (.tuple [.sequence #[]]) =
    pure (some unitValue) := by kernel_rfl

-- The hypotheses of the owed statement hold at the challenge.
example : (challengeLinked.program? vocabulary .decide).isSome = true ∧
    ([] : List Nat).length = naturalsOf challengeLinked := ⟨by decide +kernel, rfl⟩

/-! ## What the acceptance reaches -/

-- The interpreter, and no projection and no typing.
/-- info: [Demonstrandum.Semantics.Spec.Eval] -/
#guard_msgs in
#reached Demonstrandum.Semantics.Spec.Eval Quod.Description.Project Quod.Description.Program
  Quod.Description.Decision Quod.Description.Typing Quod.Description.Check
  from Demonstrandum.Source.acceptance Demonstrandum.Source.interaction

/-! ## Helpers of the acceptance -/

example : entriesOf (I := I) (.tuple [.bool true]) = some [.bool true] := rfl
example : entriesOf (I := I) (.tuple []) = some [] := rfl
example : entriesOf (I := I) (.bool true) = none := rfl

-- The place among the known values: the known ones nearer are counted; one not known faults.
example : heldPosition (I := I) [some (.bool true), none, some (.bool false)] 2 = .ok 1 := rfl
example : heldPosition (I := I) [some (.bool true)] 0 = .ok 0 := rfl
example : heldPosition (I := I) [some (.bool true), none] 1 = .error .fault := rfl
example : heldPosition (I := I) [] 0 = .error .fault := rfl

example : heldValues (I := I) [some (.bool true), none, some (.nat 1)] = [.bool true, .nat 1] :=
  rfl

example : knownAt (I := I) [none, some (.nat 1)] 1 = some (some (.nat 1)) := rfl
example : knownAt (I := I) [none, some (.nat 1)] 0 = none := rfl

-- What a block yields: a public value where it is known, nothing of other holders.
example : yielded (I := I) [some (.nat 1), none] [true, false] [0, 1] =
    some [some (.nat 1), none] := rfl
example : yielded (I := I) [some (.nat 1), none] [true] [1] = none := rfl
example : yielded (I := I) [some (.nat 1)] [true, true] [0] = none := rfl

example : carriedStart (I := I) [some (.nat 1)] [⟨.everyone, .nat, 0⟩, ⟨.roles [0], .nat, 0⟩] =
    some [some (.nat 1), none] := rfl
example : carriedStart (I := I) [none] [⟨.everyone, .nat, 0⟩] = none := rfl

-- The items of a round: of the known sequences and of the loop's own entry.
example : roundItems (I := I) [some (.sequence #[.nat 5, .nat 6]), none] [0, 1]
    (.sequence #[.bool true, .bool false]) 1 = some ([some (.nat 6), none], .bool false) := rfl
example : roundItems (I := I) [] [] (.sequence #[.bool true]) 1 = none := rfl
example : roundItems (I := I) [some (.nat 5)] [0] (.sequence #[.bool true]) 0 = none := rfl

-- Reading an entry: the next one, or a fault where there is none.
example : decidingOf I (readEntry (I := I) (some [.nat 3]) fun entry _ => pure entry) =
    pure (some (.nat 3)) := by kernel_rfl
example : decidingOf I (readEntry (I := I) (some []) fun entry _ => pure entry) = pure none := by
  kernel_rfl
example : decidingOf I (readEntry (I := I) none fun entry _ => pure entry) = pure none := by
  kernel_rfl

/-! ## The interaction -/

-- Its hearing is the source's, with what is heard at names read as a universal value.
example : (interaction I challengeLinked []).hearing () = (publicHearing I (valueReader I)
    challengeLinked [] unitValue).reading (heardValue I) := rfl

-- Its decision accepts a transcript, rejects one with a failed check, and gives no output where
-- the hearing gave no transcript.
example : (interaction I challengeLinked []).decision ()
    (some (.tuple [.bool true, .bool false, .bool false])) = pure (some unitValue) := by
  kernel_rfl
example : (interaction I challengeLinked []).decision ()
    (some (.tuple [.bool true, .bool true, .bool false])) = failure := by kernel_rfl
example : (interaction I challengeLinked []).decision () none = pure none := rfl

-- Where the claim and the witnesses are of data the public verifier has a start, whose claim
-- is of the claim's type.
example : (startAt challengeLinked []).isSome = true := by decide +kernel
example : (startAt (alone onClaim) []).isSome = true := by decide +kernel
example : ∀ start, startAt (alone onClaim) [] = some start → start.claim = .bool :=
  fun _ started => startAt_claim started

/-- A description whose claim is a handle, which is not of data. -/
def handleClaim : Description :=
  described [prover, verifier] (.handle key% "kind" [] []) (.tuple [.bool])
    [.coin 1 .bool, .shared (.compute unit (.tuple []))] [0, 0, 0]

example : (startAt (alone handleClaim) []).isSome = false := by decide +kernel

/-! ## The program of the verifier against the source -/

/-- The program of the public verifier, read as a hearing, at the naturals, the addresses of
the roles, a claim and the witnesses of the verifier's roles. -/
def live (root : ResolvedDescription) (sizes addresses : List Nat) (claim : Val I.carrier)
    (witnesses : List (Val I.carrier)) : Option (SourceHearing I (Val I.carrier)) :=
  (root.program? vocabulary (.live root.source.signature.verifiers)).map fun verifier =>
    liveHearing I (meaning I verifier (sizes ++ addresses) (claim :: witnesses))

/-- The hearing on the source over values. -/
abbrev heard (root : ResolvedDescription) (sizes : List Nat) (claim : Val I.carrier) :
    SourceHearing I (Val I.carrier) :=
  publicHearing I (valueReader I) root sizes claim

/-- What a hearing is after a path, compared at its end: the transcript, a rejection, or more
to hear. -/
def endOf (hearing : Option (SourceHearing I (Val I.carrier))) :
    Option (Option (Option (Val I.carrier))) :=
  hearing.map fun
    | .done transcript => some transcript
    | .reject => some none
    | _ => none

/-- A path of the challenge. -/
def challengePath (first coin second : Bool) :
    Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) :=
  [.heard (.bool first), .coin boolCoin coin, .heard (.bool second)]

-- Along a path of the challenge the program ends with the source's transcript.
example : endOf ((live challengeLinked [] [0, 1] unitValue [unitValue]).bind
    (·.advance (challengePath true false true))) =
    some (some (some (.tuple [.bool true, .bool false, .bool true]))) := by kernel_rfl
example : endOf ((heard challengeLinked [] unitValue).advance (challengePath true false true)) =
    some (some (some (.tuple [.bool true, .bool false, .bool true]))) := by kernel_rfl

-- A message that is no Boolean: both reject or end there, as a cut of the source allows.
example : endOf ((live challengeLinked [] [0, 1] unitValue [unitValue]).bind
    (·.advance [.heard (.nat 1)])) = some (some none) := by kernel_rfl
example : endOf ((heard challengeLinked [] unitValue).advance [.heard (.nat 1)]) =
    some (some none) := by kernel_rfl

-- Unlike: a call ends with the child's transcript as the entry.
example : endOf ((live callerLinked [] [0, 1] unitValue [unitValue]).bind
    (·.advance [.heard (.tuple []), .coin boolCoin true])) =
    some (some (some (.tuple [.tuple [.tuple [], .bool true]]))) := by kernel_rfl
example : endOf ((heard callerLinked [] unitValue).advance
    [.heard (.tuple []), .coin boolCoin true]) =
    some (some (some (.tuple [.tuple [.tuple [], .bool true]]))) := by kernel_rfl

-- The rounds at two rounds, along one path.
example : endOf ((live (alone rounds) [2] [0, 1] unitValue [unitValue]).bind
    (·.advance [.heard (.bool true), .coin boolCoin false, .heard (.bool false),
      .coin boolCoin true])) =
    endOf ((heard (alone rounds) [2] unitValue).advance [.heard (.bool true),
      .coin boolCoin false, .heard (.bool false), .coin boolCoin true]) := by kernel_rfl

-- A loop that carries a value, a loop over a heard sequence, a branch that yields a value and a
-- call at naturals: the program ends with the source's transcript.
example : endOf ((live carriedLoopLinked [2] [0, 1] unitValue [unitValue]).bind
    (·.advance [.heard (.bool true), .coin boolCoin false, .heard (.bool false),
      .coin boolCoin false])) =
    endOf ((heard carriedLoopLinked [2] unitValue).advance [.heard (.bool true),
      .coin boolCoin false, .heard (.bool false), .coin boolCoin false]) := by kernel_rfl
example : endOf ((live overLoopLinked [2] [0, 1] unitValue [unitValue]).bind
    (·.advance [.heard (.sequence #[.bool true, .bool false]), .coin boolCoin true,
      .coin boolCoin false])) =
    some (some (some (overRounds true false true false))) := by kernel_rfl
example : endOf ((heard overLoopLinked [2] unitValue).advance
    [.heard (.sequence #[.bool true, .bool false]), .coin boolCoin true, .coin boolCoin false]) =
    some (some (some (overRounds true false true false))) := by kernel_rfl
example : endOf ((live yieldingBranchLinked [] [0, 1] unitValue [unitValue]).bind
    (·.advance [.coin boolCoin true, .heard (.bool false)])) =
    some (some (some (.tuple [.bool true, .inject 1 (.tuple [.bool false])]))) := by kernel_rfl
example : endOf ((heard yieldingBranchLinked [] unitValue).advance
    [.coin boolCoin true, .heard (.bool false)]) =
    some (some (some (.tuple [.bool true, .inject 1 (.tuple [.bool false])]))) := by kernel_rfl
example : endOf ((live (alone naturalBranch) [] [0, 1] unitValue [unitValue]).bind
    (·.advance [.heard (.nat 5), .coin boolCoin true])) =
    endOf ((heard (alone naturalBranch) [] unitValue).advance
      [.heard (.nat 5), .coin boolCoin true]) := by kernel_rfl
example : endOf ((live countedCallerLinked [] [0, 1] unitValue [unitValue]).bind
    (·.advance [.coin boolCoin true, .coin boolCoin false])) =
    endOf ((heard countedCallerLinked [] unitValue).advance
      [.coin boolCoin true, .coin boolCoin false]) := by kernel_rfl

-- A computation of all roles that stops: the program ends with no result where the source,
-- which passes over the computation, draws a coin; a cut that is not the source.
example : endOf ((live (alone stopping) [] [0, 1] unitValue [unitValue]).bind
    (·.advance [.heard (.bool true)])) = some (some none) := by kernel_rfl
example : ((heard (alone stopping) [] unitValue).advance [.heard (.bool true)]).map
    Hearing.atCoin = some true := by kernel_rfl

-- Refused: outside the class the program goes on where the source ends with no transcript, so
-- it is no cut there.
example : endOf ((live (alone ownStep) [] [0, 1] unitValue [unitValue]).bind
    (·.advance [.heard (.bool true)])) = some none := by kernel_rfl
example : endOf ((heard (alone ownStep) [] unitValue).advance [.heard (.bool true)]) =
    some (some none) := by kernel_rfl

-- The hypotheses of the owed cut hold at the challenge: it is in the class, the program of its
-- verifier projects, the naturals and the addresses are as many as it has, and it has a start.
example : Supported vocabulary challengeLinked ∧
    (challengeLinked.program? vocabulary
      (.live challengeLinked.source.signature.verifiers)).isSome = true ∧
    ([] : List Nat).length = naturalsOf challengeLinked ∧
    [0, 1].length = challengeLinked.source.signature.roles.length ∧
    (startAt challengeLinked []).isSome = true :=
  ⟨by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel⟩

/-! ## Cuts -/

/-- A hearing of the tests that are not of a description. -/
abbrev Small := Hearing Nat Unit (fun _ => Bool) (Option Nat)

example : Cuts (Message := Nat) (CoinType := Unit) (Coin := fun _ => Bool)
    (.hear fun message => if message = 0 then .done (some 1) else .reject)
    (.hear fun message => if message = 0 then .done (some 1) else .done (some 2)) := by
  refine Cuts.hear fun message => ?_
  by_cases zero : message = 0
  · simp only [zero, ↓reduceIte]
    exact Cuts.done _
  · simp only [zero, ↓reduceIte]
    exact Cuts.reject _

example : Cuts (.done none : Small) (.coin () fun _ => .done (some 3)) := Cuts.stop _

example : ¬ Cuts (.done (some 1) : Small) (.done (some 2)) := by
  intro cut
  cases cut

example : ¬ Cuts (.coin () fun _ => .done (some 1) : Small) (.done (some 1)) := by
  intro cut
  cases cut

example : firstPart (carrier := I.carrier) (some (.tuple [.bool true, .nat 0])) =
    some (.bool true) := rfl
example : firstPart (carrier := I.carrier) (some (.tuple [])) = none := rfl
example : firstPart (carrier := I.carrier) none = none := rfl

-- A computation that gives a value goes on, and one that ends is a cut whatever follows.
example : Cuts (liveHearing I (orEnd (.ok unitValue) >>= fun _ => pure (Val.tuple [unitValue])))
    (.done (some unitValue)) :=
  cuts_shared (.ok unitValue) (fun _ => pure (Val.tuple [unitValue])) _ fun _ =>
    show Cuts (.done (some unitValue)) _ from Cuts.done _

example (source : SourceHearing I (Val I.carrier)) :
    Cuts (liveHearing I (orEnd (.error .reject : Except Ending (Val I.carrier)) >>=
      fun _ => exit .stop)) source :=
  cuts_shared (.error .reject) (fun _ => exit .stop) source fun _ =>
    show Cuts (.done none) source from Cuts.stop source

end DemonstrandumTests.Source.Interaction
