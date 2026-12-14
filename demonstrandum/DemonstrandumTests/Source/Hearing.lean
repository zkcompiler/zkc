module

import Demonstrandum.Source.Hearing
import Demonstrandum.Bridge.Transport
import Demonstrandum.Semantics.Types.Size
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Reach
import DemonstrandumTests.Support.Sources

/-! The hearing of a description on its source, on descriptions written by hand. Along a path
the hearing over universal values hears a value at the type of its step and rejects one of
another shape; the hearing over chunks of bytes, from the same walk, rejects a chunk that is
not the whole format of a value of that type. A coin selects what follows, a public branch
follows the arm that a heard value or the claim selects, a loop repeats its rounds at the
evaluated bound (counted at two rounds, and in closed form at every number of rounds), and a
call joins the child's hearing in. Steps that the verifier cannot hear end the hearing with no
transcript. -/

namespace DemonstrandumTests.Source.Hearing

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources

/-- The interpretation of the tests. -/
abbrev I := interpretation

/-- The hearing of the public verifier of a linked description over universal values. -/
abbrev heard (root : ResolvedDescription) (sizes : List Nat) (claim : Val I.carrier) :
    SourceHearing I (Val I.carrier) :=
  publicHearing I (valueReader I) root sizes claim

/-- The hearing of the public verifier over chunks of bytes, at profile zero. -/
abbrev heardInChunks (root : ResolvedDescription) (sizes : List Nat) (claim : Val I.carrier) :
    SourceHearing I (List UInt8) :=
  publicHearing I (chunkReader I 0) root sizes claim

/-- A Boolean coin type. -/
def boolCoin : CoinTypeOf vocabulary := ⟨.bool, rfl⟩

/-- A coin said at the Boolean type, on a path of either hearing. -/
def bit {Message : Type} (value : Bool) : Path.Step Message (CoinTypeOf vocabulary) (CoinOf I) :=
  .coin boolCoin value

/-- A heard message. -/
def said {Message : Type} (message : Message) :
    Path.Step Message (CoinTypeOf vocabulary) (CoinOf I) :=
  .heard message

/-! ## One challenge between two messages -/

-- The challenge hears a bit, draws one and hears a bit; the told check is passed over.
example : (heard challengeLinked [] (.tuple [])).advance
    [said (.bool true), bit false, said (.bool false)] =
    some (.done (some (.tuple [.bool true, .bool false, .bool false]))) := by kernel_rfl

-- A message that is not a Boolean is rejected where a Boolean is heard.
example : (heard challengeLinked [] (.tuple [])).advance [said (.nat 1)] = some .reject := by
  kernel_rfl

-- A coin of another type than the step's is no step of the hearing.
example : (heard challengeLinked [] (.tuple [])).advance
    [said (.bool true), .coin ⟨.bounded 2, rfl⟩ (0 : Fin 2)] = none := by kernel_rfl

-- The same walk over chunks: a chunk that is the whole format of a Boolean is heard.
example : (heardInChunks challengeLinked [] (.tuple [])).advance
    [said [1], bit true, said [0]] =
    some (.done (some (.tuple [.bool true, .bool true, .bool false]))) := by kernel_rfl

-- A chunk that is no Boolean, and a chunk with a byte left after one, are rejected.
example : (heardInChunks challengeLinked [] (.tuple [])).advance [said [2]] = some .reject := by
  kernel_rfl

example : (heardInChunks challengeLinked [] (.tuple [])).advance
    [said [1], bit true, said [1, 0]] = some .reject := by kernel_rfl

/-! ## A coin selects zero or one message -/

example : (heard (alone branches) [] (.tuple [])).advance [bit false] =
    some (.done (some (.tuple [.bool false, .inject 0 (.tuple [])]))) := by kernel_rfl

example : (heard (alone branches) [] (.tuple [])).advance [bit true, said (.tuple [])] =
    some (.done (some (.tuple [.bool true, .inject 1 (.tuple [.tuple []])]))) := by kernel_rfl

example : (heard (alone branches) [] (.tuple [])).advance [bit true, said (.bool true)] =
    some .reject := by kernel_rfl

/-! ## Two coins, then a heard variant that selects a third -/

-- Two adjacent coins are drawn one after the other; the heard variant selects the second arm,
-- whose payload selects the arm with the third coin.
example : (heard (alone twoCoins) [] (.tuple [])).advance
    [said (.tuple []), bit true, bit false, said (.inject 1 (.bool true)), bit true] =
    some (.done (some (.tuple [.tuple [], .bool true, .bool false, .inject 1 (.bool true),
      .inject 1 (.tuple [.inject 1 (.tuple [.bool true])])]))) := by kernel_rfl

-- The first case selects the empty arm: no third coin.
example : (heard (alone twoCoins) [] (.tuple [])).advance
    [said (.tuple []), bit true, bit false, said (.inject 0 (.tuple []))] =
    some (.done (some (.tuple [.tuple [], .bool true, .bool false, .inject 0 (.tuple []),
      .inject 0 (.tuple [])]))) := by kernel_rfl

-- A case that the variant does not have is rejected where it is heard.
example : (heard (alone twoCoins) [] (.tuple [])).advance
    [said (.tuple []), bit true, bit false, said (.inject 2 (.tuple []))] = some .reject := by
  kernel_rfl

/-! ## A branch on the claim -/

example : (heard (alone onClaim) [] (.bool false)).advance [] =
    some (.done (some (.tuple [.inject 0 (.tuple [])]))) := by kernel_rfl

example : (heard (alone onClaim) [] (.bool true)).advance [bit true] =
    some (.done (some (.tuple [.inject 1 (.tuple [.bool true])]))) := by kernel_rfl

-- A claim of no Boolean selects no arm: the hearing is outside the class there.
example : (heard (alone onClaim) [] (.nat 0)).advance [] = some (.done none) := by kernel_rfl

/-! ## Two roles of the verifier, and a call -/

example : (heard (alone twoVerifiers) [] (.tuple [])).advance
    [said (.tuple []), bit true, bit false] =
    some (.done (some (.tuple [.tuple [], .bool true, .bool false]))) := by kernel_rfl

-- The call is the child's hearing joined in: its transcript is one entry of the caller's.
example : (heard callerLinked [] (.tuple [])).advance [said (.tuple []), bit true] =
    some (.done (some (.tuple [.tuple [.tuple [], .bool true]]))) := by kernel_rfl

-- The same call with no child linked is outside the class.
example : (heard (alone caller) [] (.tuple [])).advance [] = some (.done none) := by kernel_rfl

/-! ## Outside the class -/

-- A step of the verifier's own ends the hearing with no transcript where it stands.
example : (heard (alone ownStep) [] (.tuple [])).advance [said (.bool true)] =
    some (.done none) := by kernel_rfl

-- A branch on a value that all compute and the verifier does not hear.
example : (heard (alone computedBranch) [] (.tuple [])).advance [] = some (.done none) := by
  kernel_rfl

-- A coin type that is bounded by zero at these naturals is no coin type.
example : (heard (alone (coinOf 1 (.bounded (.parameter 0)))) [0] (.tuple [])).advance
    [said (.bool true)] = some (.done none) := by kernel_rfl

example : ((heard (alone (coinOf 1 (.bounded (.parameter 0)))) [3] (.tuple [])).advance
    [said (.bool true)]).map Hearing.atCoin = some true := by kernel_rfl

/-! ## An oracle message -/

/-- The prover sends an oracle message of a kind; the description is not typed, since the
vocabulary declares no kind, and the hearing does not read its type. -/
def oracle : Description :=
  described [prover, verifier] unit (.tuple [.handle key% "kind" [] []])
    [.sendOracle 0 key% "kind" ⟨[], []⟩ 2, .shared (.compute unit (.tuple []))] [0, 0, 0]

-- Over universal values the handle is heard at its label.
example : (heard (alone oracle) [] (.tuple [])).advance [said (.handle key% "kind" [] [] 4)] =
    some (.done (some (.tuple [.handle key% "kind" [] [] 4]))) := by kernel_rfl

-- A handle has no format, so over chunks every chunk is rejected there.
example : (heardInChunks (alone oracle) [] (.tuple [])).advance [said []] = some .reject := by
  kernel_rfl

/-! ## The readers -/

-- Over values, a value is read at its type and no other.
example : valueReader I .bool (.bool true) = some true := rfl
example : valueReader I (.tuple []) (.tuple []) = some () := rfl
example : valueReader I .bool (.nat 1) = none := rfl

-- Over chunks, the exact read: the whole chunk is the format of one value of the type.
example : chunkReader I 0 .bool [1] = some true := by kernel_rfl
example : chunkReader I 0 .bool [0] = some false := by kernel_rfl
example : chunkReader I 0 .bool [2] = none := by kernel_rfl
example : chunkReader I 0 .bool [1, 0] = none := by kernel_rfl
example : chunkReader I 0 .bool [] = none := by kernel_rfl

/-! ## The parts of the walk -/

-- The arm that a subject selects, and what it binds.
example : selectArm (I := I) .boolean (.bool true) 2 = some (1, []) := rfl
example : selectArm (I := I) .natural (.nat 7) 3 = some (2, []) := rfl
example : selectArm (I := I) .variant (.inject 1 (.nat 4)) 2 = some (1, [some (.nat 4)]) := rfl
example : selectArm (I := I) .boolean (.nat 0) 2 = none := rfl

-- The items of the known sequences at a round.
example : knownItems (I := I) [some (.sequence #[.nat 5, .nat 6]), none] [0, 1] 1 =
    [some (.nat 6), none] := rfl
example : knownItems (I := I) [some (.sequence #[.nat 5])] [0] 1 = [none] := rfl
example : knownItems (I := I) [some (.nat 5)] [0] 0 = [none] := rfl

-- The rounds of a loop: each round at its number of rounds done, in order.
example : roundsFrom 3 (fun done (state : List Nat) more => more (done :: state)) id 3 [] =
    [2, 1, 0] := rfl
example : roundsFrom 3 (fun done (state : List Nat) more => more (done :: state)) id 1 [] =
    [2] := rfl
example : roundsFrom 3 (fun _ (state : List Nat) _ => state) id 3 [9] = [9] := rfl

-- The naturals of a linked description, the roles of its verifier and the type of its claim.
example : naturalsOf (alone rounds) = 1 := rfl
example : naturalsOf (.mk rounds 2 [] [] [] [] []) = 3 := rfl
example : naturalsOf challengeLinked = 0 := rfl
example : verifiersOf (alone twoVerifiers) 2 = true := rfl
example : verifiersOf (alone twoVerifiers) 0 = false := rfl
example : claimType (alone onClaim) [] = .bool := rfl
example : claimType challengeLinked [] = .tuple [] := rfl

/-! ## What the walk reaches -/

-- Neither the interpreter, nor projection, nor typing, at either reader.
/-- info: [] -/
#guard_msgs in
#reached Demonstrandum.Semantics.Spec.Eval Quod.Description.Project Quod.Description.Program
  Quod.Description.Decision Quod.Description.Typing Quod.Description.Check
  from Demonstrandum.Source.hearing Demonstrandum.Source.publicHearing
    Demonstrandum.Source.valueReader Demonstrandum.chunkReader

-- A control: the reading of a program as a hearing reaches the interpreter's module.
/-- info: [Demonstrandum.Semantics.Spec.Eval] -/
#guard_msgs in
#reached Demonstrandum.Semantics.Spec.Eval from Demonstrandum.interactionOf

/-! ## A loop at two rounds -/

/-- The ends of a hearing over universal values, as many steps deep as the fuel, where a heard
value is a Boolean or the natural zero and a Boolean coin is either bit: the transcripts, the
rejections, and the ends with no transcript. -/
def ends : Nat → SourceHearing I (Val I.carrier) → Nat × Nat × Nat
  | 0, _ => (0, 0, 0)
  | _ + 1, .done (some _) => (1, 0, 0)
  | _ + 1, .done none => (0, 0, 1)
  | _ + 1, .reject => (0, 1, 0)
  | fuel + 1, .hear next =>
    let first := ends fuel (next (.bool false))
    let second := ends fuel (next (.bool true))
    let third := ends fuel (next (.nat 0))
    (first.1 + second.1 + third.1, first.2.1 + second.2.1 + third.2.1,
      first.2.2 + second.2.2 + third.2.2)
  | fuel + 1, .coin ⟨.bool, _⟩ next =>
    let first := ends fuel (next false)
    let second := ends fuel (next true)
    (first.1 + second.1, first.2.1 + second.2.1, first.2.2 + second.2.2)
  | _ + 1, .coin _ _ => (0, 0, 0)

-- At two rounds: sixteen transcripts of two bits said and two drawn, five rejections of the
-- natural where a bit is heard, and no end outside the class.
example : ends 6 (heard (alone rounds) [2] (.tuple [])) = (16, 5, 0) := by decide +kernel

-- At no round the hearing ends at once with the empty sequence.
example : heard (alone rounds) [0] (.tuple []) = .done (some (.tuple [.sequence #[]])) := by
  kernel_rfl

-- A refused description has ends outside the class.
example : ends 4 (heard (alone ownStep) [] (.tuple [])) = (0, 1, 2) := by decide +kernel

/-! ## Values carried, read over, yielded and called -/

/-- The ends of a hearing over universal values, as many steps deep as the fuel, where a heard
value is one of `messages` and a Boolean coin is either bit: the transcripts, the rejections,
and the ends with no transcript. -/
def endsAmong (messages : List (Val I.carrier)) :
    Nat → SourceHearing I (Val I.carrier) → Nat × Nat × Nat
  | 0, _ => (0, 0, 0)
  | _ + 1, .done (some _) => (1, 0, 0)
  | _ + 1, .done none => (0, 0, 1)
  | _ + 1, .reject => (0, 1, 0)
  | fuel + 1, .hear next =>
    messages.foldl (fun (found : Nat × Nat × Nat) message =>
      let more := endsAmong messages fuel (next message)
      (found.1 + more.1, found.2.1 + more.2.1, found.2.2 + more.2.2)) (0, 0, 0)
  | fuel + 1, .coin ⟨.bool, _⟩ next =>
    let first := endsAmong messages fuel (next false)
    let second := endsAmong messages fuel (next true)
    (first.1 + second.1, first.2.1 + second.2.1, first.2.2 + second.2.2)
  | _ + 1, .coin _ _ => (0, 0, 0)

/-- Four messages: the two Booleans, a natural and a sequence of two Booleans. -/
def fourMessages : List (Val I.carrier) :=
  [.bool false, .bool true, .nat 5, .sequence #[.bool true, .bool false]]

-- None of these ends outside the class: a value that all compute by a call, a loop that
-- carries one, a loop over a heard sequence, a branch that yields a value, a branch on a said
-- natural, and a call of a child with a natural of its own and one of its instance.
example : endsAmong fourMessages 10 (heard sharedCallLinked [] (.tuple [])) = (4, 2, 0) := by
  decide +kernel
example : endsAmong fourMessages 10 (heard carriedLoopLinked [2] (.tuple [])) = (16, 10, 0) := by
  decide +kernel
example : endsAmong fourMessages 10 (heard overLoopLinked [2] (.tuple [])) = (4, 3, 0) := by
  decide +kernel
example : endsAmong fourMessages 10 (heard yieldingBranchLinked [] (.tuple [])) = (3, 2, 0) := by
  decide +kernel
example : endsAmong fourMessages 10 (heard (alone naturalBranch) [] (.tuple [])) = (2, 3, 0) := by
  decide +kernel
example : endsAmong fourMessages 10 (heard countedCallerLinked [] (.tuple [])) = (4, 0, 0) := by
  decide +kernel

-- The loop over a heard sequence: the sequence, then one coin a round, in one entry a round.
example : (heard overLoopLinked [2] (.tuple [])).advance
    [said (.sequence #[.bool true, .bool false]), bit true, bit false] =
    some (.done (some (.tuple [.sequence #[.bool true, .bool false],
      .sequence #[.tuple [.bool true], .tuple [.bool false]]]))) := by kernel_rfl

-- A sequence of another length than the rounds is no value of the heard type.
example : (heard overLoopLinked [2] (.tuple [])).advance [said (.sequence #[.bool true])] =
    some .reject := by kernel_rfl

-- The child is heard at its own natural, two rounds, from the caller's literal.
example : (heard countedCallerLinked [] (.tuple [])).advance [bit true, bit false] =
    some (.done (some
      (.tuple [.tuple [.sequence #[.tuple [.bool true], .tuple [.bool false]]]]))) := by
  kernel_rfl

/-! ## The rounds at every number of rounds, in closed form -/

/-- The hearing of the tests over universal values. -/
abbrev H := SourceHearing I (Val I.carrier)

/-- One round: a bit heard, a bit drawn, and the round's entry. -/
def oneRound (item : Val I.carrier → H) : H :=
  .hear fun message =>
    match message with
    | .bool said => .coin boolCoin fun (drawn : Bool) => item (.tuple [.bool said, .bool drawn])
    | _ => .reject

/-- `left` rounds after the entries `items`. -/
def remaining (after : Array (Val I.carrier) → H) : Nat → Array (Val I.carrier) → H
  | 0, items => after items
  | left + 1, items => oneRound fun item => remaining after left (items.push item)

/-- The end after the rounds: the transcript of the sequence of their entries. -/
def final (items : Array (Val I.carrier)) : H := .done (some (.tuple [.sequence items]))

theorem roundsFrom_eq (count : Nat)
    (round : Nat → Array (Val I.carrier) → (Array (Val I.carrier) → H) → H)
    (after : Array (Val I.carrier) → H)
    (same : ∀ done items more,
      round done items more = oneRound fun item => more (items.push item)) :
    ∀ left items, roundsFrom count round after left items = remaining after left items
  | 0, _ => rfl
  | left + 1, items => by
    simp only [roundsFrom, remaining, same]
    congr 1
    funext item
    exact roundsFrom_eq count round after same left (items.push item)

/-- The hearing of `echo` at every number of rounds and every claim: the told check of each
round is passed over. -/
theorem echo_hearing (rounds : Nat) (claim : Bool) :
    heard echoLinked [rounds] (.bool claim) = remaining final rounds #[] := by
  have count : Size.eval [rounds] [] (.parameter 0) = rounds := by simp [Size.eval_parameter]
  simp only [heard, publicHearing]
  simp only [echoLinked, hearing, echo, described, Step.hears, Step.hear, List.drop_zero,
    List.take_zero, count]
  refine (roundsFrom_eq rounds _ _ ?_ rounds #[]).trans ?_
  · intro done items more
    simp only [HearingPlace.ground, Ty.eval, heardAt, valueReader, oneRound, drawnAt]
    exact congrArg Hearing.hear (funext fun message => by cases message <;> rfl)
  · rfl

/-- No path of `echo` hears more values than there are rounds. -/
theorem remaining_heardAtMost (after : Array (Val I.carrier) → H)
    (done : ∀ items, (after items).heardAtMost 0) :
    ∀ left items, (remaining after left items).heardAtMost left
  | 0, items => done items
  | left + 1, items => by
    intro message
    cases message <;> first | trivial | exact fun _ => remaining_heardAtMost after done left _

example (rounds : Nat) (claim : Bool) :
    (heard echoLinked [rounds] (.bool claim)).heardAtMost rounds := by
  rw [echo_hearing]
  exact remaining_heardAtMost final (fun _ => trivial) rounds #[]

end DemonstrandumTests.Source.Hearing
