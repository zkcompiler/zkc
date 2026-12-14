module

import Demonstrandum.Source.Ties
import Demonstrandum.Bridge.Transport
import Quod.Description.Demand
import DemonstrandumTests.Support.Sources
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Reach

/-!
The hearing of a description as the fold of its hearer, on descriptions written by hand. The
hearing of the one-challenge description, read from its hearer's code, is the fold of its
hearer, with no hole: the code is generated from the layout, the view of the verifier and its
erasure, and the equation is proved against the interpreter by the steps of the tie.

Along a path the hearing over universal values hears a value at the type of its step and rejects
one of another shape; the hearing over chunks of bytes rejects a chunk that is not the whole
format of a value of that type. A coin selects what follows, a public branch follows the arm that
a heard value or the claim selects, a loop repeats its rounds at the evaluated bound, and a call
joins the child's hearing in. A description with no hearer, and an end inside a hearer, reject:
the hearing is strict.
-/

namespace DemonstrandumTests.Hears

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources

abbrev I := interpretation

/-- The erasure of the verifier's view of the one challenge: a bit heard, a coin drawn and a
bit heard. -/
def challengeHears : List Hears := [.hear .bool, .draw .bool, .hear .bool]

theorem challenge_hearer : challenge.hearer = .ok challengeHears := by
  kernel_rfl

/-- The hearer's code of the one challenge, as the fold gives it. -/
def challengeBody : Body :=
  .mk [.op .bool Core.receive.key ⟨[], [.bool]⟩ [], .op .bool Core.coin.key ⟨[], [.bool]⟩ [],
    .op .bool Core.receive.key ⟨[], [.bool]⟩ [],
    .compute (.tuple [.bool, .bool, .bool]) (.tuple [2, 1, 0])] 0

theorem challenge_code :
    Hears.code challenge.slots.length true challengeHears = .ok (challengeBody, #[]) := by
  rfl

/-- The hearer's program: the description's header, the hearer's signature and the body. -/
def challengeHearer : Resolved :=
  .mk { challenge.toHeader with
      signature := challenge.signature.hearer true
      body := challengeBody } 0 [] [] [(.mk equal 0 [] [] [] [], [])] []

/-- **The one challenge's hearing is the hearing of its hearer's code**, at every reader of
messages and every claim. -/
theorem challenge_hearing_code {Message : Type} (read : Reader I Message)
    (claim : Val I.carrier) :
    hearingOfBy I read (meaning I challengeHearer [] [claim]) =
      Hears.hearing ⟨read, [], [], []⟩ challengeHears (some claim) := by
  let place : Place I Message := ⟨read, [], [], []⟩
  let environment : Environment I :=
    ⟨[], meanings I [] [(.mk equal 0 [] [] [] [], [])], packageMeanings I [] []⟩
  change hearingOfBy I place.read
      (evalStatements I environment place.naturals
        [.op .bool Core.receive.key ⟨[], [.bool]⟩ [], .op .bool Core.coin.key ⟨[], [.bool]⟩ [],
          .op .bool Core.receive.key ⟨[], [.bool]⟩ [],
          .compute (.tuple [.bool, .bool, .bool]) (.tuple [2, 1, 0])] 0 [] [claim]) = _
  have folded : Hears.hearing place challengeHears (some claim) =
      (heardAt place [] Core.receive.key ⟨[], [.bool]⟩).bind fun first =>
        (heardAt place [] Core.coin.key ⟨[], [.bool]⟩).bind fun coin =>
          (heardAt place [] Core.receive.key ⟨[], [.bool]⟩).bind fun second =>
            .done (.tuple [first, coin, second]) := by
    simp only [Hears.hearing, challengeHears, Hears.hearings, Hears.hearingOne,
      Hearing.map_eq_bind, Hearing.bind_assoc]
    rfl
  rw [folded, evalStatements_cons, evalStatement_op,
    hearing_node place environment [] [claim] _ _ rfl]
  congr 1
  funext first
  rw [evalStatements_cons, evalStatement_op, hearing_node place environment [] _ _ _ rfl]
  congr 1
  funext coin
  rw [evalStatements_cons, evalStatement_op, hearing_node place environment [] _ _ _ rfl]
  congr 1


/-! ## The owed statement at the one challenge -/

-- Projection gives the hearer above, and the hearing of the linked description is the fold of
-- its hearer at the place of no naturals, no family and no child.
theorem challenge_projected :
    challengeLinked.program? vocabulary (.hear true) = some challengeHearer := by kernel_rfl

theorem challenge_public {Message : Type} (read : Reader I Message) (claim : Val I.carrier) :
    publicHearing I read challengeLinked [] claim =
      Hears.hearing ⟨read, [], [], []⟩ challengeHears (some claim) := by
  simp only [publicHearing, challengeLinked, linkedHearing, challenge_hearer]
  rfl

/-- **The owed tie at the one challenge, with no hole**: the conclusion of `hearing_code`, at
every reader and every claim, for the hearer that projection gives. -/
theorem challenge_tie {Message : Type} (read : Reader I Message) {hearer : Resolved}
    (projected : challengeLinked.program? vocabulary (.hear true) = some hearer)
    (claim : El I.carrier (claimType challengeLinked [])) :
    hearingOfBy I read (meaning I hearer [] [encode I.carrier _ claim]) =
      publicHearing I read challengeLinked [] (encode I.carrier _ claim) := by
  rw [challenge_projected, Option.some.injEq] at projected
  subst projected
  rw [challenge_hearing_code, challenge_public]

-- The owed statement applies at the challenge: the challenge is in the class, projection gives
-- its hearer, and it has no naturals. Its conclusion is `challenge_tie`, proved above.
example {Message : Type} (read : Reader I Message)
    (claim : El I.carrier (claimType challengeLinked [])) :
    hearingOfBy I read (meaning I challengeHearer [] [encode I.carrier _ claim]) =
      publicHearing I read challengeLinked [] (encode I.carrier _ claim) :=
  hearing_code (I := I) read (by decide +kernel) challenge_projected rfl claim

-- A control: at more naturals than the description has, the hearer's code faults at once and
-- the fold reads the naturals it has, so the owed statement asks for exactly the naturals.
example : hearingOfBy I (decode I.carrier) (meaning I challengeHearer [5] [.tuple []]) =
    .reject := by kernel_rfl
example : (publicHearing I (decode I.carrier) challengeLinked [5] (.tuple [])).advance
    [.heard (.bool true), .coin ⟨.bool, rfl⟩ false, .heard (.bool false)] =
    some (.done (.tuple [.bool true, .bool false, .bool false])) := by kernel_rfl

/-! ## The hearing of a linked description -/

/-- The hearing of the public verifier of a linked description over universal values. -/
abbrev heard (root : ResolvedDescription) (sizes : List Nat) (claim : Val I.carrier) :
    Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  publicHearing I (decode I.carrier) root sizes claim

/-- The hearing of the public verifier over chunks of bytes, at profile zero. -/
abbrev heardInChunks (root : ResolvedDescription) (sizes : List Nat) (claim : Val I.carrier) :
    Hearing (List UInt8) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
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

/-! ### One challenge between two messages -/

-- The challenge hears a bit, draws one and hears a bit; the told check is not the hearer's.
example : (heard challengeLinked [] (.tuple [])).advance
    [said (.bool true), bit false, said (.bool false)] =
    some (.done (.tuple [.bool true, .bool false, .bool false])) := by kernel_rfl

-- A message that is not a Boolean is rejected where a Boolean is heard.
example : (heard challengeLinked [] (.tuple [])).advance [said (.nat 1)] = some .reject := by
  kernel_rfl

-- A coin of another type than the step's is no step of the hearing.
example : (heard challengeLinked [] (.tuple [])).advance
    [said (.bool true), .coin ⟨.bounded 2, rfl⟩ (0 : Fin 2)] = none := by kernel_rfl

-- The same walk over chunks: a chunk that is the whole format of a Boolean is heard.
example : (heardInChunks challengeLinked [] (.tuple [])).advance
    [said [1], bit true, said [0]] =
    some (.done (.tuple [.bool true, .bool true, .bool false])) := by kernel_rfl

-- A chunk that is no Boolean, and a chunk with a byte left after one, are rejected.
example : (heardInChunks challengeLinked [] (.tuple [])).advance [said [2]] = some .reject := by
  kernel_rfl

example : (heardInChunks challengeLinked [] (.tuple [])).advance
    [said [1], bit true, said [1, 0]] = some .reject := by kernel_rfl

/-! ### Coins and branches -/

example : (heard (alone branches) [] (.tuple [])).advance [bit false] =
    some (.done (.tuple [.bool false, .inject 0 (.tuple [])])) := by kernel_rfl

example : (heard (alone branches) [] (.tuple [])).advance [bit true, said (.tuple [])] =
    some (.done (.tuple [.bool true, .inject 1 (.tuple [.tuple []])])) := by kernel_rfl

example : (heard (alone branches) [] (.tuple [])).advance [bit true, said (.bool true)] =
    some .reject := by kernel_rfl

-- Two adjacent coins are drawn one after the other; the heard variant selects the second arm,
-- whose payload selects the arm with the third coin.
example : (heard (alone twoCoins) [] (.tuple [])).advance
    [said (.tuple []), bit true, bit false, said (.inject 1 (.bool true)), bit true] =
    some (.done (.tuple [.tuple [], .bool true, .bool false, .inject 1 (.bool true),
      .inject 1 (.tuple [.inject 1 (.tuple [.bool true])])])) := by kernel_rfl

-- The first case selects the empty arm: no third coin.
example : (heard (alone twoCoins) [] (.tuple [])).advance
    [said (.tuple []), bit true, bit false, said (.inject 0 (.tuple []))] =
    some (.done (.tuple [.tuple [], .bool true, .bool false, .inject 0 (.tuple []),
      .inject 0 (.tuple [])])) := by kernel_rfl

-- A case that the variant does not have is rejected where it is heard.
example : (heard (alone twoCoins) [] (.tuple [])).advance
    [said (.tuple []), bit true, bit false, said (.inject 2 (.tuple []))] = some .reject := by
  kernel_rfl

-- A branch on the claim.
example : (heard (alone onClaim) [] (.bool false)).advance [] =
    some (.done (.tuple [.inject 0 (.tuple [])])) := by kernel_rfl

example : (heard (alone onClaim) [] (.bool true)).advance [bit true] =
    some (.done (.tuple [.inject 1 (.tuple [.bool true])])) := by kernel_rfl

-- A claim of no Boolean selects no arm: the hearing rejects.
example : heard (alone onClaim) [] (.nat 0) = .reject := by kernel_rfl

/-! ### Two roles of the verifier, and a call -/

example : (heard (alone twoVerifiers) [] (.tuple [])).advance
    [said (.tuple []), bit true, bit false] =
    some (.done (.tuple [.tuple [], .bool true, .bool false])) := by kernel_rfl

-- The call is the child's hearing joined in: its transcript is one entry of the caller's.
example : (heard callerLinked [] (.tuple [])).advance [said (.tuple []), bit true] =
    some (.done (.tuple [.tuple [.tuple [], .bool true]])) := by kernel_rfl

-- The same call with no child linked rejects where the call stands.
example : heard (alone caller) [] (.tuple []) = .reject := by kernel_rfl

/-! ### No hearer -/

-- A step of the verifier's own: the view does not erase, and the hearing rejects at once.
example : heard (alone ownStep) [] (.tuple []) = .reject := by kernel_rfl

-- A branch on a value that all compute and the verifier does not hear.
example : heard (alone computedBranch) [] (.tuple []) = .reject := by kernel_rfl

-- A coin type bounded by a natural is refused by typing, which admits a coin type only where it
-- is positive by form: no hearer, at any naturals.
example : heard (alone (coinOf 1 (.bounded (.parameter 0)))) [3] (.tuple []) = .reject := by
  kernel_rfl

/-! ### The readers and the parts of the fold -/

-- Over values, a value is read at its type and no other.
example : decode I.carrier .bool (.bool true) = some true := rfl
example : decode I.carrier (.tuple []) (.tuple []) = some () := rfl
example : decode I.carrier .bool (.nat 1) = none := rfl

-- Over chunks, the exact read: the whole chunk is the format of one value of the type.
example : chunkReader I 0 .bool [1] = some true := by kernel_rfl
example : chunkReader I 0 .bool [0] = some false := by kernel_rfl
example : chunkReader I 0 .bool [2] = none := by kernel_rfl
example : chunkReader I 0 .bool [1, 0] = none := by kernel_rfl
example : chunkReader I 0 .bool [] = none := by kernel_rfl

-- The arm that a subject selects, and what it binds, as the interpreter's branch selects it.
example : selected (carrier := I.carrier) .boolean (some (.bool true)) 2 [] = some (1, []) := rfl
example : selected (carrier := I.carrier) .natural (some (.nat 7)) 3 [] = some (2, []) := rfl
example : selected (carrier := I.carrier) .variant (some (.inject 1 (.nat 4))) 2 [] =
    some (1, [.nat 4]) := rfl
example : selected (carrier := I.carrier) .boolean (some (.nat 0)) 2 [] = none := rfl

-- The naturals of a linked description and the type of its claim.
example : naturalsOf (alone rounds) = 1 := rfl
example : naturalsOf (.mk rounds 2 [] [] [] [] []) = 3 := rfl
example : naturalsOf challengeLinked = 0 := rfl
example : claimType (alone onClaim) [] = .bool := rfl
example : claimType challengeLinked [] = .tuple [] := rfl

-- The calls of a hearer, each with whether it gives the child its claim.
example : (callerLinked.source.hearer.map Hears.calls) = .ok [(0, true)] := by kernel_rfl
example : Hears.claimedAt [(0, true), (1, false)] 0 = true := rfl
example : Hears.claimedAt [(0, true), (1, false)] 1 = false := rfl
example : Hears.claimedAt [(0, true), (0, false)] 0 = false := rfl

/-! ### What the fold reaches -/

-- The fold reads typing, which decides whether there is a hearer, and the interpreter's
-- constructor of a node, so a heard value is the interpreter's own; it reaches no generated
-- code and no projection.
/-- info: [] -/
#guard_msgs in
#reached Quod.Description.Project Quod.Description.Code
  from Demonstrandum.Source.publicHearing Demonstrandum.chunkReader

-- A control: the reading of the hearer's code reaches projection and its code.
/-- info: [Quod.Description.Project, Quod.Description.Code] -/
#guard_msgs in
#reached Quod.Description.Project Quod.Description.Code
  from Quod.Datum.ResolvedDescription.program?

/-! ### Every end at two rounds -/

/-- The ends of a hearing over universal values, as many steps deep as the fuel, where a heard
value is one of `messages` and a Boolean coin is either bit: the transcripts and the
rejections. -/
def endsAmong (messages : List (Val I.carrier)) :
    Nat → Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) → Nat × Nat
  | 0, _ => (0, 0)
  | _ + 1, .done _ => (1, 0)
  | _ + 1, .reject => (0, 1)
  | fuel + 1, .hear next =>
    messages.foldl (fun (found : Nat × Nat) message =>
      let more := endsAmong messages fuel (next message)
      (found.1 + more.1, found.2 + more.2)) (0, 0)
  | fuel + 1, .coin ⟨.bool, _⟩ next =>
    let first := endsAmong messages fuel (next false)
    let second := endsAmong messages fuel (next true)
    (first.1 + second.1, first.2 + second.2)
  | _ + 1, .coin _ _ => (0, 0)

/-- The two Booleans and the natural zero. -/
def threeMessages : List (Val I.carrier) := [.bool false, .bool true, .nat 0]

/-- Four messages: the two Booleans, a natural and a sequence of two Booleans. -/
def fourMessages : List (Val I.carrier) :=
  [.bool false, .bool true, .nat 5, .sequence #[.bool true, .bool false]]

-- At two rounds: sixteen transcripts of two bits said and two drawn, and five rejections of the
-- natural where a bit is heard.
example : endsAmong threeMessages 6 (heard (alone rounds) [2] (.tuple [])) = (16, 5) := by
  decide +kernel

-- At no round the hearing ends at once with the empty sequence.
example : heard (alone rounds) [0] (.tuple []) = .done (.tuple [.sequence #[]]) := by
  kernel_rfl

-- A value that all compute by a call, a loop that carries one, a loop over a heard sequence, a
-- branch that yields a value, a branch on a said natural, and a call of a child with a natural
-- of its own and one of its instance.
example : endsAmong fourMessages 10 (heard sharedCallLinked [] (.tuple [])) = (4, 2) := by
  decide +kernel
example : endsAmong fourMessages 10 (heard carriedLoopLinked [2] (.tuple [])) = (16, 10) := by
  decide +kernel
example : endsAmong fourMessages 10 (heard overLoopLinked [2] (.tuple [])) = (4, 3) := by
  decide +kernel
example : endsAmong fourMessages 10 (heard yieldingBranchLinked [] (.tuple [])) = (3, 2) := by
  decide +kernel
example : endsAmong fourMessages 10 (heard (alone naturalBranch) [] (.tuple [])) = (2, 3) := by
  decide +kernel
example : endsAmong fourMessages 10 (heard countedCallerLinked [] (.tuple [])) = (4, 0) := by
  decide +kernel

/-! ### The hearing of the hearer's code at the same descriptions

The owed `hearing_code` at descriptions with loops, branches and calls: the hearer that
projection gives, read as a hearing, has the same ends as the fold, transcript by transcript,
on every path as deep as the fuel. -/

/-- The ends of a hearing over universal values, as many steps deep as the fuel, in order: the
transcript of each end, or none for a rejection. -/
def endsOf (messages : List (Val I.carrier)) :
    Nat → Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) →
      List (Option (Val I.carrier))
  | 0, _ => []
  | _ + 1, .done transcript => [some transcript]
  | _ + 1, .reject => [none]
  | fuel + 1, .hear next => messages.flatMap fun message => endsOf messages fuel (next message)
  | fuel + 1, .coin ⟨.bool, _⟩ next =>
    endsOf messages fuel (next false) ++ endsOf messages fuel (next true)
  | _ + 1, .coin _ _ => []

/-- The hearing of the hearer's code that projection gives, over universal values; a rejection
where projection gives none. -/
def codeHeard (root : ResolvedDescription) (sizes : List Nat) (claim : Val I.carrier) :
    Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  match root.program? vocabulary (.hear true) with
  | some hearer => hearingOfBy I (decode I.carrier) (meaning I hearer sizes [claim])
  | none => .reject

example : endsOf threeMessages 6 (codeHeard (alone rounds) [2] (.tuple [])) =
    endsOf threeMessages 6 (heard (alone rounds) [2] (.tuple [])) := by kernel_rfl
example : endsOf fourMessages 10 (codeHeard sharedCallLinked [] (.tuple [])) =
    endsOf fourMessages 10 (heard sharedCallLinked [] (.tuple [])) := by kernel_rfl
example : endsOf fourMessages 10 (codeHeard carriedLoopLinked [2] (.tuple [])) =
    endsOf fourMessages 10 (heard carriedLoopLinked [2] (.tuple [])) := by kernel_rfl
example : endsOf fourMessages 10 (codeHeard overLoopLinked [2] (.tuple [])) =
    endsOf fourMessages 10 (heard overLoopLinked [2] (.tuple [])) := by kernel_rfl
example : endsOf fourMessages 10 (codeHeard yieldingBranchLinked [] (.tuple [])) =
    endsOf fourMessages 10 (heard yieldingBranchLinked [] (.tuple [])) := by kernel_rfl
example : endsOf fourMessages 10 (codeHeard (alone naturalBranch) [] (.tuple [])) =
    endsOf fourMessages 10 (heard (alone naturalBranch) [] (.tuple [])) := by kernel_rfl
example : endsOf fourMessages 10 (codeHeard (alone twoCoins) [] (.tuple [])) =
    endsOf fourMessages 10 (heard (alone twoCoins) [] (.tuple [])) := by kernel_rfl
example : endsOf fourMessages 10 (codeHeard countedCallerLinked [] (.tuple [])) =
    endsOf fourMessages 10 (heard countedCallerLinked [] (.tuple [])) := by kernel_rfl
example : endsOf fourMessages 10 (codeHeard callerLinked [] (.tuple [])) =
    endsOf fourMessages 10 (heard callerLinked [] (.tuple [])) := by kernel_rfl

-- The ends are not few: at two rounds of the carried loop, sixteen transcripts and ten
-- rejections.
example : ((endsOf fourMessages 10 (codeHeard carriedLoopLinked [2] (.tuple []))).filter
    Option.isSome).length = 16 := by decide +kernel

-- A control: at more naturals than the description has, the hearer's code rejects at once, and
-- the fold reads the naturals it has, so the comparison sees a difference where there is one.
example : endsOf fourMessages 10 (codeHeard carriedLoopLinked [2, 7] (.tuple [])) = [none] := by
  kernel_rfl
example : (endsOf fourMessages 10 (heard carriedLoopLinked [2, 7] (.tuple []))).length = 26 := by
  decide +kernel

-- The loop over a heard sequence: the sequence, then one coin a round, in one entry a round.
example : (heard overLoopLinked [2] (.tuple [])).advance
    [said (.sequence #[.bool true, .bool false]), bit true, bit false] =
    some (.done (.tuple [.sequence #[.bool true, .bool false],
      .sequence #[.tuple [.bool true], .tuple [.bool false]]])) := by kernel_rfl

-- A sequence of another length than the rounds is no value of the heard type.
example : (heard overLoopLinked [2] (.tuple [])).advance [said (.sequence #[.bool true])] =
    some .reject := by kernel_rfl

-- The child is heard at its own natural, two rounds, from the caller's literal.
example : (heard countedCallerLinked [] (.tuple [])).advance [bit true, bit false] =
    some (.done (.tuple [.tuple [.sequence #[.tuple [.bool true], .tuple [.bool false]]]])) := by
  kernel_rfl

/-! ## The demand of coins

The demand is a fold of the same hearer: for each type the most coins of it in one maximal run,
the most coins in one run, and the most runs on one path. A ground type has no decidable
equality, so the counts are read, and the types by `GroundTy.same`. -/

/-- The counts of each type, the widest run and the runs. -/
def counts (demand : Option Demand) : Option (List Nat × Nat × Nat) :=
  demand.map fun demand => (demand.each.map (·.2), demand.widest, demand.runs)

-- The one challenge: a bit heard closes nothing, the coin opens a run and the second bit
-- closes it.
example : counts (challengeLinked.demand []) = some ([1], 1, 1) := by decide +kernel
example : ((challengeLinked.demand []).map fun demand => demand.each.map (·.1.same .bool)) =
    some [true] := by decide +kernel

-- Rounds: a run a round, at the number of rounds.
example : counts ((alone rounds).demand [3]) = some ([1], 1, 3) := by decide +kernel
example : counts ((alone rounds).demand [0]) = some ([], 0, 0) := by decide +kernel

-- Two adjacent coins are one run of two; the third coin, under two branches, is a run of
-- its own.
example : counts ((alone twoCoins).demand []) = some ([2], 2, 2) := by decide +kernel

-- A branch is a bound, not a path: the arm of zero draws nothing, the other one coin.
example : counts ((alone naturalBranch).demand []) = some ([1], 1, 1) := by decide +kernel

-- A call: the child's two rounds draw two coins with nothing heard between them, one run;
-- the caller's literal gives the child's rounds, as in the hearing above.
example : counts (countedCallerLinked.demand []) = some ([2], 2, 1) := by decide +kernel
example : counts (callerLinked.demand []) = some ([1], 1, 1) := by decide +kernel

-- A call continues the open run: a coin of the caller and the child's two coins are one run
-- of three. Heard between them, they are two runs.
example : counts ((Hears.demands ⟨[], [], [linkedDemand (alone countedChild)]⟩
      [.draw .bool, .call 0 [.literal 2] [] none .bool] [] {}).map Demand.close) =
    some ([3], 3, 1) := by decide +kernel
example : counts ((Hears.demands ⟨[], [], [linkedDemand (alone countedChild)]⟩
      [.draw .bool, .hear .bool, .call 0 [.literal 2] [] none .bool] [] {}).map Demand.close) =
    some ([2], 2, 2) := by decide +kernel

-- The types are those at the naturals: two coins below five and a bit in one run.
example : ((Hears.demands ⟨[5], [], []⟩
      [.draw (.bounded (.parameter 0)), .draw .bool, .draw (.bounded (.parameter 0))] [] {}).map
      fun demand => demand.current.map fun (type, count) =>
        (type.same (.bounded 5), type.same .bool, count)) =
    some [(true, false, 2), (false, true, 1)] := by decide +kernel

-- A branch joins its arms, each count at its most: one arm draws two bits, the other a bit
-- and, after a heard value, a natural coin.
example : ((Hears.demands ⟨[], [], []⟩
      [.hear .bool, .branch .boolean 0 [[.draw .bool, .draw .bool], [.draw .bool, .hear .bool,
        .draw (.bounded (.literal 4))]]] [] {}).map fun demand =>
      (demand.current.map (·.2), demand.each.map (·.2), demand.widest, demand.runs)) =
    some ([2, 1], [1], 1, 1) := by decide +kernel

-- Controls: a loop bound out of scope, a slot with no child, and a description with no
-- hearer have no demand; their hearings reject.
example : counts (Hears.demands ⟨[], [], []⟩ [.loop (.parameter 0) [.draw .bool]] [] {}) =
    none := by decide +kernel
example : counts (Hears.demands ⟨[], [], []⟩ [.call 0 [] [] none .bool] [] {}) = none := by
  decide +kernel
example : counts ((alone ownStep).demand []) = none := by decide +kernel

end DemonstrandumTests.Hears
