module

import Demonstrandum.Source.Tally.Bounds
import Quod.Description.Demand
import DemonstrandumTests.Support.Sources
import DemonstrandumTests.Support.Layers
import DemonstrandumTests.Support.KernelRfl

/-!
The fold of a description (`Quod.Description.Tally`) and the bounds that it gives
(`Demonstrandum.Source.Tally.Bounds`), on descriptions written by hand.

The four tallies are computed at a challenge, at rounds, at branches, at calls and where a handle
is heard, and each bound of the hearing is their value. At these descriptions each bound is the
least: a path that the hearing follows exceeds a smaller one. A tally is not the least at every
description: where one arm closes its block and the other leaves it open, it counts two blocks,
and no path has more than one (`uneven_one`). The widest run of the demand is the least also where
the arms of a branch draw coins of two types (`mixed`).

A stage that hears a value of a primitive type, at formats that do not read it back, hears on the
way to an end a value that does not read back; its tally of the types heard is none.

Each way in which the fold is none has a control: a type or a join that the tally refuses, a step
that is not one of a verifier that only hears, naturals that are not the description's, a child
that is not linked, a call where the group does not play exactly the child's public verifiers, a
bound of a loop, a natural of a call or of a handle out of scope, and a call of a slot whose filler
may perform an operation. A verifier with a witness and a branch of its role alone have a tally and
no demand. A stage has every tally that refuses nothing; the controls of that are descriptions that
are not such a stage.
-/

namespace DemonstrandumTests.Tally

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources

abbrev I := interpretation

/-- The hearer of a stage, where projection gives one. -/
def hearerOf (root : ResolvedDescription)
    (found : (root.hearer? vocabulary).isSome := by decide +kernel) : Resolved :=
  (root.hearer? vocabulary).get found

/-- A description of the tests is a stage at sizes. -/
theorem stage {root : ResolvedDescription} {sizes : List Nat}
    (found : (root.hearer? vocabulary).isSome) (checked : root.checked vocabulary = true)
    (sized : sizes.length = naturalsOf root) :
    StageHears vocabulary root (hearerOf root found) sizes :=
  ⟨checked, by rw [hearerOf, Option.some_get], sized⟩

/- The hearer is read through the stage; the elaborator does not compute it. -/
attribute [local irreducible] hearerOf

theorem challenge_stage : StageHears vocabulary challengeLinked (hearerOf challengeLinked) [] :=
  stage _ (by decide +kernel) rfl
theorem rounds_stage (count : Nat) :
    StageHears vocabulary (alone rounds) (hearerOf (alone rounds)) [count] :=
  stage _ (by decide +kernel) rfl
theorem twoCoins_stage : StageHears vocabulary (alone twoCoins) (hearerOf (alone twoCoins)) [] :=
  stage _ (by decide +kernel) rfl
theorem countedCaller_stage :
    StageHears vocabulary countedCallerLinked (hearerOf countedCallerLinked) [] :=
  stage _ (by decide +kernel) rfl
theorem caller_stage : StageHears vocabulary callerLinked (hearerOf callerLinked) [] :=
  stage _ (by decide +kernel) rfl

/-! ## The tallies -/

-- The blocks closed, and whether one is open: one at the challenge, which hears after it; one a
-- round; and two at two adjacent coins and then a branch with a coin in one arm.
example : challengeLinked.tally blockTally [] (0, false) = some (1, false) := by decide +kernel
example : (alone rounds).tally blockTally [0] (0, false) = some (0, false) := by decide +kernel
example : (alone rounds).tally blockTally [3] (0, false) = some (2, true) := by decide +kernel
example : (alone twoCoins).tally blockTally [] (0, false) = some (1, true) := by decide +kernel
-- A call at the literal two: the child's two coins with nothing heard between them are one block.
example : countedCallerLinked.tally blockTally [] (0, false) = some (0, true) := by decide +kernel

-- The values heard.
example : challengeLinked.tally heardTally [] 0 = some 2 := by decide +kernel
example : (alone rounds).tally heardTally [3] 0 = some 3 := by decide +kernel
example : countedCallerLinked.tally heardTally [] 0 = some 0 := by decide +kernel
example : callerLinked.tally heardTally [] 0 = some 1 := by decide +kernel

-- A handle heard is a value heard: one a round, and each closes the block before it. The last coin
-- is in the block of the last round.
example : Layers.layeredLinked.tally heardTally [3] 0 = some 3 := by decide +kernel
example : Layers.layeredLinked.tally blockTally [3] (0, false) = some (2, true) := by
  decide +kernel

/-- Whether a type is that of the Booleans. -/
def isBool : GroundTy → Bool
  | .bool => true
  | _ => false

-- The demand of coins: two adjacent ones are the widest run, and one a block at rounds.
example : ((alone twoCoins).tally demandTally [] {}).map (·.widest) = some 2 := by decide +kernel
example : ((alone rounds).tally demandTally [3] {}).map (·.widest) = some 1 := by decide +kernel

-- The types heard: Booleans alone at the challenge, and the empty tuple alone at the call. A handle
-- is of no type known to read back.
example : (challengeLinked.tally (typeTally readsBackAlways) [] ()).isSome := by decide +kernel
example : (callerLinked.tally (typeTally readsBackAlways) [] ()).isSome := by decide +kernel
example : Layers.layeredLinked.tally (typeTally readsBackAlways) [3] () = none := by
  decide +kernel

/-! ## The bounds of the hearing -/

variable {Message : Type} (read : Reader I Message) (claim : Val I.carrier)

example : (hearingOfBy I read (meaning I (hearerOf challengeLinked) [] [claim])).blocksAtMost 1 :=
  challenge_stage.blocks read (last := (1, false)) (by decide +kernel) claim
example : (hearingOfBy I read (meaning I (hearerOf challengeLinked) [] [claim])).heardAtMost 2 :=
  challenge_stage.heard read (by decide +kernel) claim
example : (hearingOfBy I read (meaning I (hearerOf (alone twoCoins)) [] [claim])).permits
    (fun type => isBool type.val = true) 2 :=
  twoCoins_stage.permits read (demand := ⟨1, 2, [.bool]⟩) (by kernel_rfl) le_rfl
    (fun _ member => List.mem_singleton.mp member ▸ rfl) claim
example (profile : Nat) : (hearingOfBy I (decode I.carrier)
    (meaning I (hearerOf challengeLinked) [] [claim])).HearsOnly (ReadsBack (I := I) profile) :=
  challenge_stage.readable profile (by decide +kernel) claim
-- A stage that hears an empty tuple alone.
example (profile : Nat) : (hearingOfBy I (decode I.carrier)
    (meaning I (hearerOf callerLinked) [] [claim])).HearsOnly (ReadsBack (I := I) profile) :=
  caller_stage.readable profile (by decide +kernel) claim
example :
    (hearingOfBy I read (meaning I (hearerOf countedCallerLinked) [] [claim])).blocksAtMost 1 :=
  countedCaller_stage.blocks read (last := (0, true)) (by decide +kernel) claim

/-- The view of the verifier of the rounds: in a loop, a bit heard and a bit drawn. -/
theorem rounds_view : rounds.view rounds.signature.verifiers = .ok ⟨[unit, unit],
    .mk [.loop (.parameter 0) [] [] (.mk [.hear .bool, .draw .bool] []),
      .shared (.compute unit (.tuple []))] [0, 0]⟩ := by
  kernel_rfl

/-- The tally of the values heard at the rounds: one a round, at every count. -/
theorem rounds_heard (count : Nat) : (alone rounds).tally heardTally [count] 0 = some count := by
  rw [alone, ResolvedDescription.tally_of_view heardTally rounds_view ⟨Nat.zero_le _, rfl⟩]
  simpa [LocalBlock.steps, Local.tallies, Local.tally, Size.at?, Size.wellScoped_parameter,
    Size.eval_parameter, heardTally] using
      foldlM_along (fold := fun before _ => some (before + 1)) id (fun _ => rfl) count

-- At a symbolic count of rounds.
example (count : Nat) :
    (hearingOfBy I read (meaning I (hearerOf (alone rounds)) [count] [claim])).heardAtMost count :=
  (rounds_stage count).heard read (rounds_heard count) claim

/-! ### The bounds are the least -/

/-- The hearing of the hearer that projection gives, over universal values. -/
abbrev heard (root : ResolvedDescription) (sizes : List Nat)
    (found : (root.hearer? vocabulary).isSome := by decide +kernel) :
    Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  hearingOfBy I (decode I.carrier) (meaning I (hearerOf root found) sizes [.tuple []])

/-- A path of a hearing over universal values. -/
abbrev Along := Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)

/-- A Boolean said, and a Boolean drawn. -/
def say (value : Bool) : Path.Step (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) :=
  .heard (.bool value)
def bit (value : Bool) : Path.Step (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) :=
  .coin ⟨.bool, rfl⟩ value

/-- The blocks of a path that starts inside a block that is counted, or outside one. -/
def blocksOn : Bool → Along → Nat
  | _, [] => 0
  | _, .heard _ :: rest => blocksOn false rest
  | opened, .coin _ _ :: rest => blocksOn true rest + if opened then 0 else 1

/-- The most coins of one block of a path, after as many of the open one. -/
def widestOn : Nat → Along → Nat
  | opened, [] => opened
  | opened, .heard _ :: rest => max opened (widestOn 0 rest)
  | opened, .coin _ _ :: rest => widestOn (opened + 1) rest

section Paths

variable {hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)}

/-- A bound of the blocks is no less than the blocks of a path that the hearing follows. -/
theorem blocksOn_le : (path : Along) →
    {hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)} →
    (hearing.advance path).isSome = true → {bound : Nat} →
    (hearing.blocksAtMost bound → blocksOn false path ≤ bound) ∧
      (hearing.blocksInside bound → blocksOn true path ≤ bound)
  | [], _, _, _ => ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | step :: rest, hearing, follows, bound => by
    cases hearing with
    | done _ => cases step <;> cases follows
    | reject => cases step <;> cases follows
    | hear next =>
      cases step with
      | coin _ _ => cases follows
      | heard message =>
        have later := (blocksOn_le rest (hearing := next message) follows (bound := bound)).1
        exact ⟨fun held => later (held message), fun held => later (held message)⟩
    | coin type next =>
      cases step with
      | heard _ => cases follows
      | coin drawn value =>
        simp only [Hearing.advance] at follows
        split at follows
        · rename_i same
          subst same
          refine ⟨fun held => ?_, fun held => ?_⟩
          · cases bound with
            | zero => exact held.elim
            | succ bound => exact Nat.succ_le_succ ((blocksOn_le rest follows).2 (held value))
          · exact (blocksOn_le rest follows).2 (held value)
        · cases follows

/-- A bound of the values heard is no less than the values of a path that the hearing follows. -/
theorem messages_le : (path : Along) →
    {hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)} →
    (hearing.advance path).isSome = true → {bound : Nat} → hearing.heardAtMost bound →
    (Path.messages path).length ≤ bound
  | [], _, _, _, _ => Nat.zero_le _
  | step :: rest, hearing, follows, bound, held => by
    cases hearing with
    | done _ => cases step <;> cases follows
    | reject => cases step <;> cases follows
    | hear next =>
      cases step with
      | coin _ _ => cases follows
      | heard message =>
        cases bound with
        | zero => exact held.elim
        | succ bound => exact Nat.succ_le_succ (messages_le rest follows (held message))
    | coin type next =>
      cases step with
      | heard _ => cases follows
      | coin drawn value =>
        simp only [Hearing.advance] at follows
        split at follows
        · rename_i same
          subst same
          exact messages_le rest follows (held value)
        · cases follows

/-- A width of the blocks is no less than the coins of a block of a path that the hearing
follows. -/
theorem widestOn_le {width : Nat} : (path : Along) →
    {hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)} →
    (hearing.advance path).isSome = true → (opened : Nat) → {remaining : Nat} →
    opened + remaining ≤ width → hearing.permitsWithin (fun _ => True) width remaining →
    widestOn opened path ≤ width
  | [], _, _, _, _, fits, _ => by simp only [widestOn]; omega
  | step :: rest, hearing, follows, opened, remaining, fits, held => by
    cases hearing with
    | done _ => cases step <;> cases follows
    | reject => cases step <;> cases follows
    | hear next =>
      cases step with
      | coin _ _ => cases follows
      | heard message =>
        exact max_le (by omega) (widestOn_le rest follows 0 (by omega) (held message))
    | coin type next =>
      cases step with
      | heard _ => cases follows
      | coin drawn value =>
        simp only [Hearing.advance] at follows
        split at follows
        · rename_i same
          subst same
          cases remaining with
          | zero => exact held.elim
          | succ remaining =>
            exact widestOn_le rest follows (opened + 1) (by omega) (held.2 value)
        · cases follows

theorem not_blocks (path : Along) (follows : (hearing.advance path).isSome = true) {bound : Nat}
    (more : bound < blocksOn false path) : ¬ hearing.blocksAtMost bound := fun held =>
  absurd ((blocksOn_le path follows).1 held) (Nat.not_le.mpr more)
theorem not_heard (path : Along) (follows : (hearing.advance path).isSome = true) {bound : Nat}
    (more : bound < (Path.messages path).length) : ¬ hearing.heardAtMost bound := fun held =>
  absurd (messages_le path follows held) (Nat.not_le.mpr more)
/-- Each coin of a path that the hearing follows is of a type that the hearing permits. -/
theorem coins_ok {ok : CoinTypeOf vocabulary → Prop} {width : Nat} : (path : Along) →
    {hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)} →
    (hearing.advance path).isSome = true → {remaining : Nat} →
    hearing.permitsWithin ok width remaining →
    ∀ type value, Path.Step.coin type value ∈ path → ok type
  | [], _, _, _, _, _, _, inside => by cases inside
  | step :: rest, hearing, follows, remaining, held, type, value, inside => by
    cases hearing with
    | done _ => cases step <;> cases follows
    | reject => cases step <;> cases follows
    | hear next =>
      cases step with
      | coin _ _ => cases follows
      | heard message =>
        rcases List.mem_cons.mp inside with same | later
        · cases same
        · exact coins_ok rest follows (held message) type value later
    | coin drawnType next =>
      cases step with
      | heard _ => cases follows
      | coin drawn drawnValue =>
        simp only [Hearing.advance] at follows
        split at follows
        · rename_i same
          subst same
          cases remaining with
          | zero => exact held.elim
          | succ remaining =>
            rcases List.mem_cons.mp inside with here | later
            · cases here
              exact held.1
            · exact coins_ok rest follows (held.2 drawnValue) type value later
        · cases follows

theorem not_permits (path : Along) (follows : (hearing.advance path).isSome = true) {width : Nat}
    (more : width < widestOn 0 path) : ¬ hearing.permits (fun _ => True) width := fun held =>
  absurd (widestOn_le path follows 0 (Nat.zero_add _).le held) (Nat.not_le.mpr more)

end Paths

-- The challenge: a block, a coin in it, and two values.
example : ¬ (heard challengeLinked []).blocksAtMost 0 :=
  not_blocks [say true, bit false] (by kernel_rfl) (by decide)
example : ¬ (heard challengeLinked []).permits (fun _ => True) 0 :=
  not_permits [say true, bit false] (by kernel_rfl) (by decide)
example : ¬ (heard challengeLinked []).heardAtMost 1 :=
  not_heard [say true, bit false, say true] (by kernel_rfl) (by decide)
-- Two adjacent coins, and then a coin after a value: a block of two, and two blocks.
example : ¬ (heard (alone twoCoins) []).permits (fun _ => True) 1 :=
  not_permits [.heard (.tuple []), bit true, bit true] (by kernel_rfl) (by decide)
example : ¬ (heard (alone twoCoins) []).blocksAtMost 1 :=
  not_blocks [.heard (.tuple []), bit true, bit true, .heard (.inject 1 (.bool true)), bit true]
    (by kernel_rfl) (by decide)
-- A value and a block each round, at three rounds.
example : ¬ (heard (alone rounds) [3]).heardAtMost 2 :=
  not_heard [say true, bit true, say true, bit true, say true] (by kernel_rfl) (by decide)
example : ¬ (heard (alone rounds) [3]).blocksAtMost 2 :=
  not_blocks [say true, bit true, say true, bit true, say true, bit true] (by kernel_rfl)
    (by decide)
-- The coins of a child are one block, and the value that a child hears is the caller's.
example : ¬ (heard countedCallerLinked []).blocksAtMost 0 :=
  not_blocks [bit true] (by kernel_rfl) (by decide)
example : ¬ (heard callerLinked []).heardAtMost 0 :=
  not_heard [.heard (.tuple [])] (by kernel_rfl) (by decide)

-- The widest run of the demand is that bound at the challenge too.
example : (challengeLinked.tally demandTally [] {}).map (·.widest) = some 1 := by decide +kernel

/-! ### A branch whose arms draw coins of two types -/

/-- A bit heard selects the type of the one coin: a bit, or a natural below four. -/
def mixed : Description :=
  described [proverBit, verifier] unit
    (.tuple [.bool, .variant [.tuple [.bool], .tuple [.bounded (.literal 4)]]])
    [.send 0 .bool 1, .branch .everyone .boolean 0 [] [.mk [.coin 1 .bool] [],
        .mk [.coin 1 (.bounded (.literal 4))] []],
      .shared (.compute unit (.tuple []))] [0, 0, 0]

theorem mixed_stage : StageHears vocabulary (alone mixed) (hearerOf (alone mixed)) [] :=
  stage _ (by decide +kernel) rfl

-- The demand has the types of both arms, and its widest run is the one coin of each path, not
-- the two of both arms: the hearing permits the width one, and not zero.
example : (hearingOfBy I read (meaning I (hearerOf (alone mixed)) [] [claim])).permits
    (fun type => (fun _ => true) type.val = true) 1 :=
  mixed_stage.permits read (demand := ⟨1, 1, [.bool, .bounded 4]⟩) (by kernel_rfl) le_rfl
    (fun _ _ => rfl) claim
example : ¬ (heard (alone mixed) []).permits (fun _ => True) 0 :=
  not_permits [say false, bit false] (by kernel_rfl) (by decide)
-- A test that the type of one arm's coin fails is not permitted, at any width.
example (width : Nat) :
    ¬ (heard (alone mixed) []).permits (fun type => isBool type.val = true) width := fun held =>
  absurd (coins_ok [say true, .coin ⟨.bounded 4, rfl⟩ (0 : Fin 4)] (by kernel_rfl) held _ _
    (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)

/-! ### A join that exceeds every path -/

/-- A bit heard selects an arm: one draws and then hears, the other draws only. -/
def uneven : Description :=
  described [proverBit, verifier] unit
    (.tuple [.bool, .variant [.tuple [.bool, .bool], .tuple [.bool]]])
    [.send 0 .bool 1, .branch .everyone .boolean 0 [] [.mk [.coin 1 .bool, .send 0 .bool 3] [],
        .mk [.coin 1 .bool] []],
      .shared (.compute unit (.tuple []))] [0, 0, 0]

-- One arm leaves a closed block and the other an open one; the join has both.
example : (alone uneven).checked vocabulary = true ∧ (alone uneven).passive = true := by
  decide +kernel
example : (alone uneven).tally blockTally [] (0, false) = some (1, true) := by decide +kernel
example : blocksOf (1, true) = 2 := rfl

/-- The blocks of each path apart: a branch keeps the tallies of all its arms. -/
def pathsTally : Tally (List (Nat × Bool)) where
  hear _ s := some (s.map fun | (closed, opened) => (if opened then closed + 1 else closed, false))
  draw _ s := some (s.map fun | (closed, _) => (closed, true))
  join first second := some (first ++ second)

theorem pathsTally_tells (bound : Nat) :
    Tells pathsTally read (α := Val I.carrier)
      fun s hearing => ∀ one ∈ s, BlocksWithin bound one hearing where
  hearBack type _ _ step held one inside := by
    cases step
    exact (blockTally_tells read bound).hearBack type one _ rfl
      (held _ (List.mem_map_of_mem inside))
  drawBack type _ _ step held one inside := by
    cases step
    exact (blockTally_tells read bound).drawBack type one _ rfl
      (held _ (List.mem_map_of_mem inside))
  hears type _ _ after step good follows one inside := by
    cases step
    exact (blockTally_tells read bound).hears type one _ after rfl
      (good _ (List.mem_map_of_mem inside))
      fun value => follows value _ (List.mem_map_of_mem inside)
  draws type _ _ after step good follows one inside := by
    cases step
    exact (blockTally_tells read bound).draws type one _ after rfl
      (good _ (List.mem_map_of_mem inside))
      fun value => follows value _ (List.mem_map_of_mem inside)
  joins _ step held := by
    cases step
    exact ⟨fun one inside => held one (List.mem_append_left _ inside),
      fun one inside => held one (List.mem_append_right _ inside)⟩

/-- No path of `uneven` has more than one block, where the tally of the blocks counts two. -/
theorem uneven_one : (publicHearing I read (alone uneven) [] claim).blocksAtMost 1 := by
  have folded : (alone uneven).tally pathsTally [] [(0, false)] = some [(1, false), (0, true)] := by
    decide +kernel
  have ends : ∀ one ∈ [(1, false), (0, true)], blocksOf one ≤ 1 := by decide
  have told := publicHearing_tells (pathsTally_tells read 1) (alone uneven) (by decide +kernel) []
    claim [(0, false)] _ folded
    (fun one inside => ⟨ends one inside, by split <;> trivial⟩)
    (fun _ one inside => ⟨ends one inside, by split <;> trivial⟩)
  exact (told _ List.mem_cons_self).2

/-! ### A stage that hears what does not read back -/

/-- A vocabulary of one primitive type, and its interpretation at formats that read nothing. -/
abbrev marked : Vocabulary := ⟨[⟨key% "mark", false⟩], [], [], []⟩
def markedInterpretation : Interpretation marked where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)

/-- The prover says a value of the primitive type. -/
def mark : Ty := .primitive key% "mark"
def marking : ResolvedDescription :=
  alone { described [{ prover with witness := mark }, verifier] unit (.tuple [mark])
    [.send 0 mark 1, .shared (.compute unit (.tuple []))] [0, 0, 0] with vocabulary := marked }

example : (marking.tally heardTally [] 0).isSome := by decide +kernel
example : marking.tally (typeTally readsBackAlways) [] () = none := by decide +kernel

/-- The value of the primitive type does not read back at these formats. -/
theorem mark_unread (profile : Nat) :
    ¬ ReadsBack (I := markedInterpretation) profile (.primitive key% "mark" ()) := fun reads =>
  absurd (reads (.primitive key% "mark") rfl () rfl) nofun

/-- The hearer of the description. -/
def markingHearer : Resolved := (marking.hearer? marked).get (by decide +kernel)

attribute [local irreducible] markingHearer

theorem marking_stage : StageHears marked marking markingHearer [] :=
  ⟨by decide +kernel, by rw [markingHearer, Option.some_get], rfl⟩

/-- **Control of `StageHears.readable`**: at a stage whose tally of the types heard is none, the
hearing goes to an end past a value that does not read back. -/
theorem marking_unread (profile : Nat) :
    ¬ (hearingOfBy markedInterpretation (decode markedInterpretation.carrier)
      (meaning markedInterpretation markingHearer [] [.tuple []])).HearsOnly
        (ReadsBack (I := markedInterpretation) profile) := fun only =>
  mark_unread profile (only [.heard (.primitive key% "mark" ())]
    (.tuple [.primitive key% "mark" ()]) (by kernel_rfl) _ List.mem_cons_self)

/-! ## Where the fold is none -/

-- The tally refuses a type heard outside its test, and a tally can refuse a coin.
example : challengeLinked.tally (typeTally fun _ => false) [] () = none := by decide +kernel

/-- A tally that refuses every coin. -/
def noDraw : Tally Nat := ⟨fun _ s => some s, fun _ _ => none, fun first _ => some first⟩

example : challengeLinked.tally noDraw [] 0 = none := by decide +kernel

/-- A tally that refuses every join. -/
def noJoin : Tally Nat := ⟨fun _ s => some s, fun _ s => some s, fun _ _ => none⟩

-- The tally refuses a join.
example : (alone branches).tally noJoin [] 0 = none := by decide +kernel

-- A step of the verifier's own; one natural too many; and a call with no child linked.
example : (alone ownStep).tally heardTally [] 0 = none := by decide +kernel
example : challengeLinked.tally heardTally [5] 0 = none := by decide +kernel
example : (alone caller).tally heardTally [] 0 = none := by decide +kernel

/-- A place of the public verifier zero, with a slot that performs nothing where `quiet`, and one
child of the public verifier `verifier`, which hears one value. -/
def placeOf (quiet : Bool) (verifier : Nat) : TallyPlace Nat :=
  ⟨[], [], [0], [quiet], [⟨[verifier], fun _ before => some (before + 1)⟩]⟩

/-- A call of the child at naturals, its two roles played by the caller's roles one and zero. -/
def call (naturals : List Size := []) : Local := .invoke 0 naturals [1, 0] 0 [] [] unit .bool []

-- The group plays exactly the child's role one.
example : call.tally heardTally (placeOf true 1) [] 0 = some 1 := by decide +kernel
example : call.tally heardTally (placeOf true 0) [] 0 = none := by decide +kernel
-- A shared call of a slot that performs nothing, and of one that may perform an operation.
example : (Local.shared (.call .bool 0 [] [])).tally heardTally (placeOf true 0) [] 0 = some 0 := by
  decide +kernel
example : (Local.shared (.call .bool 0 [] [])).tally heardTally (placeOf false 0) [] 0 = none := by
  decide +kernel
-- A natural of a call, and of a handle, in scope and out of it.
example : (call [.literal 4]).tally heardTally (placeOf true 1) [] 0 = some 1 := by decide +kernel
example : (call [.parameter 0]).tally heardTally (placeOf true 1) [] 0 = none := by decide +kernel
example : (Local.hearHandle key% "vector" ⟨[.literal 4], []⟩).tally heardTally (placeOf true 0) []
    0 = some 1 := by decide +kernel
example : (Local.hearHandle key% "vector" ⟨[.parameter 0], []⟩).tally heardTally (placeOf true 0)
    [] 0 = none := by decide +kernel
-- A step that says a value or a handle, sends, receives or passes one in private, performs an
-- operation or does an action of its own; and a coin of a role outside the group.
example : [.say .bool 0, .sayHandle key% "vector" ⟨[], []⟩ 0, 
      .sendTo 1 0 .bool 0, .receiveFrom 0 1 .bool, .pass 0,
      .own (.compute unit (.tuple [])), 
      .perform .bool Core.coin.key ⟨[], []⟩ [], .given .bool].all
    (fun step : Local => (step.tally heardTally (placeOf true 0) [] 0).isNone) = true := by
  decide +kernel
-- A loop whose bound is out of scope.
example : (Local.loop (.parameter 0) [] [] (.mk [.hear .bool] [])).tally heardTally
    (placeOf true 0) [] 0 = none := by decide +kernel

/-! ## A tally where the verifiers do not only hear -/

/-- A verifier that starts with a Boolean of its own. -/
def witnessed : Description :=
  described [proverBit, { verifier with witness := .bool }] unit (.tuple [.bool, .bool])
    [.send 0 .bool 1, .coin 1 .bool, .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- A verifier that branches alone on its coin. -/
def branchAlone : Description :=
  described [proverBit, verifier] unit (.tuple [.bool, .bool])
    [.send 0 .bool 1, .coin 1 .bool, .branch (.roles [1]) .boolean 0 [] [.mk [] [], .mk [] []],
      .shared (.compute unit (.tuple []))] [0, 0, 0]

-- Each is checked, does not only hear, and has a tally; its demand is none.
example : [witnessed, branchAlone].all (fun d => (alone d).checked vocabulary &&
    !(alone d).passive && (alone d).tally heardTally [] 0 == some 1 &&
    ((alone d).demand []).isNone) = true := by decide +kernel

/-! ## A stage has every tally that refuses nothing -/

example (count : Nat) : ((alone rounds).tally blockTally [count] (0, false)).isSome :=
  (rounds_stage count).tally_isSome blockTally_refusesNothing _
example : (countedCallerLinked.tally heardTally [] 0).isSome :=
  countedCaller_stage.tally_isSome heardTally_refusesNothing _

-- The same of the demand of coins: a stage with a branch of two types of coin has one.
example : ((alone mixed).tally demandTally [] {}).isSome :=
  mixed_stage.tally_isSome demandTally_refusesNothing _

-- The controls: a tally that refuses a type is none at a stage (above). The three descriptions
-- with no tally are no stages: the verifiers of the first do not only hear, the naturals of the
-- second are not as many, and the third is not checked, since its child is not linked.
example : (alone ownStep).checked vocabulary = true ∧ (alone ownStep).passive = false := by
  decide +kernel
example : [5].length ≠ naturalsOf challengeLinked := by decide
example : (alone caller).passive = true ∧ (alone caller).checked vocabulary = false := by
  decide +kernel
example : ¬ RefusesNothing (typeTally fun _ => false) := fun total =>
  absurd (total.hear .bool ()) (by decide)

/-! ## The values that read back -/

-- The types known to read back, each at every formats: the core writes and reads their values.
example (profile : Nat) (value : Bool) : ReadsBack (I := I) profile (.bool value) :=
  readsBack_bool profile value
example (profile : Nat) (value : ByteArray) : ReadsBack (I := I) profile (.bytes value) :=
  readsBack_bytes profile value
example (profile : Nat) : ReadsBack (I := I) profile (.tuple []) := readsBack_unit profile
example : [.bool, .nat, .bounded 4, .bytes, .tuple []].all readsBackAlways = true := by decide
-- The test does not hold of a primitive type, whose formats are the interpretation's
-- (`mark_unread`), and does not say of a tuple of parts.
example : [.primitive key% "mark", .tuple [.bool]].any readsBackAlways = false := by decide

end DemonstrandumTests.Tally
