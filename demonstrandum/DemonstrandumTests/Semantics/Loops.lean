module

import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import QuodTests.Support.KernelCases

/-!
# Two loops of any number of rounds

The laws of two loops and of a sequence that is read by its items, each with a use and with a case
in which what it asks for does not hold. Then what `kernel_cases` proves by them of computations in
which a number is not known, and what it refuses.
-/

namespace DemonstrandumTests.Semantics.Loops

open Demonstrandum Quod.Datum

/-! ## The laws -/

/-- The sum of the numbers of the rounds, with the sum before each round as its item. -/
def sum (count : Nat) : Id (Nat × (Fin count → Nat)) :=
  rounds count (fun round state => pure (state + round.val, state)) 0

/-- The same sum beside the number of rounds so far. -/
def counted (count : Nat) : Id ((Nat × Nat) × (Fin count → Unit × Nat)) :=
  rounds count (fun round state => pure ((state.1 + 1, round.val + state.2), ((), state.2))) (0, 0)

/-- Two loops do the same whatever their number of rounds is. -/
example (count : Nat) : (sum count).1 = (counted count).1.2 :=
  rounds_alike (m := Id) (fun _ state state' => state = state'.2)
    (fun _ item item' => item = item'.2) _ _ (fun round state state' same β next next' held =>
      held _ _ _ _ (by rw [same, Nat.add_comm]) same)
    0 (0, 0) rfl (fun out => out.1) (fun out => out.1.2) fun _ _ _ _ same _ => same

/-- A round is asked at every state, not at the first alone: the first rounds of these two do the
same, and the two loops do not. -/
example :
    let one : Fin 2 → Nat → Id (Nat × Unit) := fun _ state => (state + 1, ())
    let other : Fin 2 → Nat → Id (Nat × Unit) := fun _ _ => (1, ())
    one 0 0 = other 0 0 ∧ (rounds 2 one 0).1 ≠ (rounds 2 other 0).1 :=
  ⟨rfl, by decide⟩

/-- A round that counts on from the state, and one that gives its own number. -/
def countsOn (state : Nat) : Id (Nat × Unit) := pure (state + 1, ())
def ofRound (round : Nat) : Id (Nat × Unit) := pure (round + 1, ())

/-- Which states belong together is another thing after each round: here the state is the number of
rounds so far. -/
example (count : Nat) :
    (rounds count (fun _ state => countsOn state) 0).1 =
      (rounds count (fun round _ => ofRound round.val) 0).1 :=
  rounds_alike (m := Id) (fun done state state' => state = done ∧ state' = done)
    (fun _ _ _ => True) _ _
    (fun _ _ _ same _ _ _ held => held _ _ _ _ ⟨congrArg (· + 1) same.1, rfl⟩ trivial)
    0 0 ⟨rfl, rfl⟩ (fun out => out.1) (fun out => out.1)
    fun _ _ _ _ same _ => same.1.trans same.2.symm

/-- At a state of another round the two rounds do not do the same. -/
example : (countsOn 5).1 ≠ (ofRound 0).1 := by decide

abbrev vocabulary : Vocabulary := ⟨[], [⟨key% "last", ⟨1, []⟩, [.sequence .bool (.parameter 0)],
  .bool, false, false⟩], [], []⟩

variable (I : Interpretation vocabulary)

/-- A round that adds the number of the items before it, and one that adds its own number. -/
def addsSize (items : Array Nat) : Array Nat := items.push items.size
def addsRound (round : Nat) (items : List Nat) : List Nat := items ++ [round]

/-- The values that are in the states of two loops can be of another type before each round: here a
sequence of as many items as there were rounds. -/
example (count : Nat) :
    (rounds count (ι := fun _ => Unit)
        (fun _ items => (pure (addsSize items, ()) : Process I _)) #[] >>= fun out =>
      pure out.1.toList) =
      (rounds count (ι := fun _ => Unit)
        (fun round items => (pure (addsRound round.val items, ()) : Process I _)) [] >>= fun out =>
      pure out.1) :=
  loops_alike (τ := Vector Nat) (W := fun _ => Unit) rfl (fun _ items => items.toArray)
    (fun _ items => items.toList) (fun _ _ => ()) (fun _ _ => ()) _ _ (· >>= _) (· >>= _)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun round items _ next next' agree => by
      simpa [addsSize, addsRound, Vector.toList_push] using agree (items.push round.val) ())
    (start := #v[]) rfl rfl fun _ _ => rfl

/-- At a sequence of another length the two rounds do not do the same. -/
example : (addsSize #[5, 5]).toList ≠ addsRound 0 [5, 5] := by decide

/-- A loop of which each round only gives a value gives the values. -/
example (count : Nat) (value : Fin count → Nat) :
    rounds count (fun round state => (pure (state, value round) : Process I _)) true =
      pure (true, value) :=
  rounds_values _ true value fun _ => rfl

/-- A round that changes the state gives other values after it than at the first state. -/
example : (rounds 2 (fun _ state => (pure (state + 1, state) : Process I _)) 0) =
    pure (2, fun round => round.val) := by
  kernel_cases

/-- A loop of which each round goes from one of given states to the next gives the state after the
last round, whatever the number of rounds is. Here the state counts them. -/
example (count : Nat) :
    rounds count (fun _ state => (pure (state + 1, state) : Process I _)) 0 =
      pure (count, fun round => round.val) :=
  rounds_states _ id (fun round => round.val) fun _ => rfl

/-- What a process gives in place of a state, where it gives something. -/
def stateOf {α : Type} : Process I (Nat × α) → Nat
  | .pure given => given.1
  | .liftBind _ _ => 0

/-- A round after the first is asked too: the first round of this loop goes from 0 to 1, the second
does not go from 1 to 2, and the loop does not give 2. -/
example :
    let one : Fin 2 → Nat → Process I (Nat × Unit) := fun _ _ => pure (1, ())
    one 0 0 = pure (0 + 1, ()) ∧ rounds 2 one 0 ≠ pure (2, fun _ => ()) :=
  ⟨rfl, fun same => absurd (congrArg (stateOf I) same) (show 1 ≠ 2 by decide)⟩

/-- A round of code that counts the rounds and gives the item that it is given, beside the number
of the rounds after it. -/
def countsItems (_ after : Nat) : Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)
  | .nat held, [item] => pure (.tuple [.nat (held + 1), .tuple [item, .nat after]])
  | _, _ => exit .fault

/-- So does a loop of code of such rounds, at every number of rounds: here it goes over a
sequence. -/
example (count : Nat) (item : Fin count → Val I.carrier) :
    loopMeaning [count] [] [.nat 0, .sequence (Array.ofFn item)] (.parameter 0) 0 [1]
        (countsItems I) =
      pure (.tuple [.nat count, .sequence (Array.ofFn fun round =>
        .tuple [item round, .nat (count - round.val - 1)])]) :=
  loopMeaning_states .nat (fun round => [item round])
    (fun round => .tuple [item round, .nat (count - round.val - 1)]) rfl
    (congrArg Except.ok (Size.eval_parameter _ _ 0)) rfl
    (fun round => itemsAt_ofFn item [] rfl round.isLt) fun _ => rfl

/-- The first of two rounds has one round after it, and the last has none. -/
example (first second : Val I.carrier) :
    loopMeaning [] [] [.nat 0, .sequence #[first, second]] (.literal 2) 0 [1] (countsItems I) =
      pure (.tuple [.nat 2, .sequence #[.tuple [first, .nat 1], .tuple [second, .nat 0]]]) := by
  kernel_cases

/-- Where the sequence has fewer items than there are rounds, no round is given an item there and
the loop ends with a fault. -/
example (first : Val I.carrier) :
    loopMeaning [] [] [.nat 0, .sequence #[first]] (.literal 2) 0 [1] (countsItems I) =
      exit .fault := by
  kernel_cases

/-- A sequence that is given by its items is read, whatever its length is. -/
example (carrier : Carriers) (count : Nat) (item : Fin count → Nat) :
    decode carrier (.sequence count fun _ => .nat) (.sequence (Array.ofFn fun position =>
      .nat (item position))) = some item :=
  decode_ofFn rfl (fun _ => .nat) (fun position => .nat (item position)) item fun _ => rfl

/-- One item more than the type says is not read. -/
example (carrier : Carriers) : decode carrier (.sequence 2 fun _ => .nat)
    (.sequence (Array.ofFn fun position : Fin 3 => .nat position.val)) = none := rfl

/-- A sequence whose items are written at their types is one that is written at its type, whatever
its length is. -/
example (carrier : Carriers) (count : Nat) (item : Fin count → Nat) :
    .sequence (Array.ofFn fun position => .nat (item position)) =
      encode carrier (.sequence count fun _ => .nat) item :=
  ofFn_eq_encode rfl (fun _ => .nat) (fun position => .nat (item position)) item fun _ => rfl

/-- With one item more than the type says it is not the one that is written. -/
example (carrier : Carriers) (item : Fin 2 → Nat) :
    .sequence (Array.ofFn fun position : Fin 3 => .nat position.val) ≠
      encode carrier (.sequence 2 fun _ => .nat) item := fun same =>
  absurd (congrArg (fun | .sequence items => items.size | _ => 0) same) (show 3 ≠ 2 by decide)

/-- So are values one after the other, where each is written at its type. -/
example (carrier : Carriers) (count : Nat) (item : Fin count → Nat) :
    [.sequence (Array.ofFn fun position => .nat (item position)), .bool true] =
      encodeAll carrier [.sequence count fun _ => .nat, .bool] (item, (true, ())) :=
  cons_eq_encodeAll (ofFn_eq_encode rfl (fun _ => .nat) (fun position => .nat (item position)) item
    fun _ => rfl) rfl

/-- In another order they are not the ones that are written. -/
example (carrier : Carriers) (value : Nat) :
    [.bool true, .nat value] ≠ encodeAll carrier [.nat, .bool] (value, (true, ())) := nofun

/-- They are read one after the other too, and in another order they are not. -/
example (carrier : Carriers) (count : Nat) (item : Fin count → Nat) :
    decodeAll carrier [.sequence count fun _ => .nat, .bool]
      [.sequence (Array.ofFn fun position => .nat (item position)), .bool true] =
      some (item, (true, ())) :=
  decodeAll_cons (decode_ofFn rfl (fun _ => .nat) (fun position => .nat (item position)) item
    fun _ => rfl) rfl

example (carrier : Carriers) (value : Nat) :
    decodeAll carrier [.nat, .bool] [.bool true, .nat value] = none := rfl

/-- What a loop reads at a round: the item there, and nothing at a round after the last item. -/
example (carrier : Carriers) (count : Nat) (item : Fin count → Val carrier) (round : Fin count) :
    itemsAt [.sequence (Array.ofFn item)] round.val = some [item round] :=
  itemsAt_ofFn item [] rfl round.isLt

example (carrier : Carriers) :
    itemsAt [.sequence (Array.ofFn fun position : Fin 2 => (.nat position.val : Val carrier))] 2 =
      none := rfl

/-! ## After a process -/

def say (value : Bool) : Operation I := ⟨Core.send, [], [.bool], rfl, (value, ())⟩
def hear : Operation I := ⟨Core.receive, [], [.bool], rfl, ()⟩

/-- What follows a process that gives a value goes on at the value, and what follows one that asks
goes on at each answer. A function of what a process gives does so too. -/
example (next : Bool → Process I Nat) : (pure true : Process I Bool).bind next = next true :=
  bind_of_value rfl next

example (next : Bool → Process I Nat) :
    (perform (hear I)).bind next = .liftBind (.inl (hear I)) next :=
  bind_of_question rfl next

example (made : Bool → Nat) :
    PFunctor.FreeM.map made (pure true : Process I Bool) = pure (made true) :=
  map_of_value rfl made

example (made : Bool → Nat) :
    PFunctor.FreeM.map made (perform (hear I)) =
      .liftBind (.inl (hear I)) fun answer => pure (made answer) :=
  map_of_question rfl made

/-- At another value the process that follows is another one. -/
example : (pure true : Process I Bool).bind (fun value => pure value) ≠ pure false := nofun

/-! ## What the tactic proves -/

/-- In each round it hears a bit and says whether it differs from the last that it said. -/
def answers (count : Nat) : Process I Bool := do
  let (said, _) ← rounds count (ι := fun _ => Unit) (fun _ said => do
    let heard : Bool ← perform (hear I)
    let _ : Unit ← perform (say I (xor said heard))
    pure (xor said heard, ())) false
  pure said

/-- The same with a state in a tuple, and with a test where the other has a function. -/
def answers' (count : Nat) : Process I Bool := do
  let (said, _) ← rounds count (ι := fun _ => Val I.carrier) (fun _ said => do
    let heard : Bool ← perform (hear I)
    let next := if said.1 then !heard else heard
    let _ : Unit ← perform (say I next)
    pure ((next, ()), .tuple [])) (false, ())
  pure said.1

/-- In each round it says a bit before it hears one. -/
def speaksFirst (count : Nat) : Process I Bool := do
  let (said, _) ← rounds count (ι := fun _ => Unit) (fun _ said => do
    let _ : Unit ← perform (say I said)
    let heard : Bool ← perform (hear I)
    pure (xor said heard, ())) false
  pure said

/-- In each round it says a bit, and it passes on what it begins with. -/
def keeps {α : Type} (count : Nat) (first : α) : Process I (α × (Fin count → Unit)) :=
  rounds count (fun _ held => do
    let _ : Unit ← perform (say I true)
    pure (held, ())) first

example (count : Nat) : answers I count = answers' I count := by kernel_cases

/-- Two numbers of rounds are compared as sums. -/
example (count more : Nat) :
    answers I (1 + (more + 2 * count)) = answers' I (count + (1 + more + count)) := by
  kernel_cases

/-- Two loops can begin with values that are equal and do not compute to one. -/
example (count more : Nat) (values : List (Val I.carrier)) :
    keeps I count (I.apply key% "last" ⟨[count + more], []⟩ values) =
      keeps I count (I.apply key% "last" ⟨[more + count], []⟩ values) := by
  kernel_cases

/-- Two loops are refused where a round does another thing, where one has a round more, where they
begin with two values, and where one goes on with another value. -/
example : True := by
  fail_if_success
    have (count : Nat) : answers I count = speaksFirst I count := by kernel_cases
  fail_if_success
    have (count : Nat) : answers I (1 + count) = answers' I count := by kernel_cases
  fail_if_success
    have (count more : Nat) (values : List (Val I.carrier)) :
        keeps I count (I.apply key% "last" ⟨[count + more], []⟩ values) =
          keeps I count (I.apply key% "last" ⟨[more], []⟩ values) := by
      kernel_cases
  fail_if_success
    have (count : Nat) : answers I count = Bool.not <$> answers' I count := by kernel_cases
  trivial

/-- A loop whose rounds only give values does nothing else. -/
example (count : Nat) :
    (do
      let (_, items) ← rounds count (fun round _ => pure ((), 2 * round.val)) ()
      let _ : Unit ← perform (say I true)
      pure items : Process I (Fin count → Nat)) =
      (do
        let _ : Unit ← perform (say I true)
        pure fun round => round.val + round.val) := by
  kernel_cases

/-- The two numbers of a test are each written in one way, and the test goes on in both ways. -/
example (count more : Nat) (one other : Nat) :
    (if count + 1 = more then one else other) = if 1 + count = 0 + more then one else other := by
  kernel_cases

example (count : Nat) (round : Fin count) :
    (decide (round.val < 5), decide (round.val = count)) =
      (decide (0 + round.val < 5), decide (round.val = 1 * count)) := by
  kernel_cases

/-- The same test is met twice, and what goes on has a proof of the outcome. -/
example (count : Nat) (value : 0 + count = 1 → Nat) :
    (if holds : 0 + count = 1 then value holds + (if count = 1 then 1 else 0) else 0) =
      if holds : count = 1 then value (by omega) + 1 else 0 := by
  kernel_cases

/-- A test of a number with itself is true, in whatever ways the number is written. -/
example (count more one other : Nat) :
    (if count + more = more + count then one else other) = one := by
  kernel_cases

example (count one other : Nat) : (if 2 * count ≤ count + count then one else other) = one := by
  kernel_cases

example : True := by
  fail_if_success
    have (count more one other : Nat) : (if count = more then one else other) = one := by
      kernel_cases
  fail_if_success
    have (count one other : Nat) :
        (if count = 1 then one else other) = if count = 2 then one else other := by
      kernel_cases
  fail_if_success
    have (count : Nat) : decide (count + 1 = 1) = decide (count = 1) := by kernel_cases
  trivial

/-- The static arguments of a function are numbers too. -/
example (count : Nat) (values : List (Val I.carrier)) :
    I.apply key% "last" ⟨[2 * count + 1], []⟩ values =
      I.apply key% "last" ⟨[count + 1 + count], []⟩ values := by
  kernel_cases

example (count more : Nat) (values : List (Val I.carrier)) :
    I.apply key% "last" ⟨[1 + 2 ^ count + more ^ 2], []⟩ values =
      I.apply key% "last" ⟨[more ^ 2 + 2 ^ count + 1], []⟩ values := by
  kernel_cases

/-- In a round the rounds before it and those after it are one less than all of them. -/
example (count : Nat) (values : List (Val I.carrier)) :
    (fun round : Fin count =>
      I.apply key% "last" ⟨[count - round.val - 1 + round.val], []⟩ values) =
      fun round => I.apply key% "last" ⟨[round.val + (count - round.val - 1)], []⟩ values := by
  kernel_cases

/-- So are types, and the kernel can stop in one: here at the test whether a position is below the
number of positions. -/
def tested (count : Nat) (one other : GroundTy) : GroundTy :=
  .sequence count fun position => if position.val < count then one else other

example (count : Nat) (values : List (Val I.carrier)) :
    I.apply key% "data.eq" (Statics.ofTypes [] [tested count .nat .bool]) values =
      I.apply key% "data.eq" (Statics.ofTypes [] [.sequence count fun _ => .nat]) values := by
  kernel_cases

example : True := by
  fail_if_success
    have (count : Nat) (values : List (Val I.carrier)) :
        I.apply key% "last" ⟨[count + 1], []⟩ values =
          I.apply key% "last" ⟨[count], []⟩ values := by
      kernel_cases
  fail_if_success
    have (count : Nat) (values : List (Val I.carrier)) :
        I.apply key% "data.eq" (Statics.ofTypes [] [tested count .nat .bool]) values =
          I.apply key% "data.eq" (Statics.ofTypes [] [.sequence count fun _ => .bool]) values := by
      kernel_cases
  trivial

/-- A sequence of an unknown length is read by its items, also inside of a tuple. -/
example (carrier : Carriers) (count : Nat) (item : Fin (count + 1) → Nat) :
    decodeAll carrier [.sequence (1 + count) fun _ => .nat, .tuple [.bool]]
      [.sequence (Array.ofFn fun position => .nat (item position)), .tuple [.bool true]] =
      some (fun position => item (position.cast (Nat.add_comm 1 count)), (true, ()), ()) := by
  kernel_cases

/-- So is a known number of sequences of an unknown length. -/
example (carrier : Carriers) (count : Nat) (item : Fin 2 → Fin (count + 1) → Nat) :
    decodeAll carrier [.sequence 2 fun _ => .sequence (1 + count) fun _ => .nat]
      [.sequence (Array.ofFn fun row => .sequence (Array.ofFn fun position =>
        .nat (item row position)))] =
      some (fun row position => item row (position.cast (Nat.add_comm 1 count)), ()) := by
  kernel_cases

/-- The kernel does not compute this number of items, and it is one number. -/
example (carrier : Carriers) (count : Nat) (item : Fin (2 ^ (count - count)) → Nat) :
    decodeAll carrier [.sequence 1 fun _ => .nat]
      [.sequence (Array.ofFn fun position => .nat (item position))] =
      some (fun position => item (position.cast (by simp)), ()) := by
  kernel_cases

/-- The items of a type are at the positions of its number of items, however that is written. -/
example (count : Nat) (type : GroundTy) :
    GroundTy.sequence (2 ^ (count - count)) (fun _ => type) = .sequence 1 fun _ => type := by
  kernel_cases

example (count : Nat) (round : Fin count) (type : GroundTy) :
    GroundTy.sequence (2 * 2 ^ (round.val + (count - round.val - 1))) (fun _ => type) =
      .sequence (2 ^ count) fun _ => type := by
  kernel_cases

/-- A number of items can have a difference in it that is not known, and the number of what is in an
item can be read by the position of the item. -/
def shorter (count done : Nat) (type : GroundTy) : GroundTy :=
  .sequence (done + (count - done)) fun position =>
    .sequence (done + (count - done) - position.val) fun _ => type

example (count done : Nat) (type : GroundTy) :
    shorter count done type = .sequence (count - done + done) fun position =>
      .sequence (count - done + done - position.val - 1 + 1) fun _ => type := by
  kernel_cases

example : True := by
  fail_if_success
    have (count done : Nat) (type : GroundTy) :
        shorter count done type = .sequence (count - done + done) fun position =>
          .sequence (count - position.val) fun _ => type := by
      kernel_cases
  fail_if_success
    have (count : Nat) (round : Fin count) (type : GroundTy) :
        GroundTy.sequence (2 ^ (round.val + (count - round.val - 1))) (fun _ => type) =
          .sequence (2 ^ count) fun _ => type := by
      kernel_cases
  fail_if_success
    have (count round : Nat) (type : GroundTy) :
        GroundTy.sequence (2 * 2 ^ (round + (count - round - 1))) (fun _ => type) =
          .sequence (2 ^ count) fun _ => type := by
      kernel_cases
  trivial

example : True := by
  fail_if_success
    have (carrier : Carriers) (count : Nat) (item : Fin (count + 1) → Nat) :
        decodeAll carrier [.sequence (count + 1) fun _ => .nat]
          [.sequence (Array.ofFn fun position => .nat (item position))] =
            some (fun _ => item 0, ()) := by
      kernel_cases
  fail_if_success
    have (carrier : Carriers) (count : Nat) (item : Fin 2 → Fin (count + 1) → Nat) :
        decodeAll carrier [.sequence 2 fun _ => .sequence (count + 1) fun _ => .nat]
          [.sequence (Array.ofFn fun row => .sequence (Array.ofFn fun position =>
            .nat (item row position)))] = some (fun _ position => item 0 position, ()) := by
      kernel_cases
  trivial

/-- Items that are carried over an equation of two types are the items at the same positions,
however their number is written in the two. -/
example (count : Nat) (item : Fin (count + 1) → Bool)
    (types : (Fin (count + 1) → Bool) = (Fin (1 + count) → Bool)) (position : Fin (1 + count)) :
    cast types item position = item (position.cast (Nat.add_comm 1 count)) := by
  kernel_cases

example (count : Nat) (item : Fin (2 * 2 ^ count) → Fin 3 → Bool)
    (types : (Fin (2 * 2 ^ count) → Fin 3 → Bool) = (Fin (2 ^ (count + 1)) → Fin 3 → Bool)) :
    cast types item = fun position => item (position.cast Nat.pow_succ') := by
  kernel_cases

example : True := by
  fail_if_success
    have (count : Nat) (item : Fin (count + 1) → Bool)
        (types : (Fin (count + 1) → Bool) = (Fin (1 + count) → Bool))
        (position : Fin (1 + count)) : cast types item position = item 0 := by
      kernel_cases
  fail_if_success
    have (count more : Nat) (item : Fin count → Bool)
        (types : (Fin count → Bool) = (Fin more → Bool)) (same : more = count)
        (position : Fin more) : cast types item position = item (position.cast same) := by
      kernel_cases
  trivial

end DemonstrandumTests.Semantics.Loops
