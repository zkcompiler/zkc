module

import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Exits
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Spec.Eval
import Quod.Datum.Check.Code
import DemonstrandumTests.Support.KernelRfl

/-! The two shapes of a loop. A loop to its bound passes a state on and gives an item of each
round. A search ends at the first round that gives a result, does no round after it, and
gives the last state where no round ends it. A signer that retries: each attempt runs under a
transcript of its own, and only what the attempt that succeeded said is said in public.

The rounds of code: checked definitions whose rounds read sequences, run by the kernel. A
round has the rounds done and the rounds after it, and the items at the round of the
sequences that it is over; a sequence with no item at a round ends the run with a fault. -/

namespace DemonstrandumTests.Semantics.Rounds

open Demonstrandum Quod.Datum

/-! ## To the bound -/

/-- The state is the sum of the rounds so far, and the item of a round is the state before
it. -/
def sums : Id (Nat × (Fin 4 → Nat)) :=
  rounds 4 (fun round state => pure (state + round.val, state)) 0

example : sums.1 = 6 := rfl
example : (List.finRange 4).map sums.2 = [0, 0, 1, 3] := rfl

/-! ## Up to the bound -/

/-- An attempt, counted; the third succeeds. -/
def attempt : Nat → Unit → StateM Nat (Unit ⊕ Nat) := fun round _ => do
  modify (· + 1)
  pure (if round = 2 then .inr round else .inl ())

-- Three attempts are made, whatever the bound is.
example : (search (2 ^ 64) attempt ()).run 0 = (.inr 2, 3) := rfl

-- No attempt left: the last state, and no result.
example : (search 2 attempt ()).run 0 = (.inl (), 2) := rfl

/-- A round of a search as a round of a loop to the bound: nothing is done once it has
ended. -/
def ended {m : Type → Type} [Monad m] {σ ρ : Type} (body : Nat → σ → m (σ ⊕ ρ))
    (round : Nat) : σ ⊕ ρ → m ((σ ⊕ ρ) × Unit)
  | .inl state => (·, ()) <$> body round state
  | .inr result => pure (.inr result, ())

-- A search and the loop to the bound over a state that may have ended give one value and do
-- the same operations; the loop goes through every round.
example : (search 8 attempt ()).run 0 =
    (Prod.fst <$> rounds 8 (fun round => ended attempt round.val) (.inl ())).run 0 := rfl

/-! ## A signer that retries -/

abbrev vocabulary : Vocabulary := ⟨[], [], [], []⟩

variable (I : Interpretation vocabulary)

def say (value : Bool) : Operation I := ⟨Core.send, [], [.bool], rfl, (value, ())⟩
def hear : Operation I := ⟨Core.receive, [], [.bool], rfl, ()⟩
def getCoin : Operation I := ⟨Core.getCoin, [], [.bool], rfl, ()⟩
def draw : Operation I := ⟨Core.coin, [], [.bool], rfl, ()⟩
def sayBoth (first second : Bool) : Operation I :=
  ⟨Core.send, [], [.tuple [.bool, .bool]], rfl, ((first, second, ()), ())⟩
def hearBoth : Operation I := ⟨Core.receive, [], [.tuple [.bool, .bool]], rfl, ()⟩

/-- One attempt of a signer, written against the interaction: it says a commitment, gets a
coin, and says a response or gives up. The mask of an attempt is made from its number. -/
def signs (round : Nat) : Process I (Option Unit) := do
  let mask : Bool := round % 2 == 1
  let _ : Unit ← perform (say I mask)
  let coin : Bool ← perform (getCoin I)
  if mask && coin then
    let _ : Unit ← perform (say I (mask != coin))
    pure (some ())
  else pure none

/-- The verifier, written against the interaction. -/
def verifies : Process I Bool := do
  let commitment : Bool ← perform (hear I)
  let coin : Bool ← perform (draw I)
  let response : Bool ← perform (hear I)
  pure (commitment && coin && (response == (commitment != coin)))

/-- The coin of a deployment with no interaction: made from what was said. -/
def derived (said : List Bool) : Bool := said.foldl xor false

/-- The transcript of a deployment with no interaction, as what answers a signer: what is
said is kept and not performed, and a coin is made from what was said. Every other operation
passes through. -/
def kept : QueryImpl.Stateful (signature I) (signature I) (List Bool) :=
  ⟨fun
    | .inr which => liftM (exit which : Process I Empty)
    | .inl operation => StateT.mk fun said =>
      if operation.declaration.key = Core.send.key then
        match operation.given with
        | some (.bool value) => do
          let reply ← readAt operation.reply (some (.tuple []))
          pure (reply, said ++ [value])
        | _ => exit .stop
      else if operation.declaration.key = Core.getCoin.key then do
        let reply ← readAt operation.reply (some (.bool (derived said)))
        pure (reply, said)
      else do
        let reply ← perform operation
        pure (reply, said)⟩

/-- The transcript as what answers a verifier: what it hears is read from what was said in
one piece, and its coin is made as the signer's was. -/
def replayed : QueryImpl.Stateful (signature I) (signature I) (List Bool × List Bool) :=
  ⟨fun
    | .inr which => liftM (exit which : Process I Empty)
    | .inl operation => StateT.mk fun (left, said) =>
      if operation.declaration.key = Core.receive.key then
        match left with
        | value :: rest => do
          let reply ← readAt operation.reply (some (.bool value))
          pure (reply, rest, said ++ [value])
        | [] => exit .reject
      else if operation.declaration.key = Core.coin.key then do
        let reply ← readAt operation.reply (some (.bool (derived said)))
        pure (reply, left, said)
      else do
        let reply ← perform operation
        pure (reply, left, said)⟩

/-- The signer of the deployment: attempts until one succeeds, each under a transcript of its
own; then what the attempt that succeeded said is said, once. A stop where none succeeds. -/
def retries (bound : Nat) : Process I (Bool × Bool) := do
  let found ← search bound (fun round (_ : Unit) => do
    let (signed, said) ← (simulateQ (kept I) (signs I round)).run []
    match signed, said with
    | some (), [first, second] => pure (.inr (first, second))
    | _, _ => pure (.inl ())) ()
  match found with
  | .inr (first, second) => do
    let _ : Unit ← perform (sayBoth I first second)
    pure (first, second)
  | .inl () => exit .stop

/-- The verifier of the deployment: it hears one thing and runs the verifier of the
interaction on it. -/
def checks : Process I Bool := do
  let (first, second, ()) ← perform (hearBoth I)
  let (accepted, _) ← (simulateQ (replayed I) (verifies I)).run ([first, second], [])
  pure accepted

-- The first attempt gives up and the second succeeds. One thing is said in public; nothing
-- of the attempt that gave up is, and no attempt is made after the one that succeeded.
example : retries I (2 ^ 64) = (do
    let _ : Unit ← perform (sayBoth I true false)
    pure (true, false)) := rfl

-- No attempt left: a stop, and nothing is said.
example : (simulateQ (exits I) (retries I 1)).run = pure (.error .stop) := rfl

-- With the verifier: the run is the one thing said, and the verifier accepts.
example : link [0] [1] (retries I (2 ^ 64)) (checks I) = (do
    let _ : Unit ← perform (sayBoth I true false)
    pure ((true, false), true)) := rfl

/-! ## The rounds of code -/

/-- A row of a round: the rounds done, the rounds after, the item of the first sequence and
the item of the second. -/
def row : Ty := .tuple [.nat, .nat, .nat, .bool]

/-- A loop over two sequences at once, of naturals and of Booleans, as many items as the
natural says. Each round gives its row and hands the state on. The parameters are the two
sequences and the state, the last nearest; in a round, value 0 is the state, value 1 the item
of the Booleans and value 2 the item of the naturals. -/
def both : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence .nat (.parameter 0), .sequence .bool (.parameter 0), .bool],
    .tuple [.bool, .sequence row (.parameter 0)], ⟨[], []⟩⟩
  body := .mk [
    .loop (.tuple [.bool, .sequence row (.parameter 0)]) (.parameter 0) .bool 0 [2, 1] row
      (.mk [
        .compute .nat (.natural (.index 0)),
        .compute .nat (.natural (.index 1)),
        .compute row (.tuple [1, 0, 4, 3]),
        .compute (.tuple [.bool, row]) (.tuple [3, 0])] 0)] 0

example : both.check = .ok () := rfl

-- Three rounds: each row has the rounds done, the rounds after and the two items at the round.
example (start : Val I.carrier) :
    eval I ⟨[], [], []⟩ both [3]
        [.sequence #[.nat 5, .nat 6, .nat 7], .sequence #[.bool true, .bool false, .bool true],
          start] =
      pure (.tuple [start, .sequence #[
        .tuple [.nat 0, .nat 2, .nat 5, .bool true],
        .tuple [.nat 1, .nat 1, .nat 6, .bool false],
        .tuple [.nat 2, .nat 0, .nat 7, .bool true]]]) := by kernel_rfl

-- A sequence that is shorter than the bound: the first two rounds run, and the third, at which
-- the sequence has no item, ends the run with a fault.
example (start : Val I.carrier) :
    eval I ⟨[], [], []⟩ both [3]
        [.sequence #[.nat 5, .nat 6], .sequence #[.bool true, .bool false, .bool true], start] =
      exit .fault :=
  eq_exit_of_exitAt (by kernel_rfl)

/-- A search over a sequence of three Booleans from a natural: it ends at the first round whose
item is true, with the rounds done as its result, and where none is, with the state. In a
round, value 0 is the state and value 1 the item. -/
def find : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.sequence .bool (.literal 3), .nat], .variant [.nat, .nat], ⟨[], []⟩⟩
  body := .mk [
    .search (.variant [.nat, .nat]) (.literal 3) .nat 0 [1] .nat
      (.mk [
        .compute .nat (.natural (.index 0)),
        .branch (.variant [.nat, .nat]) .boolean 2 [
          .mk [.compute (.variant [.nat, .nat]) (.inject 0 1)] 0,
          .mk [.compute (.variant [.nat, .nat]) (.inject 1 0)] 0]] 0)] 0

example : find.check = .ok () := rfl

-- The item at the second round is the first that is true: the result is that round.
example :
    eval I ⟨[], [], []⟩ find [] [.sequence #[.bool false, .bool true, .bool true], .nat 9] =
      pure (.inject 1 (.nat 1)) := by kernel_rfl

-- No item is true: the state after the last round.
example :
    eval I ⟨[], [], []⟩ find [] [.sequence #[.bool false, .bool false, .bool false], .nat 9] =
      pure (.inject 0 (.nat 9)) := by kernel_rfl

end DemonstrandumTests.Semantics.Rounds
