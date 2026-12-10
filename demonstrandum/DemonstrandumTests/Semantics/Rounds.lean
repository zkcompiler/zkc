module

import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Exits

/-! The two shapes of a loop. A loop to its bound passes a state on and gives an item of each
round. A search ends at the first round that gives a result, does no round after it, and
gives the last state where no round ends it. A signer that retries: each attempt runs under a
transcript of its own, and only what the attempt that succeeded said is said in public. -/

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

end DemonstrandumTests.Semantics.Rounds
