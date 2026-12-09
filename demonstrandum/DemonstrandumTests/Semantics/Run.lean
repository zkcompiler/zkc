module

import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Exits

/-! The run of two sides, on processes written by hand over the core operations. What is said
in public stays an operation of the run; a private send is performed on its channel or not at
all; the asker's own operations come first. -/

namespace DemonstrandumTests.Semantics.Run

open Demonstrandum Quod.Datum

/-- The core operations are in scope of every vocabulary: an empty one is enough here. -/
abbrev vocabulary : Vocabulary := ⟨[], [], [], []⟩

variable (I : Interpretation vocabulary)

def say (value : Bool) : Operation I := ⟨Core.send, [], [.bool], rfl, (value, ())⟩
def hear : Operation I := ⟨Core.receive, [], [.bool], rfl, ()⟩
def draw : Operation I := ⟨Core.coin, [], [.bool], rfl, ()⟩
def getCoin : Operation I := ⟨Core.getCoin, [], [.bool], rfl, ()⟩
def sample : Operation I := ⟨Core.sample, [], [.bool], rfl, ()⟩

def tell (sender receiver : Nat) (value : Bool) : Operation I :=
  ⟨Core.sendTo, [sender, receiver], [.bool], rfl, (value, ())⟩
def told (sender receiver : Nat) : Operation I :=
  ⟨Core.receiveFrom, [sender, receiver], [.bool], rfl, ()⟩

/-! ## A prover and a public verifier -/

/-- The prover samples a secret, says it, gets a coin and answers. -/
def prover : Process I Bool := do
  let secret : Bool ← perform (sample I)
  let _ : Unit ← perform (say I secret)
  let coin : Bool ← perform (getCoin I)
  let _ : Unit ← perform (say I (secret && coin))
  pure secret

/-- The verifier hears, draws its coin and says it, and hears the answer: its view. -/
def verifier : Process I (Bool × Bool × Bool) := do
  let first : Bool ← perform (hear I)
  let coin : Bool ← perform (draw I)
  let second : Bool ← perform (hear I)
  pure (first, coin, second)

/-- The two together, as one process: what each says in public is an operation of it, and the
verifier has heard what the prover said. -/
def joint : Process I (Bool × Bool × Bool × Bool) := do
  let secret : Bool ← perform (sample I)
  let _ : Unit ← perform (say I secret)
  let coin : Bool ← perform (draw I)
  let _ : Unit ← perform (say I (secret && coin))
  pure (secret, secret, coin, secret && coin)

/-- The run of the prover with the verifier is the joint process. -/
example : link [0] [1] (prover I) (verifier I) = joint I := rfl

/-! ## The order of own operations

A verifier that samples of its own before it hears. In the run, the asker's own operations
come first: the two runs below differ in the order of the two samples. So the run of the
programs of two sets of roles is the program of their union only where the description orders
the own steps of the two sets as the run does. -/

def samplingVerifier : Process I Bool := do
  let own : Bool ← perform (sample I)
  let first : Bool ← perform (hear I)
  pure (own && first)

def shortProver : Process I Bool := do
  let secret : Bool ← perform (sample I)
  let _ : Unit ← perform (say I secret)
  pure secret

example : link [0] [1] (shortProver I) (samplingVerifier I) = (do
    let secret : Bool ← perform (sample I)
    let own : Bool ← perform (sample I)
    let _ : Unit ← perform (say I secret)
    pure (secret, own && secret)) := rfl

example : link [1] [0] (samplingVerifier I) (shortProver I) = (do
    let own : Bool ← perform (sample I)
    let secret : Bool ← perform (sample I)
    let _ : Unit ← perform (say I secret)
    pure (own && secret, secret)) := rfl

/-! ## Private sends on their channels

A dealer gives one bit to each of two roles. The run with the first receiver gives it its bit
and performs nothing for it; the send to the second receiver is still an operation of the run,
on its channel. With the receivers swapped the run is another. -/

def dealer (toFirst toSecond : Bool) : Process I Unit := do
  let _ : Unit ← perform (tell I 0 1 toFirst)
  let _ : Unit ← perform (tell I 0 2 toSecond)
  pure ()

def swappedDealer (toFirst toSecond : Bool) : Process I Unit := do
  let _ : Unit ← perform (tell I 0 2 toSecond)
  let _ : Unit ← perform (tell I 0 1 toFirst)
  pure ()

def receiver (address : Nat) : Process I Bool := do
  let got : Bool ← perform (told I 0 address)
  pure got

example (toFirst toSecond : Bool) :
    link [0] [1] (dealer I toFirst toSecond) (receiver I 1) = (do
      let _ : Unit ← perform (tell I 0 2 toSecond)
      pure ((), toFirst)) := rfl

/-- All three: every send is given, and no operation is left. -/
example (toFirst toSecond : Bool) :
    link [0, 1] [2] (link [0] [1] (dealer I toFirst toSecond) (receiver I 1)) (receiver I 2) =
      pure (((), toFirst), toSecond) := rfl

/-- The dealer that sends in the other order runs with the same receivers to the same
results: the channels say who gets what, whatever the order. -/
example (toFirst toSecond : Bool) :
    link [0, 1] [2] (link [0] [1] (swappedDealer I toFirst toSecond) (receiver I 1))
        (receiver I 2) =
      pure (((), toFirst), toSecond) := rfl

/-! ## Out of turn -/

-- Two nodes that both say something do not meet; a peer that is asked so rejects.
example : (meet [0] [1] (say I true) (draw I)).isNone = true := rfl

-- A send on another channel does not meet a node that waits on this one.
example : (meet [0] [1] (tell I 0 1 true) (told I 2 1)).isNone = true := rfl

/-- A side that says something where the other side says something: the outcome of the run
is a rejection. -/
example :
    (simulateQ (exits I) (link [0] [1] (perform (say I true)) (perform (draw I)))).run =
      pure (.error .reject) := rfl

/-! ## A stop of the side that answers

A verifier that stops of its own before it hears. Where it asks, the run stops at once and
nothing is sampled; asked by the prover, it stops after the prover's sample. -/

def stopping : Process I Bool := exit .stop

example : (simulateQ (exits I) (link [1] [0] (stopping I) (shortProver I))).run =
    pure (.error .stop) := rfl

example : (simulateQ (exits I) (link [0] [1] (shortProver I) (stopping I))).run = (do
    let _ : Bool ← liftM ((operations I).query (sample I))
    pure (.error .stop)) := rfl

end DemonstrandumTests.Semantics.Run
