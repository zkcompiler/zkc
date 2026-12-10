module

import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Exits

/-! The run, on processes written by hand over the core operations. What is said in public
stays an operation of the run; a private send is performed on its channel or not at all; the
asker's own operations come first; what is heard is read at the hearer's type; three programs
that are deployed apart have one run, whoever asks; which roles are one side changes what a
player can do. -/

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

-- A send on another channel is not handed over to a node that waits on this one, and two
-- sends are not handed over to each other.
example : (handOver (tell I 0 1 true) (told I 2 1)).isNone = true := rfl
example : (handOver (tell I 0 1 true) (tell I 0 1 true)).isNone = true := rfl
example : (handOver (tell I 0 1 true) (told I 0 1)).isSome = true := rfl

/-- A side that says something where the other side says something: the outcome of the run
is a rejection. -/
example :
    (simulateQ (exits I) (link [0] [1] (perform (say I true)) (perform (draw I)))).run =
      pure (.error .reject) := rfl

/-! ## What is heard is read at the hearer's type

One side says a natural below 200 and the other hears a natural below 100. The two nodes
meet. A value that is below 100 is heard, at the hearer's type; one that is not ends the run
by a rejection, after the send. So a side holds a value of the type of its own node, whatever
the other side does. -/

def sayBelow200 (value : Fin 200) : Operation I :=
  ⟨Core.send, [], [.bounded 200], rfl, (value, ())⟩
def hearBelow100 : Operation I := ⟨Core.receive, [], [.bounded 100], rfl, ()⟩

example : link [0] [1] (perform (sayBelow200 I 57)) (perform (hearBelow100 I)) = (do
    let said ← perform (sayBelow200 I 57)
    pure (said, (57 : Fin 100))) := rfl

example :
    (simulateQ (exits I)
      (link [0] [1] (perform (sayBelow200 I 150)) (perform (hearBelow100 I)))).run = (do
    let _ ← liftM ((operations I).query (sayBelow200 I 150))
    pure (.error .reject)) := rfl

/-! ## Three programs apart

Three roles. In order: the third tells the first, the second tells the third, the first tells
the third. The first and the second say nothing to each other. Each is a side of its own:
the run ends with every send given, whichever of them asks and in whichever order the other
two stand. -/

def first : Process I (List Bool) := do
  let got : Bool ← perform (told I 2 0)
  let _ : Unit ← perform (tell I 0 2 got)
  pure [got]

def second : Process I (List Bool) := do
  let _ : Unit ← perform (tell I 1 2 true)
  pure []

def third : Process I (List Bool) := do
  let _ : Unit ← perform (tell I 2 0 false)
  let fromSecond : Bool ← perform (told I 1 2)
  let fromFirst : Bool ← perform (told I 0 2)
  pure [fromSecond, fromFirst]

example : run [0] (first I) [([1], second I), ([2], third I)] =
    pure ([false], [[], [true, false]]) := rfl
example : run [0] (first I) [([2], third I), ([1], second I)] =
    pure ([false], [[true, false], []]) := rfl
example : run [1] (second I) [([0], first I), ([2], third I)] =
    pure ([], [[false], [true, false]]) := rfl
example : run [1] (second I) [([2], third I), ([0], first I)] =
    pure ([], [[true, false], [false]]) := rfl
example : run [2] (third I) [([0], first I), ([1], second I)] =
    pure ([true, false], [[false], []]) := rfl
example : run [2] (third I) [([1], second I), ([0], first I)] =
    pure ([true, false], [[], [false]]) := rfl

/-- The run of two of them is one process, with the nodes of the two in one order: those of
the one that asked first. As one side against the third it is out of turn, though all three
are honest. So the sides of a run are kept apart, and the run of a run is not the run of
three. -/
example :
    (simulateQ (exits I)
      (link [0, 1] [2] (link [0] [1] (first I) (second I)) (third I))).run =
    pure (.error .reject) := rfl

/-- A side that is asked asks another in turn and waits meanwhile; the chain is as long as
the sides allow. With no side left to ask in turn, the third, which needs the second before
it gets from the first, is not answered. -/
example : (simulateQ (exits I) ((simulateQ
    (⟨fun
      | .inr which => liftM (exit which : Process I Empty)
      | .inl asked => answer [0] 0 [0] asked⟩ :
        QueryImpl.Stateful (signature I) (signature I) (Sides I (List Bool)))
    (first I)).run [([1], some (second I)), ([2], some (third I))])).run =
      pure (.error .reject) := rfl

/-! ## Said in public among three

Performed once, as the operation of the one who says it, and heard by both others; whoever
says it. -/

def hearsOnce : Process I (List Bool) := do
  let heard : Bool ← perform (hear I)
  pure [heard]

def saysOnce (value : Bool) : Process I (List Bool) := do
  let _ : Unit ← perform (say I value)
  pure []

def drawsOnce : Process I (List Bool) := do
  let coin : Bool ← perform (draw I)
  pure [coin]

def getsCoin : Process I (List Bool) := do
  let coin : Bool ← perform (getCoin I)
  pure [coin]

example : run [0] (saysOnce I true) [([1], hearsOnce I), ([2], hearsOnce I)] = (do
    let _ : Unit ← perform (say I true)
    pure ([], [[true], [true]])) := rfl

example : run [0] (hearsOnce I) [([1], hearsOnce I), ([2], saysOnce I false)] = (do
    let _ : Unit ← perform (say I false)
    pure ([false], [[false], []])) := rfl

example : run [0] (getsCoin I) [([1], drawsOnce I), ([2], getsCoin I)] = (do
    let coin : Bool ← perform (draw I)
    pure ([coin], [[coin], [coin]])) := rfl

-- No side of the run says it: all three hear a role outside, once.
example : run [0] (hearsOnce I) [([1], hearsOnce I), ([2], hearsOnce I)] = (do
    let heard : Bool ← perform (hear I)
    pure ([heard], [[heard], [heard]])) := rfl

-- Two say at once: a rejection, and nothing is performed.
example : (simulateQ (exits I)
    (run [0] (hearsOnce I) [([1], saysOnce I true), ([2], saysOnce I true)])).run =
      pure (.error .reject) := rfl

-- A side that has ended when something is said in public: a rejection, and nothing is
-- performed.
example : (simulateQ (exits I)
    (run [0] (saysOnce I true) [([1], hearsOnce I), ([2], pure [])])).run =
      pure (.error .reject) := rfl

/-! ## After the side that asks has ended

The sides that answer still give to each other, in either order of the two. -/

def starts : Process I (List Bool) := do
  let _ : Unit ← perform (tell I 0 1 true)
  pure []

def passesOn : Process I (List Bool) := do
  let got : Bool ← perform (told I 0 1)
  let _ : Unit ← perform (tell I 1 2 got)
  pure [got]

def lastOne : Process I (List Bool) := do
  let got : Bool ← perform (told I 1 2)
  pure [got]

example : run [0] (starts I) [([1], passesOn I), ([2], lastOne I)] =
    pure ([], [[true], [true]]) := rfl
example : run [0] (starts I) [([2], lastOne I), ([1], passesOn I)] =
    pure ([], [[true], [true]]) := rfl

/-! ## A sender that the side does not hold

A side that names a sender of another side sends nothing: the node is an operation of its
own, and the side that waits for the send is never given it. -/

example : (simulateQ (exits I)
    (run [0] (perform (tell I 1 2 true)) [([1], (pure [] : Process I (List Bool))),
      ([2], lastOne I)])).run = (do
    let _ ← liftM ((operations I).query (tell I 1 2 true))
    pure (.error .reject)) := rfl

/-! ## Which roles are one side

A description: 0 sends to 1, 0 sends to 2, 1 answers 0, 2 answers 0. The honest program of 0
runs to the same results against the programs of 1 and 2 apart and against the one program of
both. A player in the place of 0 that sends to 2 first, and makes what it sends to 1 from the
answer of 2, is answered by the two apart and is out of turn against the one program. -/

def answers (own : Nat) : Process I (List Bool) := do
  let got : Bool ← perform (told I 0 own)
  let _ : Unit ← perform (tell I own 0 (!got))
  pure [got]

/-- The one program of the roles 1 and 2, in the order of the description. -/
def bothAnswer : Process I (List Bool) := do
  let first : Bool ← perform (told I 0 1)
  let second : Bool ← perform (told I 0 2)
  let _ : Unit ← perform (tell I 1 0 (!first))
  let _ : Unit ← perform (tell I 2 0 (!second))
  pure [first, second]

def inOrder : Process I (List Bool) := do
  let _ : Unit ← perform (tell I 0 1 true)
  let _ : Unit ← perform (tell I 0 2 true)
  let first : Bool ← perform (told I 1 0)
  let second : Bool ← perform (told I 2 0)
  pure [first, second]

def secondFirst : Process I (List Bool) := do
  let _ : Unit ← perform (tell I 0 2 true)
  let second : Bool ← perform (told I 2 0)
  let _ : Unit ← perform (tell I 0 1 second)
  let first : Bool ← perform (told I 1 0)
  pure [first, second]

example : run [0] (inOrder I) [([1], answers I 1), ([2], answers I 2)] =
    pure ([false, false], [[true], [true]]) := rfl
example : run [0] (inOrder I) [([1, 2], bothAnswer I)] =
    pure ([false, false], [[true, true]]) := rfl

example : run [0] (secondFirst I) [([1], answers I 1), ([2], answers I 2)] =
    pure ([true, false], [[false], [true]]) := rfl
example : (simulateQ (exits I) (run [0] (secondFirst I) [([1, 2], bothAnswer I)])).run =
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

/-! ## A private send between two roles of one side

A side that holds both ends of a channel gives nothing to another side by a send on it: the
node is the side's own, in the place of the side that asks and in the place of a side that
answers alike. -/

/-- A side of the roles 1 and 2 that sends from one to the other and then says a bit. -/
def inward : Process I Bool := do
  let _ : Unit ← perform (tell I 1 2 true)
  let _ : Unit ← perform (say I true)
  pure true

/-- The side of role 0 hears the bit. -/
def hearsBit : Process I Bool := perform (hear I)

example : link [1, 2] [0] (inward I) (hearsBit I) = (do
    let _ : Unit ← perform (tell I 1 2 true)
    let _ : Unit ← perform (say I true)
    pure (true, true)) := rfl

example : link [0] [1, 2] (hearsBit I) (inward I) = (do
    let _ : Unit ← perform (tell I 1 2 true)
    let _ : Unit ← perform (say I true)
    pure (true, true)) := rfl

end DemonstrandumTests.Semantics.Run
