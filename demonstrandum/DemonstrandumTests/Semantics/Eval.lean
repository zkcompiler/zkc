module

import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Exits
import Quod.Datum.Check.Code
import Demonstrandum.Semantics.Checked.Law
import DemonstrandumTests.Support.KernelRfl
import Demonstrandum.Semantics.Signature

/-! The interpreter on small definitions over the core operations, one kind of statement at a
time. Each meaning is computed: the equations are by evaluation, and where a stop is followed
by more code, by the law that an exit ends a process. Code that its check would refuse
stops. -/

namespace DemonstrandumTests.Semantics.Eval

open Demonstrandum Quod.Datum

abbrev vocabulary : Vocabulary := ⟨[], [], [], []⟩

variable (I : Interpretation vocabulary)

/-- A definition of a body, of so many naturals and so many parameters: the interpreter
reads the two counts and the vocabulary beside the body, and no type. -/
def code (body : Body) (naturals parameters : Nat := 0) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨naturals, List.replicate parameters .bool, .bool, ⟨[], []⟩⟩
  body := body

/-- The meaning of a body with nothing linked, at naturals and values. -/
abbrev run (body : Body) (naturals : List Nat) (values : List (Val I.carrier)) :
    Process I (Val I.carrier) :=
  eval I ⟨[], [], []⟩ (code body naturals.length values.length) naturals values

def one : Statement := .compute .nat (.natural (.literal 1))
def two : Statement := .compute .nat (.natural (.literal 2))

/-! ## Expressions -/

-- The parameters are in scope, the last one nearest; a tuple, a projection, a case, a
-- sequence.
example (first second : Val I.carrier) :
    run I (.mk [.compute (.tuple [.bool, .bool]) (.tuple [1, 0])] 0) [] [first, second] =
      pure (.tuple [first, second]) := rfl

example (first second : Val I.carrier) :
    run I (.mk [.compute (.tuple [.bool, .bool]) (.tuple [1, 0]),
      .compute .bool (.project 0 1)] 0) [] [first, second] = pure second := rfl

example (value : Val I.carrier) :
    run I (.mk [.compute (.variant [.bool, .bool]) (.inject 1 0)] 0) [] [value] =
      pure (.inject 1 value) := rfl

example (first second : Val I.carrier) :
    run I (.mk [.compute (.sequence .bool (.literal 2)) (.sequence [1, 0])] 0) [] [first, second] =
      pure (.sequence #[first, second]) := rfl

-- A natural is a static expression at the definition's naturals, evaluated strictly: a
-- subtraction below zero has no value, and the run stops.
example : run I (.mk [.compute .nat (.natural (.sub (.parameter 0) (.literal 2)))] 0) [5] [] =
    pure (.nat 3) := rfl
example : run I (.mk [.compute .nat (.natural (.sub (.parameter 0) (.literal 2)))] 0) [1] [] =
    exit .stop := exit_bind .stop _

-- A position out of scope, and a projection of what is no tuple: a fault, which is the end of
-- code that no check accepts and is no stop of the run.
example : run I (.mk [.compute .bool (.tuple [3])] 0) [] [] = exit .fault := exit_bind .fault _
example : run I (.mk [one, .compute .bool (.project 0 0)] 0) [] [] = exit .fault := exit_bind .fault _
example : run I (.mk [one] 4) [] [] = exit .fault := rfl

-- A natural at a position that is out of scope is a fault as well; a subtraction below zero
-- over what is in scope is a stop.
example : run I (.mk [.compute .nat (.natural (.sub (.parameter 3) (.literal 2)))] 0) [1] [] =
    exit .fault := exit_bind .fault _

/-! ## Branches -/

/-- The arms give their position. -/
def arms : List Body := [.mk [.compute .nat (.natural (.literal 0))] 0, .mk [one] 0, .mk [two] 0]

-- A Boolean takes the first arm where it is false; a natural its arm, and the last arm for
-- the rest; a variant its case's arm, in which the payload is the latest value.
example : run I (.mk [.compute .bool (.boolean true), .branch .nat .boolean 0 arms] 0) [] [] =
    pure (.nat 1) := rfl
example : run I (.mk [.compute .bool (.boolean false), .branch .nat .boolean 0 arms] 0) [] [] =
    pure (.nat 0) := rfl
example : run I (.mk [one, .branch .nat .natural 0 arms] 0) [] [] = pure (.nat 1) := rfl
example : run I (.mk [.compute .nat (.natural (.literal 7)), .branch .nat .natural 0 arms] 0)
    [] [] = pure (.nat 2) := rfl
example (payload : Val I.carrier) :
    run I (.mk [.compute (.variant [.bool, .bool]) (.inject 1 0),
      .branch .bool .variant 0 [.mk [one] 0, .mk [] 0]] 0) [] [payload] = pure payload := rfl

-- A subject of another form than the branch reads, and a case with no arm: a fault.
example : run I (.mk [one, .branch .nat .boolean 0 arms] 0) [] [] = exit .fault := exit_bind .fault _
example (payload : Val I.carrier) :
    run I (.mk [.compute (.variant [.bool, .bool]) (.inject 5 0),
      .branch .bool .variant 0 [.mk [one] 0, .mk [] 0]] 0) [] [payload] = exit .fault := exit_bind .fault _

/-! ## Operations and exits -/

def draw : Operation I := ⟨Core.coin, [], [.bool], rfl, ()⟩
def say (value : Bool) : Operation I := ⟨Core.send, [], [.bool], rfl, (value, ())⟩

def coin : Statement := .op .bool Core.coin.key ⟨[], [.bool]⟩ []

-- An operation is a node at its static arguments and values, and its reply is bound.
example : run I (.mk [coin, .op (.tuple []) Core.send.key ⟨[], [.bool]⟩ [0]] 1) [] [] = (do
    let value : Bool ← perform (draw I)
    let _ : Unit ← perform (say I value)
    pure (.bool value)) := rfl

-- No node: a coin at a type that is no coin type, a value that does not read at the declared
-- type, a key that no declaration has. Each is read off the code, and is a fault.
example : run I (.mk [.op .nat Core.coin.key ⟨[], [.nat]⟩ []] 0) [] [] = exit .fault := exit_bind .fault _
example : run I (.mk [one, .op (.tuple []) Core.send.key ⟨[], [.bool]⟩ [0]] 0) [] [] =
    exit .fault := exit_bind .fault _
example : run I (.mk [.op .nat (.declared key% "absent") ⟨[], []⟩ []] 0) [] [] = exit .fault :=
  exit_bind .fault _

-- A coin of a type with no value at the naturals of this run, a natural below a bound of
-- zero: no node either, and a fault. The check refuses the code, since the bound is not
-- positive by its form; the same coin below one more is a node at every natural.
example : run I (.mk [.op (.bounded (.parameter 0)) Core.coin.key
    ⟨[], [.bounded (.parameter 0)]⟩ []] 0) [0] [] = exit .fault := eq_exit_of_exitAt rfl
example : exitAt (run I (.mk [.op (.bounded ((Size.parameter 0).add (.literal 1))) Core.coin.key
    ⟨[], [.bounded ((Size.parameter 0).add (.literal 1))]⟩ []] 0) [0] []) = none := rfl

-- An exit ends the run where it stands: whatever code follows it is no part of the meaning.
example (rest : List Statement) (result : Nat) :
    run I (.mk (.exit .reject :: rest) result) [] [] = exit .reject := exit_bind .reject _

/-! ## Loops -/

-- To the bound: the state through the rounds, and the item of each round. Here the state is
-- the last coin, and the item of a round the state before it.
example (start : Val I.carrier) :
    run I (.mk [.loop (.tuple [.bool, .sequence .bool (.literal 2)]) (.parameter 0) .bool 0 []
      .bool (.mk [coin, .compute (.tuple [.bool, .bool]) (.tuple [0, 1])] 0)] 0) [2] [start] = (do
    let first : Bool ← perform (draw I)
    let second : Bool ← perform (draw I)
    pure (.tuple [.bool second, .sequence #[start, .bool first]])) := by kernel_rfl

-- The rounds done are the innermost public natural of the body, and the rounds after the round
-- the next.
example (start : Val I.carrier) :
    run I (.mk [.loop (.tuple [.bool, .sequence .nat (.literal 3)]) (.literal 3) .bool 0 [] .nat
      (.mk [.compute .nat (.natural (.index 0)),
        .compute (.tuple [.bool, .nat]) (.tuple [1, 0])] 0)] 0) [] [start] =
      pure (.tuple [start, .sequence #[.nat 0, .nat 1, .nat 2]]) := rfl
example (start : Val I.carrier) :
    run I (.mk [.loop (.tuple [.bool, .sequence .nat (.literal 3)]) (.literal 3) .bool 0 [] .nat
      (.mk [.compute .nat (.natural (.index 1)),
        .compute (.tuple [.bool, .nat]) (.tuple [1, 0])] 0)] 0) [] [start] =
      pure (.tuple [start, .sequence #[.nat 2, .nat 1, .nat 0]]) := rfl

/-- A round of a search over a Boolean state. The first round draws the state anew and goes
on; every later round ends with the state as the result. -/
def attempt : Body := .mk [
  .compute .nat (.natural (.index 0)),
  .branch (.variant [.bool, .bool]) .natural 0 [
    .mk [coin, .compute (.variant [.bool, .bool]) (.inject 0 0)] 0,
    .mk [.compute (.variant [.bool, .bool]) (.inject 1 1)] 0]] 0

def searching (bound : Nat) : Body :=
  .mk [.search (.variant [.bool, .bool]) (.literal bound) .bool 0 [] .bool attempt] 0

-- Up to the bound: the rounds go on until one gives a result, and no round is done after
-- it; where none does, the state after the last round.
example (start : Val I.carrier) : run I (searching 5) [] [start] = (do
    let first : Bool ← perform (draw I)
    pure (.inject 1 (.bool first))) := by kernel_rfl
example (start : Val I.carrier) : run I (searching 1) [] [start] = (do
    let first : Bool ← perform (draw I)
    pure (.inject 0 (.bool first))) := by kernel_rfl
example (start : Val I.carrier) : run I (searching 0) [] [start] = pure (.inject 0 start) := rfl

/-! ## A call -/

-- A call is the meaning of its slot at the naturals and the values of the call.
example (callee : Meaning I) (value : Val I.carrier) :
    eval I ⟨[], [callee], []⟩
      (code (.mk [.call .bool 0 [.add (.parameter 0) (.literal 1)] [0]] 0) 1 1) [4] [value] =
      callee [5] [value] >>= pure := rfl

-- A slot that the environment lacks: a fault.
example (value : Val I.carrier) :
    run I (.mk [.call .bool 0 [] [0]] 0) [] [value] = exit .fault := exit_bind .fault _

-- A definition at naturals or values that are not as many as it declares: a fault, and no
-- run at positions that have moved.
example (value : Val I.carrier) :
    eval I ⟨[], [], []⟩ (code (.mk [] 0) 1 1) [] [value] = exit .fault := rfl
example : eval I ⟨[], [], []⟩ (code (.mk [one] 0) 0 1) [] [] = exit .fault := rfl

/-! ## A body under a package -/

/-- A package with a Boolean state that answers a role's hearing of a coin with its state,
and turns the state over. In the body of its operation the state is the latest value. -/
def turning : Package where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := .bool
  uses := ⟨[], []⟩
  operations := [(Core.getCoin.key, .mk [
    .branch .bool .boolean 0 [.mk [.compute .bool (.boolean true)] 0,
      .mk [.compute .bool (.boolean false)] 0],
    .compute (.tuple [.bool, .bool]) (.tuple [0, 1])] 0)]

-- What a package provides is the keys of its operations.
example : turning.signature.provides = [Core.getCoin.key] := rfl

def getCoin : Statement := .op .bool Core.getCoin.key ⟨[], [.bool]⟩ []

-- The body's operations that the package provides are answered by the package from its
-- state, and are no node of the meaning; every other operation is still one. The value is
-- the body's result and the package's last state.
example : eval I ⟨[], [], [evalPackage I ⟨[], [], []⟩ turning]⟩
    (code (.mk [.compute .bool (.boolean false),
      .run (.tuple [.tuple [.bool, .bool, .bool], .bool])
        (.mk [getCoin, getCoin, coin, .compute (.tuple [.bool, .bool, .bool]) (.tuple [2, 1, 0])] 0)
        0 [] [] 0] 0)) [] [] = (do
    let own : Bool ← perform (draw I)
    pure (.tuple [.tuple [.bool false, .bool true, .bool own], .bool false])) := rfl

-- An exit under a package ends the run: a package answers no exit.
example : eval I ⟨[], [], [evalPackage I ⟨[], [], []⟩ turning]⟩
    (code (.mk [.compute .bool (.boolean false),
      .run (.tuple [.bool, .bool]) (.mk [getCoin, .exit .reject] 0) 0 [] [] 0] 0)) [] [] =
    exit .reject := eq_exit_of_exitAt rfl

/-- A package of one natural and one parameter that provides a private send at every type.
The new state is everything in the scope of the operation's body: the package's parameter,
the state before, what is sent, the package's natural and then the operation's two, and a
coin of the operation's type, which the package does not provide. -/
def recording : Package where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 1
  parameters := [.bool]
  state := .bool
  uses := [Core.coin.key]
  operations := [(Core.sendTo.key, .mk [
    .compute .nat (.natural (.parameter 0)),
    .compute .nat (.natural (.parameter 1)),
    .compute .nat (.natural (.parameter 2)),
    .op (.parameter 0 []) Core.coin.key ⟨[], [.parameter 0 []]⟩ [],
    .compute (.tuple []) (.tuple [6, 5, 4, 3, 2, 1, 0]),
    .compute (.tuple []) (.tuple []),
    .compute (.tuple []) (.tuple [1, 0])] 0)]

-- In the body of an operation the naturals are the package's and then the operation's, the
-- families the package's and then the operation's, and the values the package's parameters,
-- the state and the operation's arguments, the last nearest. An operation of the body that
-- the package does not provide is a node of the meaning.
example (parameter start : Val I.carrier) :
    eval I ⟨[], [], [evalPackage I ⟨[], [], []⟩ recording]⟩
      (code (.mk [.compute .bool (.boolean true),
        .run (.tuple [])
          (.mk [.op (.tuple []) Core.sendTo.key ⟨[.literal 3, .literal 4], [.bool]⟩ [0]] 0)
          0 [.literal 7] [2] 1] 0) 0 2) [] [parameter, start] = (do
    let own : Bool ← perform (draw I)
    pure (.tuple [.tuple [],
      .tuple [parameter, start, .bool true, .nat 7, .nat 3, .nat 4, .bool own]])) := by
  kernel_rfl

/-! ## A natural that code gives

A natural that code gives to a loop, a call, an operation or a function is a size. A size has
a value at every natural, so it has one wherever it is in scope; where a position is out of
scope, which is read off the code, the run ends with a fault. A natural that code computes,
in an expression, is evaluated strictly, and stops where it has no value (above). -/

-- A bound of a loop out of scope is no bound of zero rounds.
example (start : Val I.carrier) :
    run I (.mk [.loop (.tuple [.bool, .sequence .nat (.literal 0)]) (.parameter 1) .bool 0 []
      .nat (.mk [.compute .nat (.natural (.index 0)),
        .compute (.tuple [.bool, .nat]) (.tuple [1, 0])] 0)] 0) [1] [start] = exit .fault :=
  eq_exit_of_exitAt rfl
example (start : Val I.carrier) :
    run I (.mk [.search (.variant [.bool, .bool]) (.index 0) .bool 0 [] .bool attempt] 0) [0]
      [start] = exit .fault := eq_exit_of_exitAt rfl

-- A call at a natural out of scope does not call its slot at zero.
example (callee : Meaning I) (value : Val I.carrier) :
    eval I ⟨[], [callee], []⟩
      (code (.mk [.call .bool 0 [.parameter 1] [0]] 0) 1 1) [4] [value] =
      exit .fault := eq_exit_of_exitAt rfl

-- An operation at a natural out of scope is no node.
example (value : Val I.carrier) :
    run I (.mk [.op (.tuple []) Core.sendTo.key ⟨[.parameter 3, .literal 4], [.bool]⟩ [0]] 0) [1]
      [value] = exit .fault := eq_exit_of_exitAt rfl

-- What fills a slot at a leading natural out of scope is called at none.
example (value : Val I.carrier) :
    meaning I (.mk (code (.mk [.call .bool 0 [] [0]] 0) 0 1) 0 [] []
      [(.mk (code (.mk [] 0) 0 1) 0 [] [] [] [], [.parameter 0])] []) [] [value] =
    exit .fault := eq_exit_of_exitAt rfl

-- Code in hand at fewer naturals than the instance's own: a fault, and no run of the
-- definition at naturals that have moved.
example (value : Val I.carrier) :
    meaning I (.mk (code (.mk [] 0) 0 1) 2 [] [] [] []) [7] [value] = exit .fault := rfl

/-! ## Where a package is installed

A package is installed where a body is run under it. Where it cannot be, the run ends there,
whether or not the body performs an operation that the package provides: the body below
performs none. -/

/-- A body under the package at position 0 that performs nothing. -/
def idle (sizes : List Size) (arguments : List Nat) : Body :=
  .mk [.run (.tuple []) (.mk [.compute (.tuple []) (.tuple [])] 0) 0 sizes arguments 0] 0

-- Installed: the value is the body's result and the state.
example (parameter start : Val I.carrier) :
    eval I ⟨[], [], [evalPackage I ⟨[], [], []⟩ recording]⟩
      (code (idle [.literal 7] [1]) 0 2) [] [parameter, start] =
      pure (.tuple [.tuple [], start]) := rfl

-- At a natural out of scope: a fault.
example (parameter start : Val I.carrier) :
    eval I ⟨[], [], [evalPackage I ⟨[], [], []⟩ recording]⟩
      (code (idle [.index 0] [1]) 0 2) [] [parameter, start] =
      exit .fault := eq_exit_of_exitAt rfl

-- At naturals or values that are not as many as the package declares: a fault.
example (parameter start : Val I.carrier) :
    eval I ⟨[], [], [evalPackage I ⟨[], [], []⟩ recording]⟩
      (code (idle [] [1]) 0 2) [] [parameter, start] = exit .fault := eq_exit_of_exitAt rfl
example (parameter start : Val I.carrier) :
    eval I ⟨[], [], [evalPackage I ⟨[], [], []⟩ recording]⟩
      (code (idle [.literal 7] []) 0 2) [] [parameter, start] = exit .fault :=
  eq_exit_of_exitAt rfl

-- A package whose vocabulary the interpretation's does not hold: a fault.
example (parameter start : Val I.carrier) :
    eval I ⟨[], [], [evalPackage I ⟨[], [], []⟩
        { recording with vocabulary := ⟨[⟨key% "field", true⟩], [], [], []⟩ }]⟩
      (code (idle [.literal 7] [1]) 0 2) [] [parameter, start] = exit .fault :=
  eq_exit_of_exitAt rfl

-- A package in hand at a leading natural out of scope: a fault.
example (start : Val I.carrier) :
    meaning I (.mk (code (idle [] []) 0 1) 0 [] [] []
      [(.mk turning 0 [] [] [] [], [.parameter 0])]) [] [start] =
    exit .fault := eq_exit_of_exitAt rfl

/-! ## What a definition assumes -/

-- A definition whose vocabulary the interpretation's does not hold ends with a fault: its
-- copy of a declaration is what it was checked against.
example : eval I ⟨[], [], []⟩
    { code (.mk [one] 0) with vocabulary := ⟨[⟨key% "field", true⟩], [], [], []⟩ } [] [] =
    exit .fault := rfl

/-! ## What the check of code refuses, and what the interpreter then does

Three rules of the check are of a value that an expression makes, where the interpreter makes
the value whatever its type says: a natural bound at a type of naturals below a bound, a
written sequence shorter than its type, a value of a variant at a case that the type has
not. Each is refused by the check, and the code that reads the value at its type ends with a
fault. So does a body under a package whose reply is of one type where its operation is of
every coin type. The bodies above this section are written with no types, for the interpreter
alone, and are not checked code. -/

/-- A definition over no declaration but the core's. -/
def typed (parameters : List Ty) (statements : List Statement)
    (packages : List PackageSignature := []) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := packages
  signature := ⟨0, parameters, .bool, ⟨[], []⟩⟩
  body := .mk statements 0

def itemAt (table index : Nat) : Statement :=
  .compute .bool (.function Core.sequenceItem.key ⟨[.literal 2], [.bool]⟩ [table, index])

/-- The item of a sequence of two at a natural that is bound below two and is five. -/
def beyond : Def :=
  typed [.sequence .bool (.literal 2)]
    [.compute (.bounded (.literal 2)) (.natural (.literal 5)), itemAt 1 0]
example : beyond.check = .error (.type "natural") := rfl
example (first second : Bool) :
    eval I ⟨[], [], []⟩ beyond [] [.sequence #[.bool first, .bool second]] = exit .fault :=
  eq_exit_of_exitAt (by kernel_rfl)

/-- The item of a sequence that is written with one item at a type of two. -/
def short : Def :=
  typed [.bool, .bounded (.literal 2)]
    [.compute (.sequence .bool (.literal 2)) (.sequence [1]), itemAt 0 1]
example : short.check = .error (.type "length") := rfl
example (value : Bool) (index : Nat) :
    eval I ⟨[], [], []⟩ short [] [.bool value, .nat index] = exit .fault :=
  eq_exit_of_exitAt (by kernel_rfl)

/-- A branch on a value of the fourth case of a variant of one. -/
def fourth : Def :=
  typed [.bool]
    [.compute (.variant [.bool]) (.inject 3 0), .branch .bool .variant 0 [.mk [] 0]]
example : fourth.check = .error (.type "case") := rfl
example (value : Val I.carrier) :
    eval I ⟨[], [], []⟩ fourth [] [value] = exit .fault := eq_exit_of_exitAt (by kernel_rfl)

-- A branch on a natural below a bound is one on a natural: its value is a natural.
example : (typed [.bounded (.literal 3)]
    [.branch .bool .natural 0 [.mk [.compute .bool (.boolean false)] 0,
      .mk [.compute .bool (.boolean true)] 0]]).check = .ok () := rfl
example : eval I ⟨[], [], []⟩ (typed [.bounded (.literal 3)]
    [.branch .bool .natural 0 [.mk [.compute .bool (.boolean false)] 0,
      .mk [.compute .bool (.boolean true)] 0]]) [] [.nat 2] = pure (.bool true) := rfl

-- The package that answers the hearing of a coin with its Boolean state, whatever the type
-- of the coin: its check refuses it, and a body that hears a coin of another type under it
-- ends with a fault.
example : turning.check = .error (.type "reply") := rfl
-- The package that records what is in scope draws a coin of the type of what is sent, which
-- is of data and need be no coin type: its check refuses it too.
example : recording.check = .error (.type "static family") := rfl
example : eval I ⟨[], [], [evalPackage I ⟨[], [], []⟩ turning]⟩
    (code (.mk [.compute .bool (.boolean false),
      .run (.tuple [.bounded (.literal 2), .bool])
        (.mk [.op (.bounded (.literal 2)) Core.getCoin.key ⟨[], [.bounded (.literal 2)]⟩ []] 0)
        0 [] [] 0] 0)) [] [] = exit .fault := eq_exit_of_exitAt rfl

/-! ## A checked package, run

A package whose operations are of every type is checked once for every type, and its meaning
answers an operation at each: the body of the operation runs at the package's naturals and
then the operation's, and at the package's families and then the operation's types. -/

/-- A package that answers a role's hearing of a coin by a sample of the coin's type, and a
private send by a public one of the type that is sent. Its state is passed on. -/
def answering : Package where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := .bool
  uses := [Core.sample.key, Core.send.key]
  operations := [
    (Core.getCoin.key, .mk [
      .op (.parameter 0 []) Core.sample.key ⟨[], [.parameter 0 []]⟩ [],
      .compute (.tuple [.bool, .parameter 0 []]) (.tuple [1, 0])] 0),
    (Core.sendTo.key, .mk [
      .op (.tuple []) Core.send.key ⟨[], [.parameter 0 []]⟩ [0],
      .compute (.tuple [.bool, .tuple []]) (.tuple [2, 0])] 0)]

example : answering.check = .ok () := rfl

def pair : Ty := .tuple [.bool, .bool]

/-- Two coins heard, a Boolean and a pair of Booleans, and the pair sent to the role 1, under
the package. -/
def underAnswering : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := [answering.signature]
  signature := ⟨0, [.bool], .tuple [.tuple [.bool, pair], .bool], [Core.sample.key, Core.send.key]⟩
  body := .mk [
    .run (.tuple [.tuple [.bool, pair], .bool])
      (.mk [
        .op .bool Core.getCoin.key ⟨[], [.bool]⟩ [],
        .op pair Core.getCoin.key ⟨[], [pair]⟩ [],
        .op (.tuple []) Core.sendTo.key ⟨[.literal 0, .literal 1], [pair]⟩ [0],
        .compute (.tuple [.bool, pair]) (.tuple [2, 1])] 0)
      0 [] [] 0] 0

def linkedUnderAnswering : Resolved :=
  .mk underAnswering 0 [] [] [] [(.mk answering 0 [] [] [] [], [])]

example : linkedUnderAnswering.checked vocabulary = true := by decide +kernel

def sampleBool : Operation I := ⟨Core.sample, [], [.bool], rfl, ()⟩
def samplePair : Operation I := ⟨Core.sample, [], [.tuple [.bool, .bool]], rfl, ()⟩
def sayPair (value : Bool × Bool × Unit) : Operation I :=
  ⟨Core.send, [], [.tuple [.bool, .bool]], rfl, (value, ())⟩

-- The package answers the hearing of a coin of each type by a sample of that type, and the
-- private send by a public one of what was sent: the meaning has the nodes of the package's
-- bodies and none of the body's own. The reply of a body is read at the reply type of the
-- operation; the types here are ones at which that reading is a computation on a variable.
example (state : Bool) : meaning I linkedUnderAnswering [] [.bool state] = (do
    let first : Bool ← perform (sampleBool I)
    let second : Bool × Bool × Unit ← perform (samplePair I)
    let _ : Unit ← perform (sayPair I second)
    pure (.tuple [.tuple [.bool first, .tuple [.bool second.1, .bool second.2.1]], .bool state])) := by
  kernel_rfl

-- The law of checked code on it: at every state of the package the run never ends with a
-- fault, performs the two operations that the package uses and no other, and gives the pair
-- of what the body gives and the state.
example (state : Bool) :
    Safe I (keyed I [Core.sample.key, Core.send.key])
      (Reads I (.tuple [.tuple [.bool, .tuple [.bool, .bool]], .bool]))
      (meaning I linkedUnderAnswering [] [.bool state]) :=
  meaning_safe I false linkedUnderAnswering (by decide +kernel) []
    [.bool state] rfl rfl

/-- Under the package, a round for each Boolean of a sequence of two: each round hears a coin,
which the package answers by a sample, and gives the pair of the round's Boolean and the coin.
In a round, value 0 is the state, the empty tuple, and value 1 the round's Boolean. -/
def roundsUnderAnswering : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := [answering.signature]
  signature := ⟨0, [.sequence .bool (.literal 2), .bool],
    .tuple [.tuple [.tuple [], .sequence pair (.literal 2)], .bool],
    [Core.sample.key, Core.send.key]⟩
  body := .mk [
    .compute (.tuple []) (.tuple []),
    .run (.tuple [.tuple [.tuple [], .sequence pair (.literal 2)], .bool])
      (.mk [
        .loop (.tuple [.tuple [], .sequence pair (.literal 2)]) (.literal 2) (.tuple []) 0 [2]
          pair (.mk [
            .op .bool Core.getCoin.key ⟨[], [.bool]⟩ [],
            .compute pair (.tuple [2, 0]),
            .compute (.tuple [.tuple [], pair]) (.tuple [2, 0])] 0)] 0)
      0 [] [] 1] 0

/-- The rounds in hand, under the package that answers them. -/
def linkedRoundsUnderAnswering : Resolved :=
  .mk roundsUnderAnswering 0 [] [] [] [(.mk answering 0 [] [] [] [], [])]

example : linkedRoundsUnderAnswering.checked vocabulary = true := by decide +kernel

-- Each round reads its Boolean of the sequence, and its coin is a sample of the package.
example (first second state : Bool) :
    meaning I linkedRoundsUnderAnswering []
        [.sequence #[.bool first, .bool second], .bool state] = (do
      let one : Bool ← perform (sampleBool I)
      let other : Bool ← perform (sampleBool I)
      pure (.tuple [.tuple [.tuple [], .sequence #[.tuple [.bool first, .bool one],
        .tuple [.bool second, .bool other]]], .bool state])) := by
  kernel_rfl

-- The law of checked code on it: the rounds read the sequence, and at every sequence of two
-- Booleans and every state, that is at values that read at the parameters, the run never ends
-- with a fault, performs only the operations that the package uses, and gives the rounds'
-- pairs and the state.
example (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [] [] [] linkedRoundsUnderAnswering.signature.parameters)
      values) :
    Safe I (keyed I linkedRoundsUnderAnswering.signature.interface.keys)
      (Reads I (linkedRoundsUnderAnswering.signature.result.eval [] [] []))
      (meaning I linkedRoundsUnderAnswering [] values) :=
  meaning_safe I false linkedRoundsUnderAnswering (by decide +kernel) []
    values rfl typed

end DemonstrandumTests.Semantics.Eval
