module

import Quod.Frontend.File
import QuodTests.Description.Sumcheck
import QuodTests.Support.GivenVocabulary
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of the steps of a protocol

What the lines of a protocol give is compared with steps and code that are written by hand. The
code is of the definitions that a choice, a check in place and a collected name are lifted to. The
kernel decides each comparison.
-/

namespace QuodTests.Frontend.Steps

open Quod.Datum Quod.Frontend

/-- The vocabulary of the tests: a field, a kind of oracle message, and one operation. -/
def vocabulary : Vocabulary :=
  { Description.Sumcheck.vocabulary with
    operations := [⟨.declared key% "hash", ⟨0, [.data]⟩, [.parameter 0 []],
      .primitive key% "field"⟩] }

/-- The steps of the last protocol of a module with these lines, what it yields, and the code of
its slots. -/
def stepsGiven (text : List Nat) : Option (List Step × List Nat × List Def) :=
  match readBeside vocabulary ((characters% "module m\n") ++ text) with
  | .error _ => none
  | .ok made => do
    match (← made.protocols.getLast?).linked with
    | some (.mk code _ _ _ slots _ _) =>
      let .mk steps results := code.body
      return (steps, results, slots.map fun | (.mk code _ _ _ _ _, _) => code)
    | none => none

/-- What the decision of the last protocol of a module asks, its last two steps, and the code of
its slots. -/
def asked (text : List Nat) : Option (Interface × List Step × List Def) :=
  match readBeside vocabulary ((characters% "module m\n") ++ text) with
  | .error _ => none
  | .ok made => do
    match (← made.protocols.getLast?).linked with
    | some (.mk code _ _ _ slots _ _) =>
      let .mk steps _ := code.body
      return (code.signature.decisionInterface, steps.drop (steps.length - 2),
        slots.map fun | (.mk code _ _ _ _ _, _) => code)
    | none => none

abbrev field : Ty := .primitive key% "field"
abbrev unit : Ty := .tuple []
abbrev product (left right : Nat) : Expression :=
  .function key% "field.mul" ⟨[], []⟩ [left, right]

/-- Code that asks these operations and declares, of the vocabulary of the tests, what it
mentions. -/
def codeOf (naturals : Nat) (parameters : List Ty) (result : Ty) (statements : List Statement)
    (asks : List OperationKey := []) : Def :=
  Def.least {
    vocabulary := vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨naturals, parameters, result, ⟨asks, []⟩⟩
    body := .mk statements 0 }

/-- The empty tuple that everyone computes last. -/
abbrev closing : Step := .shared (.compute unit (.tuple []))

/-! ## Who computes -/

-- Everyone computes what is public, and a role what the line or the block says.
example : stepsGiven (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a = field::mul(y, y)
    b @P = field::mul(y, y)
    P:
        c = field::mul(b, x)
        d = field::add(c, a)
    e <- send d to V") =
    some ([.shared (.compute field (product 2 2)), .own 0 (.compute field (product 3 3)),
      .own 0 (.compute field (product 0 3)),
      .own 0 (.compute field (.function key% "field.add" ⟨[], []⟩ [0, 2])),
      .send 0 field 0, closing], [0, 0, 0], []) := by kernel_rfl

-- A name that is marked for a public value makes no step, and the name is of the role: the sender
-- of the message need not be said.
example : stepsGiven (characters% "protocol t roles(P, public V)(y: field @all):
    b @P = y
    a <- send b to V") = some ([.send 0 field 2, closing], [0, 0, 0], []) := by kernel_rfl

-- What two roles hold is of both.
example : stepsGiven (characters% "protocol t roles(S, P, public V)(x: field @S) -> z: field @P:
    a <- send x privately to P
    b @P = field::mul(a, a)
    c <- send a from S to all
    return b") =
    some ([.sendTo 0 1 field 2, .own 1 (.compute field (product 0 0)), .send 0 field 1, closing],
      [0, 0, 2, 0], []) := by kernel_rfl

-- What a role samples and asks is its own.
example : stepsGiven (characters% "protocol t roles(P, public V)(x: field @P):
    P:
        r <- sample field
        q <- ask hash<field>(r)
    s @P <- ask hash<field>(q)
    a <- send s to V") =
    some ([.perform 0 field Core.sample.key ⟨[], [field]⟩ [],
      .perform 0 field (.declared key% "hash") ⟨[], [field]⟩ [0],
      .perform 0 field (.declared key% "hash") ⟨[], [field]⟩ [0],
      .send 0 field 0, closing], [0, 0, 0], []) := by kernel_rfl

-- The ports of one holder are a tuple, and so are the results.
example : stepsGiven (characters% "protocol t roles(P, public V)(y: field @all, x: field @P,
        z: bool @all, w: bool @P) -> (p: bool @P, q: field @all, r: field @P):
    return (w, y, x)") =
    some ([.own 0 (.compute .bool (.project 1 1)), .shared (.compute field (.project 3 0)),
      .own 0 (.compute field (.project 3 0)),
      .own 0 (.compute (.tuple [.bool, field]) (.tuple [2, 0])), closing], [3, 1, 0], []) := by
  kernel_rfl

/-! ## The order of the slots is the order in which the first calls are computed -/

/-- What fills the slots of the last protocol of a module with these lines: the name of the
definition, or `none` for one that the text writes in place. -/
def filled (text : List Nat) : Option (List (Option Key)) :=
  match readBeside vocabulary ((characters% "module m
def one<a: nat>(x: field) -> field = given
def two<a: nat, b: nat>(x: field) -> field = given
def holds(x: field) -> bool = given
protocol c roles(P, public V)(x: field @P, y: field @all):
    m <- send x to V

") ++ text) with
  | .error _ => none
  | .ok made => (made.protocols.getLast?).map (·.slots.map (·.name?))

-- Results are computed in the order of the text, whoever holds them.
example : filled (characters% "protocol t roles(P, public V)(x: field @P, y: field @all) -> (
        a: field @P, b: field @all):
    return (one<0>(x), two<0, 0>(y))") = some [some key% "one", some key% "two"] := by kernel_rfl

example : filled (characters% "protocol t roles(P, public V)(x: field @P, y: field @all) -> (
        a: field @all, b: field @P):
    return (two<0, 0>(y), one<0>(x))") = some [some key% "two", some key% "one"] := by kernel_rfl

-- So are the arguments of a call.
example : filled (characters% "protocol t roles(P, public V)(x: field @P, y: field @all):
    () <- c(one<0>(x), two<0, 0>(y))") = some [some key% "one", some key% "two"] := by kernel_rfl

-- What an operation is given is computed before it.
example : filled (characters% "protocol t roles(P, public V)(x: field @P, y: field @all):
    a <- send one<0>(two<0, 0>(x)) to V
    guard @V holds(one<1>(a))
    guard @V not holds(two<1, 1>(a))") =
    some [some key% "two", some key% "one", some key% "holds", none] := by kernel_rfl

-- The definition that collects a name stands after what the body of the loop calls.
example : filled (characters% "protocol t roles(P, public V)(x: field @P, y: field @all):
    for i in 0..2 collect (cs = a):
        a <- send one<i>(x) to V
        guard @V holds(a)
    z = two<0, 0>(y)") =
    some [some key% "one", some key% "holds", none, some key% "two"] := by kernel_rfl

/-! ## Choices and checks are code -/

-- The definition takes the values that the choice reads, in the order in which they were bound.
example : stepsGiven (characters% "protocol t roles(P, public V)(y: field @all, b: bool @P):
    a <- send if b then y else field::mul(y, y) to V") =
    some ([.own 0 (.call field 0 [] [2, 1]), .send 0 field 0, closing], [0, 0, 0],
      [codeOf 0 [field, .bool] field [.branch field .boolean 0
        [.mk [.compute field (product 1 1)] 0, .mk [] 1]]]) := by kernel_rfl

-- Its static naturals are those of the protocol. A part is taken inside.
example : stepsGiven (characters% "protocol t<n: nat> roles(P, public V)(y: field @all,
        b: bool @all, x: field @P):
    a <- send x to V
    guard @V b or a == y") =
    some ([.send 0 field 1, .tell 0 [.parameter 0] [3, 0], closing], [0, 0, 0],
      [codeOf 1 [.tuple [field, .bool], field] .bool [.compute .bool (.project 1 1),
        .branch .bool .boolean 0 [
          .mk [.compute field (.project 2 0),
            .compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [2, 0])] 0,
          .mk [] 0]]]) := by kernel_rfl

-- A check in place may ask, and then the description says that its decision asks.
example : asked (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    w <- send [x, x] to V as oracle codeword<2, field>
    at <- draw index<2> from V to P
    guard @V:
        read <- ask codeword::query<2, field>(w, at)
        return read == y") =
    some (⟨[.ofKind key% "codeword" .query], []⟩, [.tell 0 [] [5, 1, 0], closing],
      [codeOf 0 [field, Description.Sumcheck.handle, .bounded (.literal 2)] .bool [
        .op field (.ofKind key% "codeword" .query) ⟨[.literal 2], [field]⟩ [1, 0],
        .compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [0, 3])]
        [.ofKind key% "codeword" .query]]) := by
  kernel_rfl

-- In a loop the static naturals are also the rounds done and the rounds left. A check in place is
-- a definition of its statements, and a collected name is taken out of the transcripts by another.
example : stepsGiven (characters% "protocol t<n: nat> roles(P, public V)(ys: [field; n] @all,
        x: field @P):
    for i in 0..n collect (cs = c):
        a <- send field::mul(ys[i], x) to V
        c <- draw index<n - i> from V to P
        guard @V:
            k = i
            return a == ys[i] and k == i") =
    some ([
      .loop (.parameter 0) [] [2] (.mk [
        .own 0 (.compute field (product 0 2)), .send 0 field 0,
        .coin 1 (.bounded ((Size.index 1).add (.literal 1))),
        .tell 0 [.parameter 0, .index 0, .index 1] [3, 1]] []),
      .shared (.call (.sequence (.bounded ((Size.index 1).add (.literal 1))) (.parameter 0)) 1
        [.parameter 0] [0]), closing], [0, 0, 0],
      [codeOf 3 [field, field] .bool [
        .compute .nat (.natural (.parameter 1)),
        .compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [1, 2]),
        .branch .bool .boolean 0 [.mk [] 0, .mk [
          .compute .nat (.natural (.parameter 1)),
          .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [2, 0])] 0]],
      codeOf 1 [.sequence (.tuple [field, .bounded ((Size.index 1).add (.literal 1))])
          (.parameter 0)] (.sequence (.bounded ((Size.index 1).add (.literal 1))) (.parameter 0)) [
        .compute unit (.tuple []),
        .loop (.tuple [unit, .sequence (.bounded ((Size.index 1).add (.literal 1))) (.parameter 0)])
          (.parameter 0) unit 0 [1] (.bounded ((Size.index 1).add (.literal 1))) (.mk [
            .compute (.bounded ((Size.index 1).add (.literal 1))) (.project 1 1),
            .compute (.tuple [unit, .bounded ((Size.index 1).add (.literal 1))])
              (.tuple [1, 0])] 0),
        .compute (.sequence (.bounded ((Size.index 1).add (.literal 1))) (.parameter 0))
          (.project 0 1)]]) := by kernel_rfl

/-! ## Loops in loops -/

-- The inner loop reads the item of the outer round, and the outer one carries a value of the
-- prover and a public one. A part of a message is collected.
example : (stepsGiven (characters% "protocol t<n: nat> roles(P, public V)(
        rows: [[field; n]; 2] @P, y: field @all) -> z: field @all:
    mut s = y
    mut k @P = y
    for i in 0..2 carry (s: field) collect (coins = c):
        row @P = rows[i]
        for j in 0..n collect (said = u):
            (u, _) <- send (row[j], k) to V
            P:
                k := field::mul(k, row[j])
        c <- draw field from V to P
        for j in 0..n:
            guard @V said[j] == c
        s := field::add(s, c)
    return s")).map (fun (steps, results, _) => (steps, results)) =
    some ([
      .loop (.literal 2) [⟨.everyone, field, 2⟩, ⟨.roles [0], field, 2⟩] [1] (.mk [
        .loop (.parameter 0) [⟨.roles [0], field, 0⟩] [2] (.mk [
          .own 0 (.compute (.tuple [field, field]) (.tuple [1, 0])),
          .send 0 (.tuple [field, field]) 0,
          .own 0 (.compute field (product 2 3))] [0]),
        .shared (.call (.sequence field (.parameter 0)) 0
          [.parameter 0, .index 0, .index 1] [0]),
        .coin 1 field,
        .loop (.parameter 0) [] [1] (.mk [
          .tell 1 [.parameter 0, .index 2, .index 3, .index 0, .index 1] [1, 0]] []),
        .shared (.compute field (.function key% "field.add" ⟨[], []⟩ [6, 1]))] [0, 5]),
      .shared (.call (.sequence field (.literal 2)) 2 [.parameter 0] [0]), closing],
      [4, 0, 0]) := by kernel_rfl

-- A call in a loop: its public result is carried by everyone and the prover's by the prover. The
-- verifier has no port here, and gives the call the empty tuple that it starts with.
example : (stepsGiven (characters% "protocol c<k: nat> roles(P, public V)(ys: [field; k] @all,
        x: field @P) -> (r: field @all, w: field @P):
    a <- send x to V
    return (a, x)

protocol t<n: nat> roles(P, public V)(y: field @all, x: field @P) -> z: field @all:
    mut s = y
    mut w @P = x
    for i in 0..n:
        pair = [s, y]
        (r, v) <- c<2>(pair, w)
        s := r
        P:
            w := v
    return s")) =
    some ([
      .loop (.parameter 0) [⟨.everyone, field, 2⟩, ⟨.roles [0], field, 1⟩] [] (.mk [
        .shared (.compute (.sequence field (.literal 2)) (.sequence [1, 4])),
        .invoke 0 [.literal 2] [0, 1] 0 [1, 3] field [field, unit] (.tuple [field])] [2, 1]),
      closing], [3, 0, 0], []) := by kernel_rfl

/-! ## What the text does not name

A role that is called and for which the text has no argument starts with an empty tuple. Which one
it is does not depend on the values that the text names. -/

-- Nobody but the prover has a port: the claim and the verifier's value are the empty tuples of the
-- head, and not the value of `e`.
example : stepsGiven (characters% "protocol c roles(P, public V)(x: field @P):
    a <- send x to V

protocol t roles(P, public V)(x: field @P):
    e = ()
    () <- c(x)") =
    some ([.shared (.compute unit (.tuple [])),
      .invoke 0 [] [0, 1] 3 [2, 1] unit [unit, unit] (.tuple [field]), closing],
      [0, 0, 0], []) := by kernel_rfl

-- A role that has a port computes the empty tuple.
example : stepsGiven (characters% "protocol c roles(P, public V)(x: field @P):
    a <- send x to V

protocol t roles(P, public V)(x: field @P, k: bool @V, y: field @all):
    e = ()
    () <- c(x)") =
    some ([.shared (.compute unit (.tuple [])), .shared (.compute unit (.tuple [])),
      .own 1 (.compute unit (.tuple [])),
      .invoke 0 [] [0, 1] 1 [4, 0] unit [unit, unit] (.tuple [field]), closing],
      [0, 0, 0], []) := by kernel_rfl

/-! ## The records of a protocol that is called

What the roles of a protocol do is done by who plays them, so the records of the protocol that
calls hold it. The check of the datum refuses the call where a record is left out. -/

/-- A protocol that sends in private and whose decision asks, and one that calls it. -/
abbrev recorded : List Nat := characters% "module m
def spot(w: Oracle<codeword<2, field>>, at: index<2>) -> bool:
    read <- ask codeword::query<2, field>(w, at)
    return read == read

protocol c roles(S, P, public V)(x: field @S):
    a <- send x privately to P
    w <- send [a, a] from P to all as oracle codeword<2, field>
    at <- draw index<2> from V to all
    guard @V spot(w, at)

protocol t roles(A, B, public V)(x: field @B):
    () <- c(x) roles (S = B, P = A)
"

example : (valueOf (·.protocols.map fun found => (found.code.signature.roles.map (·.tells),
      found.code.signature.decisionInterface, found.linked.isSome))
    (readBeside vocabulary recorded)) =
    some [([[1], [], []], ⟨[.ofKind key% "codeword" .query], []⟩, true),
      ([[], [0], []], ⟨[.ofKind key% "codeword" .query], []⟩, true)] := by kernel_rfl

end QuodTests.Frontend.Steps
