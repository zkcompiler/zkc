module

public import Quod.Description.Check
public import Quod.Description.Demand
public import QuodTests.Description.Thread
import QuodTests.Support.KernelRfl

/-!
# A test of degree by folding, with two oracle messages

The shape of a low-degree test by folding, at the smallest sizes. The prover sends a vector of
four Booleans as an oracle message of the kind `codeword`; the verifier draws a Boolean
challenge; the prover sends the folded vector of two, whose item `i` is
`first[i] xor (challenge and first[i + 2])`, as a second oracle message, and the folded
vector's first item in plain; the verifier draws a position below two. The decision is told a
check that queries the first message at the position and at the position plus two and the
second message at the position, and checks the folding relation there. The plain value is
heard and checked by nothing.

The vocabulary declares no primitive type. A position of the vector of four is made from a
position of the vector of two by two functions of the vocabulary, the same position and the
position plus two: no expression of the language makes a natural below a bound, so a function
does. Exclusive or, conjunction and equality of Booleans are branches.
-/

namespace QuodTests.Description.Folding

open Quod.Datum

@[expose] public section

/-! ## The vocabulary -/

/-- A vector of Booleans of a length. -/
def vector (length : Nat) : Ty := .sequence .bool (.literal length)

/-- The static arguments of a codeword of Booleans of a length. -/
def statics (length : Nat) : StaticArgs := ⟨[.literal length], [.bool]⟩

/-- The handle of a codeword of Booleans of a length. -/
def handle (length : Nat) : Ty := .handle key% "codeword" [.literal length] [.bool]

/-- A position below a length. -/
def position (length : Nat) : Ty := .bounded (.literal length)

/-- The send and the query of a codeword. -/
def send : OperationKey := .ofKind key% "codeword" .send
def query : OperationKey := .ofKind key% "codeword" .query

/-- A position of the folded vector as the same position of the vector of four. -/
def lower : FunctionDecl :=
  QuodTests.Description.Thread.function key% "position.lower" [position 2] (position 4)

/-- A position of the folded vector as the position two further in the vector of four. -/
def upper : FunctionDecl :=
  QuodTests.Description.Thread.function key% "position.upper" [position 2] (position 4)

/-- The two functions of positions and the kind of a codeword; no primitive type. -/
def vocabulary : Vocabulary where
  types := []
  functions := [lower, upper]
  operations := []
  kinds := [QuodTests.Description.Thread.codeword]

/-! ## Booleans by branches

Each is a statement where it stands: its positions are of the values before it. -/

/-- The item of a vector of Booleans at a position that is known statically, with the number
of items after it. -/
def itemOf (index after vector : Nat) : Expression :=
  .function Core.sequenceGet.key ⟨[.literal index, .literal after], [.bool]⟩ [vector]

/-- The item of a vector, bound. -/
def item (index after vector : Nat) : Statement :=
  .compute .bool (itemOf index after vector)

/-- `left && right`. -/
def conjunction (left right : Nat) : Statement :=
  .branch .bool .boolean left [.mk [.compute .bool (.boolean false)] 0, .mk [] right]

/-- `!value`. -/
def negation (value : Nat) : Statement :=
  .branch .bool .boolean value
    [.mk [.compute .bool (.boolean true)] 0, .mk [.compute .bool (.boolean false)] 0]

/-- The value at `whenFalse` or the value at `whenTrue`, as a Boolean selects. -/
def select (subject whenFalse whenTrue : Nat) : Statement :=
  .branch .bool .boolean subject [.mk [] whenFalse, .mk [] whenTrue]

/-! ## The two definitions that the description calls -/

/-- The prover's fold of the vector of four at the challenge: item `i` is
`first[i] xor (challenge and first[i + 2])`. The parameters are the vector and the challenge,
the challenge nearest. -/
def fold : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [vector 4, .bool], vector 2, ⟨[], []⟩⟩
  body := .mk [
    item 0 3 1,           -- first[0]
    item 1 2 2,           -- first[1]
    item 2 1 3,           -- first[2]
    item 3 0 4,           -- first[3]
    conjunction 4 1,      -- challenge and first[2]
    conjunction 5 1,      -- challenge and first[3]
    negation 5,           -- not first[0]
    select 2 6 0,         -- first[0] xor (challenge and first[2])
    negation 6,           -- not first[1]
    select 3 7 0,         -- first[1] xor (challenge and first[3])
    .compute (vector 2) (.sequence [2, 0])] 0

/-- The told check: of the first handle, the challenge, the second handle and the position, the
last nearest, whether `second[p] = first[p] xor (challenge and first[p + 2])`. It queries the
first message twice and the second once. -/
def check : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [handle 4, .bool, handle 2, position 2], .bool, ⟨[query], []⟩⟩
  body := .mk [
    .compute (position 4) (.function key% "position.lower" ⟨[], []⟩ [0]),
    .compute (position 4) (.function key% "position.upper" ⟨[], []⟩ [1]),
    .op .bool query (statics 4) [5, 1],   -- first[p]
    .op .bool query (statics 4) [6, 1],   -- first[p + 2]
    .op .bool query (statics 2) [5, 4],   -- second[p]
    conjunction 7 1,                      -- challenge and first[p + 2]
    negation 3,                           -- not first[p]
    select 1 4 0,                         -- the folded item
    negation 3,                           -- not second[p]
    select 1 0 4] 0                       -- second[p] equals the folded item

/-! ## The description -/

/-- The prover: its witness is the vector of four; it sends codewords and a plain value. -/
def prover : Role := ⟨false, vector 4, Core.unit, ⟨[], []⟩, [.fixed send, .fixed Core.send.key], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, Core.unit, Core.unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- The public transcript: the first handle, the challenge, the second handle, the plain value
and the position. -/
def transcript : Ty := .tuple [handle 4, .bool, handle 2, .bool, position 2]

/-- The steps. At the start the values in scope are the claim (2), the prover's vector (1) and
the verifier's empty witness (0). -/
def steps : List Step := [
  .sendOracle 0 key% "codeword" (statics 4) 1,
  .coin 1 .bool,
  .own 0 (.call (vector 2) 1 [] [3, 0]),
  .sendOracle 0 key% "codeword" (statics 2) 0,
  .own 0 (.compute .bool (itemOf 0 1 1)),
  .send 0 .bool 0,
  .coin 1 (position 2),
  .tell 0 [] [6, 5, 3, 0],
  .shared (.compute Core.unit (.tuple []))]

/-- The test of degree by folding. -/
def folding : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [check.signature, fold.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [prover, verifier]
    claim := Core.unit
    output := Core.unit
    transcript := transcript
    decisionInterface := ⟨[query], []⟩ }
  body := .mk steps [0, 0, 0]

/-- The description linked with its check and its fold. -/
def linked : ResolvedDescription :=
  .mk folding 0 [] [] [(.mk check 0 [] [] [] [], []), (.mk fold 0 [] [] [] [], [])] [] []

/-! ## What the tests expect, written from the folds -/

/-- The layout: each step with what it binds, by whom it is held, and what it puts on the
public transcript. -/
def layout : Layout where
  start := [⟨.roles [1], Core.unit⟩, ⟨.roles [0], vector 4⟩, ⟨.everyone, Core.unit⟩]
  body := .mk [
    .node (.sendOracle 0 key% "codeword" (statics 4) 1) [⟨.everyone, handle 4⟩] [handle 4] [],
    .node (.coin 1 .bool) [⟨.everyone, .bool⟩] [.bool] [],
    .node (.own 0 (.call (vector 2) 1 [] [3, 0])) [⟨.roles [0], vector 2⟩] [] [],
    .node (.sendOracle 0 key% "codeword" (statics 2) 0) [⟨.everyone, handle 2⟩] [handle 2] [],
    .node (.own 0 (.compute .bool (itemOf 0 1 1))) [⟨.roles [0], .bool⟩] [] [],
    .node (.send 0 .bool 0) [⟨.everyone, .bool⟩] [.bool] [],
    .node (.coin 1 (position 2)) [⟨.everyone, position 2⟩] [position 2] [],
    .node (.tell 0 [] [6, 5, 3, 0]) [] [] [],
    .node (.shared (.compute Core.unit (.tuple []))) [⟨.everyone, Core.unit⟩] [] []] [0, 0, 0]

/-- The view of no role, which the decision folds: it hears both handles and the plain value,
is given both coins, and is told the check. -/
def observer : View :=
  ⟨[Core.unit], .mk [
    .hearHandle key% "codeword" (statics 4),
    .given .bool,
    .hearHandle key% "codeword" (statics 2),
    .hear .bool,
    .given (position 2),
    .check 0 [] [4, 3, 2, 0],
    .shared (.compute Core.unit (.tuple []))] [0]⟩

/-- The prover's view: it says both handles and the plain value, and folds. -/
def proverView : View :=
  ⟨[vector 4, Core.unit], .mk [
    .sayHandle key% "codeword" (statics 4) 0,
    .given .bool,
    .own (.call (vector 2) 1 [] [2, 0]),
    .sayHandle key% "codeword" (statics 2) 0,
    .own (.compute .bool (itemOf 0 1 1)),
    .say .bool 0,
    .given (position 2),
    .check 0 [] [6, 5, 3, 0],
    .shared (.compute Core.unit (.tuple []))] [0, 0]⟩

/-- The verifier's view: as the view of no role, with its coins drawn and its witness held. -/
def verifierView : View :=
  ⟨[Core.unit, Core.unit], .mk [
    .hearHandle key% "codeword" (statics 4),
    .draw .bool,
    .hearHandle key% "codeword" (statics 2),
    .hear .bool,
    .draw (position 2),
    .check 0 [] [4, 3, 2, 0],
    .shared (.compute Core.unit (.tuple []))] [0, 0]⟩

/-- The view of both roles: the steps of the description in its own positions. -/
def bothView : View :=
  ⟨[Core.unit, vector 4, Core.unit], .mk [
    .sayHandle key% "codeword" (statics 4) 1,
    .draw .bool,
    .own (.call (vector 2) 1 [] [3, 0]),
    .sayHandle key% "codeword" (statics 2) 0,
    .own (.compute .bool (itemOf 0 1 1)),
    .say .bool 0,
    .draw (position 2),
    .check 0 [] [6, 5, 3, 0],
    .shared (.compute Core.unit (.tuple []))] [0, 0, 0]⟩

/-- The hearer: a handle heard, a coin drawn, a handle heard, a value heard, a coin drawn. -/
def hearer : List Hears :=
  [.hearHandle key% "codeword" (statics 4), .draw .bool, .hearHandle key% "codeword" (statics 2),
    .hear .bool, .draw (position 2)]

/-- The hearer's program, given the claim: a receive of a kind for each handle, a coin for each
draw, a receive for the plain value, and the transcript. -/
def hearerProgram : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [check.signature, fold.signature]
  packages := []
  signature := ⟨0, [Core.unit], transcript,
    ⟨[.ofKind key% "codeword" .receive, Core.receive.key, Core.coin.key], []⟩⟩
  body := .mk [
    .op (handle 4) (.ofKind key% "codeword" .receive) (statics 4) [],
    .op .bool Core.coin.key ⟨[], [.bool]⟩ [],
    .op (handle 2) (.ofKind key% "codeword" .receive) (statics 2) [],
    .op .bool Core.receive.key ⟨[], [.bool]⟩ [],
    .op (position 2) Core.coin.key ⟨[], [position 2]⟩ [],
    .compute transcript (.tuple [4, 3, 2, 1, 0])] 0

/-- The decision's program, of the claim and the transcript: it reads the five entries, calls
the check on the two handles, the challenge and the position, and rejects where it is false. -/
def decisionProgram : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [check.signature, fold.signature]
  packages := []
  signature := ⟨0, [Core.unit, transcript], Core.unit, ⟨[query], []⟩⟩
  body := .mk [
    .compute (handle 4) (.project 0 0),
    .compute .bool (.project 1 1),
    .compute (handle 2) (.project 2 2),
    .compute .bool (.project 3 3),
    .compute (position 2) (.project 4 4),
    .call .bool 0 [] [4, 3, 2, 0],
    .branch Core.unit .boolean 0 [ending .reject Core.unit, .mk [.compute Core.unit (.tuple [])] 0],
    .compute Core.unit (.tuple [])] 0

/-! ## Typing and the layout -/

example : vocabulary.check = .ok () := by decide +kernel
example : fold.check = .ok () := by decide +kernel
example : check.check = .ok () := by decide +kernel
example : folding.typed = .ok () := by decide +kernel
example : folding.layout = .ok layout := by kernel_rfl

-- The joint check, which also checks the program of each role and the decision, and the
-- public-coin condition: the verifier hears and draws, and the decision only queries.
example : folding.check = .ok () := by decide +kernel
example : folding.publicCoin = true := by decide +kernel
-- The program of each group, the hearer's and the decision's are checked code.
example : [project folding [], project folding [0], project folding [1], project folding [0, 1],
    ((Request.hear true).generate folding).map (·.code), decision folding].map checkGiven =
      List.replicate 6 (.ok ()) := by decide +kernel

/-- The static arguments of the queries of a body, in order. -/
def queriesOf : Body → List StaticArgs
  | .mk statements _ => statements.filterMap fun
    | .op _ key statics _ => if key == query then some statics else none
    | _ => none

-- The check queries the first message twice and the second once.
example : queriesOf check.body = [statics 4, statics 4, statics 2] := by decide +kernel

/-! ## The views and the transcript type -/

example : folding.view [] = .ok observer := by kernel_rfl
example : folding.view [0] = .ok proverView := by kernel_rfl
example : folding.view [1] = .ok verifierView := by kernel_rfl
example : folding.view [0, 1] = .ok bothView := by kernel_rfl

-- Every view gives the transcript of the signature.
example : [observer, proverView, verifierView, bothView].map View.transcript =
    List.replicate 4 transcript := by kernel_rfl

/-! ## The hearer and its erasure -/

example : folding.hearer = .ok hearer := by kernel_rfl
example : verifierView.erase folding.protocols = .ok hearer := by kernel_rfl
example : Hears.transcript hearer = transcript := by kernel_rfl
-- The hearer does not read its claim.
example : Hears.readsClaim hearer = false := by decide +kernel

/-! ## The generated code of the hearer and of the decision -/

example : ((Request.hear true).generate folding).map (·.code) = .ok hearerProgram := by
  kernel_rfl
example : folding.signature.hearer true = hearerProgram.signature := by kernel_rfl
example : decision folding = .ok decisionProgram := by kernel_rfl

-- Without its claim the hearer has the same steps, of no parameter.
example : ((Request.hear false).generate folding).map (·.code.body) =
    .ok (.mk [
      .op (handle 4) (.ofKind key% "codeword" .receive) (statics 4) [],
      .op .bool Core.coin.key ⟨[], [.bool]⟩ [],
      .op (handle 2) (.ofKind key% "codeword" .receive) (statics 2) [],
      .op .bool Core.receive.key ⟨[], [.bool]⟩ [],
      .op (position 2) Core.coin.key ⟨[], [position 2]⟩ [],
      .compute transcript (.tuple [4, 3, 2, 1, 0])] 0) := by kernel_rfl

/-! ## The demand of coins

A handle heard closes a run as a plain value does: the challenge is one run, the position
another. -/

/-- The count of each type, the widest run and the runs. -/
def counts (demand : Option Demand) : Option (List Nat × Nat × Nat) :=
  demand.map fun demand => (demand.each.map (·.2), demand.widest, demand.runs)

example : counts (linked.demand []) = some ([1, 1], 1, 2) := by decide +kernel
example : ((linked.demand []).map fun demand =>
    demand.each.map fun (type, _) => (type.same .bool, type.same (.bounded 2))) =
    some [(true, false), (false, true)] := by decide +kernel

/-! ## Refusals that concern an oracle message

Each refusal is asserted by its rule, beside a description that differs from it in the one
place and is accepted. -/

/-- The description over other steps and another transcript, with the roles' records given. -/
def over (steps : List Step) (wire : Ty := transcript) (roles : List Role := [prover, verifier]) :
    Description :=
  { folding with
    signature := { folding.signature with transcript := wire, roles }
    body := .mk steps [0, 0, 0] }

/-- The closing step: the empty tuple, computed by every role. -/
def closing : Step := .shared (.compute Core.unit (.tuple []))

example : over steps = folding := rfl

/-! ### A query of a handle that is not yet heard

A told check reads what is bound before it. Here the position is drawn before the second
message is sent, and the check is told either after the second message or before it; before
it, the place of the second handle holds no handle. -/

/-- The position drawn before the second message is sent; the check told after the second
message, or before it at the values that `before` names. -/
def early (before : Option (List Nat)) : Description :=
  over ([.sendOracle 0 key% "codeword" (statics 4) 1, .coin 1 .bool,
      .own 0 (.call (vector 2) 1 [] [3, 0]), .coin 1 (position 2)] ++
    (match before with
      | some named => [.tell 0 [] named, .sendOracle 0 key% "codeword" (statics 2) 1]
      | none => [.sendOracle 0 key% "codeword" (statics 2) 1, .tell 0 [] [4, 3, 0, 1]]) ++
    [.own 0 (.compute .bool (itemOf 0 1 2)), .send 0 .bool 0, closing])
    (.tuple [handle 4, .bool, position 2, handle 2, .bool])

-- Told after the second message: accepted.
example : (early none).typed = .ok () := by decide +kernel
-- Told before it, at the place of the second handle stands the prover's folded vector, which
-- no reader of the check holds.
example : (early (some [3, 2, 1, 0])).typed =
    .error (.role "a value that the role does not hold") := by
  decide +kernel
-- Told before it, naming the one handle heard in the place of the second: a handle of another
-- length is another type.
example : (early (some [3, 2, 3, 0])).typed = .error (.type "arguments") := by decide +kernel

/-! ### A query by a role that may not read it -/

-- The decision may query only where its interface has the query: without it, the told check,
-- which queries, is refused.
example :
    { folding with signature := { folding.signature with decisionInterface := ⟨[], []⟩ } }.typed =
    .error (.role "interface") := by decide +kernel

/-- The steps of the description with a query of the first message at the position, made a
position of the vector of four, in steps of a role of its own, before the check is told. -/
def ownQuery (role : Nat) : List Step :=
  (steps.take 7) ++ [
    .own role (.compute (position 4) (.function key% "position.lower" ⟨[], []⟩ [0])),
    .perform role .bool query (statics 4) [7, 0],
    .tell 0 [] [8, 7, 5, 2], closing]

/-- A role's record with the query among its own operations, or not. -/
def reading (role : Role) (reads : Bool) : Role :=
  { role with own := ⟨if reads then [query] else [], []⟩ }

-- The prover queries in a step of its own only where its record has the query.
example : (over (ownQuery 0) (roles := [reading prover true, verifier])).typed = .ok () := by
  decide +kernel
example : (over (ownQuery 0) (roles := [reading prover false, verifier])).typed =
    .error (.role "operation") := by decide +kernel
-- So does the verifier; where its record has the query, the description is typed and the
-- verifier's own step has no hearer.
example : (over (ownQuery 1) (roles := [prover, reading verifier false])).typed =
    .error (.role "operation") := by decide +kernel
example : (over (ownQuery 1) (roles := [prover, reading verifier true])).typed = .ok () := by
  decide +kernel
example : (over (ownQuery 1) (roles := [prover, reading verifier true])).hearer =
    .error (.role "a step of the verifier's own") := by kernel_rfl

/-! ### A position out of range

A position is typed below the length of the message that it is a position of: the check of a
told check's code refuses a position of the other message. -/

/-- The told check with its third query at `index`, of the second message. -/
def checkAt (index : Nat) : Def :=
  { check with
    body := match check.body with
      | .mk statements result =>
        .mk (statements.set 4 (.op .bool query (statics 2) [5, index])) result }

example : checkAt 4 = check := by kernel_rfl
-- The position of the vector of four, at the second message, of two.
example : (checkAt 3).check = .error (.type "arguments") := by decide +kernel
-- The drawn position, below two, at the first message, of four.
example : { check with
      body := match check.body with
        | .mk statements result =>
          .mk (statements.set 2 (.op .bool query (statics 4) [5, 2])) result }.check =
    .error (.type "arguments") := by decide +kernel

/-! ### Who sends an oracle message -/

-- A role sends a message of a kind only where its record says the send of the kind.
example : (over steps (roles := [{ prover with says := [.fixed Core.send.key] }, verifier])).typed =
    .error (.role "operation") := by decide +kernel

/-- The verifier sends a codeword of its own witness. -/
def verifierSends : Description :=
  over [.sendOracle 1 key% "codeword" (statics 4) 0, closing] (.tuple [handle 4])
    [prover, { verifier with witness := vector 4, says := [Core.coin.key, .fixed send] }]

-- Typed, and the verifier's view has no hearer: a hearer only hears and draws.
example : verifierSends.typed = .ok () := by decide +kernel
example : verifierSends.hearer = .error (.role "a value that the verifier says") := by
  kernel_rfl

end

end QuodTests.Description.Folding
