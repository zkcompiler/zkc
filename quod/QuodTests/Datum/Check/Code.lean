module

public import Quod.Datum.Check.Code
public import Quod.Description.Project
public import QuodTests.Datum.Instance

/-!
The check of code. The definitions of the tests, and every program and decision that
projection gives the test descriptions, are checked code. Then for each rule a definition
that the rule refuses, beside one that differs in that alone and is accepted; then packages,
and code in hand.
-/

namespace QuodTests.Datum.Check.Code

open Quod.Datum QuodTests.Description QuodTests.Description.Thread
open QuodTests.Datum.Instance (batchQuery caller ofOne queryCodeword asks constant
  checkUnderBatch callerUnderPairs)

/-! ## The code of the tests -/

example : [Thread.check, proverProgram, verifierProgram, schnorrDecision, iterate, halve,
    roundsVerifier, roundsDecision, outerDecision, Instance.check, batchQuery, caller,
    ofOne [queryCodeword] asks, ofOne [] constant].all (passed ·.check) = true := by
  decide +kernel

/-- Whether a description has a program for the roles and it is checked code. -/
def programChecked (description : Description) (roles : List Nat) : Bool :=
  match project description roles with
  | .ok program => passed program.check
  | .error _ => false

/-- Whether a description has a decision and it is checked code. -/
def decisionChecked (description : Description) : Bool :=
  match decision description with
  | .ok code => passed code.check
  | .error _ => false

example : [schnorr, rounds, outer].all (fun description =>
    [[], [0], [1], [0, 1]].all (programChecked description) && decisionChecked description) =
      true := by decide +kernel
example : [watched, alone].all (fun description =>
    [[], [0], [1], [2], [0, 1], [0, 1, 2]].all (programChecked description) &&
      decisionChecked description) = true := by decide +kernel
example : ([[0], [1]].all (programChecked Instance.test) && decisionChecked Instance.test) =
    true := by decide +kernel

/-! ## A definition over the vocabulary of the three-move protocol -/

/-- A definition of statements, with the last value its result unless `last` says another. -/
def over (parameters : List Ty) (result : Ty) (statements : List Statement) (last : Nat := 0)
    (interface : Interface := ⟨[], []⟩) (naturals : Nat := 0) (slots : List Signature := [])
    (packages : List PackageSignature := []) (families : List FamilySignature := []) : Def where
  vocabulary := vocabulary
  families := families
  interfaces := []
  slots := slots
  packages := packages
  signature := ⟨naturals, parameters, result, interface⟩
  body := .mk statements last

def generator : Statement := .compute group (.function key% "group.generator" noStatics [])
def nothing : Statement := .compute unit (.tuple [])

/-! ### A function -/

example : (over [group, field] group
    [.compute group (.function key% "group.exp" noStatics [1, 0])]).check = .ok () := rfl
-- A position that is not in scope, and arguments of other types than the declared.
example : (over [group, field] group
    [.compute group (.function key% "group.exp" noStatics [1, 9])]).check =
      .error (.type "arguments") := rfl
example : (over [group, field] group
    [.compute group (.function key% "group.exp" noStatics [0, 1])]).check =
      .error (.type "arguments") := rfl
-- The binder's type is the declared result.
example : (over [] field [.compute field (.function key% "group.generator" noStatics [])]).check =
    .error (.type "result") := rfl
-- A key with no declaration in scope.
example : (over [] group [.compute group (.function key% "group.unit" noStatics [])]).check =
    .error (.undeclared key% "group.unit") := rfl
-- Static arguments of another number than declared.
example : (over [] group
    [.compute group (.function key% "group.generator" ⟨[.literal 1], []⟩ [])]).check =
      .error (.scope "static naturals") := rfl
example : (over [] group
    [.compute group (.function key% "group.generator" ⟨[], [.bool]⟩ [])]).check =
      .error (.scope "static families") := rfl
-- A core function at its static arguments: the item of a sequence at a position of the run,
-- and at a written position, where the item's type is the family's at that position.
example : (over [.sequence field (.literal 2), .bounded (.literal 2)] field
    [.compute field (.function Core.sequenceItem.key ⟨[.literal 2], [field]⟩ [1, 0])]).check =
      .ok () := rfl
example : (over [.sequence field (.literal 2), .bounded (.literal 2)] field
    [.compute field (.function Core.sequenceItem.key ⟨[.parameter 0], [field]⟩ [1, 0])]).check =
      .error (.scope "static natural") := rfl
example : (over [.sequence (.bounded (.index 0)) (.literal 2)] (.bounded (.literal 1))
    [.compute (.bounded (.literal 1)) (.function Core.sequenceGet.key
      ⟨[.literal 2, .literal 1], [.bounded (.index 0)]⟩ [0])]).check = .ok () := rfl
example : (over [.sequence (.bounded (.index 0)) (.literal 2)] (.bounded (.literal 0))
    [.compute (.bounded (.literal 0)) (.function Core.sequenceGet.key
      ⟨[.literal 2, .literal 1], [.bounded (.index 0)]⟩ [0])]).check =
        .error (.type "result") := rfl
-- A family is written in scope under its own arguments, and no more.
example : (over [.sequence (.bounded (.index 0)) (.literal 2)] (.bounded (.literal 1))
    [.compute (.bounded (.literal 1)) (.function Core.sequenceGet.key
      ⟨[.literal 2, .literal 1], [.bounded (.index 1)]⟩ [0])]).check =
        .error (.type "static family") := rfl
-- A function that only a statement may read is called by code that only a statement reads.
def secret : Vocabulary :=
  ⟨[⟨key% "field", true⟩], [⟨key% "field.log", ⟨0, []⟩, [field], field, false, true⟩], [], []⟩
def logarithm : Def :=
  { over [field] field [.compute field (.function key% "field.log" noStatics [0])] with
    vocabulary := secret }
example : logarithm.check true = .ok () := rfl
example : logarithm.check = .error (.role "statement only") := rfl

/-! ### The result of a body, and the definition's own signature -/

example : (over [] field [generator]).check = .error (.type "result") := rfl
example : (over [] group [generator] 4).check = .error (.scope "result") := rfl
example : (over [.bounded (.parameter 0)] unit [nothing]).check = .error (.scope "signature") := rfl
example : (over [] unit [nothing] 0 ⟨[], [0]⟩).check = .error (.scope "signature") := rfl
example : (over [] unit [nothing] 0 ⟨[], []⟩ 0 [⟨0, [.bounded (.parameter 0)], field, ⟨[], []⟩⟩]).check =
    .error (.scope "slot") := rfl
example : (over [] unit [nothing] 0 ⟨[], []⟩ 0 []
    [⟨0, [], .bounded (.parameter 0), [], ⟨[], []⟩⟩]).check = .error (.scope "package") := rfl
-- A binder's type is in scope where it is written.
example : (over [.bool] (.bounded (.parameter 0))
    [.compute (.bounded (.parameter 0)) (.recast .bool 0)]).check = .error (.scope "signature") := rfl
example : (over [.bool] .bool [.compute (.bounded (.parameter 0)) (.recast .bool 0)] 1).check =
    .error (.scope "type") := rfl
-- The vocabulary of a definition is one of a unit.
example : ({ over [] unit [nothing] with vocabulary := ⟨[], [], [Core.send], []⟩ } : Def).check =
    .error (.core key% "send") := rfl

/-! ### A value that an expression makes

A natural binds at the type of naturals alone: no check decides that it is below a bound. A
written sequence has its number of items as its length, written so. A value of a variant
names a case that the type has. -/

example : (over [] .nat [.compute .nat (.natural (.literal 1))]).check = .ok () := rfl
example : (over [] (.bounded (.literal 3))
    [.compute (.bounded (.literal 3)) (.natural (.literal 1))]).check =
      .error (.type "natural") := rfl
example : (over [] .nat [.compute .nat (.natural (.parameter 0))]).check =
    .error (.scope "natural") := rfl
example : (over [] .nat [.compute .nat (.boolean true)]).check = .error (.type "boolean") := rfl
example : (over [] .nat [.compute .nat (.bytes .empty)]).check = .error (.type "bytes") := rfl

example : (over [group] (.tuple [group]) [.compute (.tuple [group]) (.tuple [0])]).check =
    .ok () := rfl
example : (over [group] (.tuple [field]) [.compute (.tuple [field]) (.tuple [0])]).check =
    .error (.type "tuple") := rfl
example : (over [.tuple [group]] group [.compute group (.project 0 0)]).check = .ok () := rfl
example : (over [.tuple [group]] group [.compute group (.project 0 1)]).check =
    .error (.type "part") := rfl
example : (over [group] group [.compute group (.project 0 0)]).check =
    .error (.type "project") := rfl

example : (over [field] (.variant [group, field])
    [.compute (.variant [group, field]) (.inject 1 0)]).check = .ok () := rfl
example : (over [group] (.variant [group]) [.compute (.variant [group]) (.inject 1 0)]).check =
    .error (.type "case") := rfl
example : (over [field] (.variant [group]) [.compute (.variant [group]) (.inject 0 0)]).check =
    .error (.type "case") := rfl
example : (over [field] (.tuple [field]) [.compute (.tuple [field]) (.inject 0 0)]).check =
    .error (.type "inject") := rfl

example : (over [field] (.sequence field (.literal 2))
    [.compute (.sequence field (.literal 2)) (.sequence [0, 0])]).check = .ok () := rfl
example : (over [field] (.sequence field (.literal 2))
    [.compute (.sequence field (.literal 2)) (.sequence [0])]).check =
      .error (.type "length") := rfl
example : (over [field] (.sequence field (.parameter 0))
    [.compute (.sequence field (.parameter 0)) (.sequence [0])] 0 ⟨[], []⟩ 1).check =
      .error (.type "length") := rfl
example : (over [field] field [.compute field (.sequence [0])]).check =
    .error (.type "sequence") := rfl
-- The item at a position has the item type at that position.
def byPosition : Ty := .sequence (.bounded (.index 0)) (.literal 2)
example : (over [.bounded (.literal 0), .bounded (.literal 1)] byPosition
    [.compute byPosition (.sequence [1, 0])]).check = .ok () := rfl
example : (over [.bounded (.literal 0), .bounded (.literal 1)] byPosition
    [.compute byPosition (.sequence [0, 1])]).check = .error (.type "items") := rfl

-- A recast is from the type of the value that it names, between two types of one shape.
example : (over [.bounded (.literal 2)] (.bounded (.add (.literal 1) (.literal 1)))
    [.compute (.bounded (.add (.literal 1) (.literal 1))) (.recast (.bounded (.literal 2)) 0)]).check =
      .ok () := rfl
example : (over [field] group [.compute group (.recast field 0)]).check =
    .error (.type "recast") := rfl
example : (over [field] field [.compute field (.recast group 0)]).check =
    .error (.type "recast source") := rfl

/-! ### An operation -/

def draw (type : Ty) : Statement := .op type Core.coin.key ⟨[], [type]⟩ []
def say (type : Ty) : Statement := .op unit Core.send.key ⟨[], [type]⟩ [0]
def word : Ty := .handle key% "word" [] []

example : (over [] field [draw field] 0 [Core.coin.key]).check = .ok () := rfl
-- An operation that the interface does not list.
example : (over [] field [draw field]).check = .error (.role "operation") := rfl
-- A coin of a type that is no coin type; a plain message that is not data.
example : (over [] group [draw group] 0 [Core.coin.key]).check =
    .error (.type "static family") := rfl
example : (over [word] unit [say word] 0 [Core.send.key]).check =
    .error (.type "static family") := rfl
-- A type parameter is of the class that its family is declared with.
example : (over [.parameter 0 []] unit [say (.parameter 0 [])] 0 [Core.send.key] 0 [] []
    [⟨0, .data⟩]).check = .ok () := rfl
example : (over [.parameter 0 []] unit [say (.parameter 0 [])] 0 [Core.send.key] 0 [] []
    [⟨0, .any⟩]).check = .error (.type "static family") := rfl
example : (over [] (.parameter 0 []) [draw (.parameter 0 [])] 0 [Core.coin.key] 0 [] []
    [⟨0, .coin⟩]).check = .ok () := rfl
example : (over [] (.parameter 0 []) [draw (.parameter 0 [])] 0 [Core.coin.key] 0 [] []
    [⟨0, .data⟩]).check = .error (.type "static family") := rfl
-- An operation with no declaration in scope; a reply bound at another type; an argument of
-- another type.
example : (over [] field [.op field (.declared key% "draw") ⟨[], [field]⟩ []] 0
    [OperationKey.declared key% "draw"]).check = .error (.undeclared key% "draw") := rfl
example : (over [] group [.op group Core.coin.key ⟨[], [field]⟩ []] 0 [Core.coin.key]).check =
    .error (.type "reply") := rfl
example : (over [group] unit [say field] 0 [Core.send.key]).check =
    .error (.type "arguments") := rfl

/-! ### A branch -/

def yes : Body := .mk [.compute .bool (.boolean true)] 0

example : (over [.bool] .bool [.branch .bool .boolean 0 [yes, yes]]).check = .ok () := rfl
example : (over [.bool] .bool [.branch .bool .boolean 0 [yes]]).check =
    .error (.type "branch") := rfl
example : (over [field] .bool [.branch .bool .boolean 0 [yes, yes]]).check =
    .error (.type "branch") := rfl
example : (over [.bool] .bool [.branch .bool .boolean 3 [yes, yes]]).check =
    .error (.type "branch") := rfl
example : (over [.bool] unit [.branch unit .boolean 0 [yes, yes]]).check =
    .error (.type "arm") := rfl
-- A branch on a natural has an arm; one on a natural below a bound is one on a natural.
example : (over [.nat] .bool [.branch .bool .natural 0 [yes]]).check = .ok () := rfl
example : (over [.bounded (.literal 3)] .bool [.branch .bool .natural 0 [yes, yes]]).check =
    .ok () := rfl
example : (over [.nat] .bool [.branch .bool .natural 0 []]).check = .error (.type "branch") := rfl
-- A branch on a variant has an arm for each case, and each arm its case's payload in scope.
def same : Body := .mk [.compute .bool (.function key% "group.eq" noStatics [0, 0])] 0
example : (over [.variant [group, field]] .bool [.branch .bool .variant 0 [same, yes]]).check =
    .ok () := rfl
example : (over [.variant [group, field]] .bool [.branch .bool .variant 0 [same]]).check =
    .error (.type "branch") := rfl
example : (over [.variant [group, field]] .bool [.branch .bool .variant 0 [yes, same]]).check =
    .error (.type "arguments") := rfl
-- After an exit the code is of every type: the exit binds a value of the variant of no case.
example : (over [] group [.exit .reject, .branch group .variant 0 []]).check = .ok () := rfl

/-! ### A loop and a search

The state's type may mention the round. The loop starts from the state at round zero; its
body gives the state at the next round and the item; the loop gives the state at the bound
and the items. A value around the loop keeps its type in the body. -/

def counter : Ty := .bounded (.add (.index 0) (.literal 1))
def counted : Ty := .tuple [.bounded (.add (.parameter 0) (.literal 1)), .sequence unit (.parameter 0)]
def step : Body := .mk [
  .compute (.bounded (.add (.add (.index 0) (.literal 1)) (.literal 1))) (.recast counter 0),
  nothing,
  .compute (.tuple [.bounded (.add (.add (.index 0) (.literal 1)) (.literal 1)), unit])
    (.tuple [1, 0])] 0
def start : Statement :=
  .compute (.bounded (.add (.literal 0) (.literal 1))) (.recast (.bounded (.literal 1)) 0)
def counting (statements : List Statement) : Def :=
  over [.bounded (.literal 1)] counted statements 0 ⟨[], []⟩ 1

example : (counting [start, .loop counted (.parameter 0) counter 0 unit step]).check = .ok () := rfl
-- From a value that is not the state at round zero.
example : (counting [.loop counted (.parameter 0) counter 0 unit step]).check =
    .error (.type "initial") := rfl
-- A body that gives the state at its own round and not at the next.
example : (counting [start, .loop counted (.parameter 0) counter 0 unit
    (.mk [nothing, .compute (.tuple [counter, unit]) (.tuple [1, 0])] 0)]).check =
      .error (.type "round") := rfl
-- The loop's value bound at another type than the state at the bound and the items.
def short : Ty := .tuple [.bounded (.parameter 0), .sequence unit (.parameter 0)]
example : (over [.bounded (.literal 1)] short
    [start, .loop short (.parameter 0) counter 0 unit step] 0 ⟨[], []⟩ 1).check =
      .error (.type "loop") := rfl
-- A bound and a state out of scope.
example : (counting [start, .loop counted (.parameter 4) counter 0 unit step]).check =
    .error (.scope "bound") := rfl
example : (counting [start, .loop counted (.parameter 0) (.bounded (.index 1)) 0 unit step]).check =
    .error (.scope "state") := rfl
example : (counting [start, .loop counted (.parameter 0) counter 0 (.bounded (.index 1)) step]).check =
    .error (.scope "item") := rfl
-- A value around a loop is in scope of its body at its own type: here an item of each round.
def kept : Ty := .tuple [unit, .sequence (.bounded (.parameter 0)) (.parameter 0)]
example : (over [.bounded (.parameter 0), unit] kept
    [.loop kept (.parameter 0) unit 0 (.bounded (.parameter 0))
      (.mk [.compute (.tuple [unit, .bounded (.parameter 0)]) (.tuple [0, 2])] 0)] 0 ⟨[], []⟩
    1).check = .ok () := rfl

-- Inside a loop in a loop, the type of a value of the outer round is written one round
-- further out: the inner round is the nearest public natural there.
def outerCounter : Ty := .bounded (.add (.index 1) (.literal 1))
def inner (item : Ty) : Ty := .tuple [unit, .sequence item (.literal 2)]
def nested (item : Ty) : Def :=
  over [.bounded (.literal 1)]
    (.tuple [.bounded (.add (.parameter 0) (.literal 1)), .sequence (inner item) (.parameter 0)])
    [start,
     .loop (.tuple [.bounded (.add (.parameter 0) (.literal 1)),
        .sequence (inner item) (.parameter 0)]) (.parameter 0) counter 0 (inner item) (.mk [
      nothing,
      .loop (inner item) (.literal 2) unit 0 item (.mk [
        .compute (.tuple [unit, item]) (.tuple [0, 2])] 0),
      .compute (.bounded (.add (.add (.index 0) (.literal 1)) (.literal 1))) (.recast counter 2),
      .compute (.tuple [.bounded (.add (.add (.index 0) (.literal 1)) (.literal 1)), inner item])
        (.tuple [0, 1])] 0)] 0 ⟨[], []⟩ 1
example : (nested outerCounter).check = .ok () := rfl
example : (nested counter).check = .error (.type "tuple") := rfl

-- A search starts as a loop does; its body gives the state at the next round or the result,
-- and the search the state at the bound or the result.
def found : Ty := .variant [.bounded (.add (.parameter 0) (.literal 1)), field]
def attempt : Body := .mk [
  .compute (.bounded (.add (.add (.index 0) (.literal 1)) (.literal 1))) (.recast counter 0),
  .compute (.variant [.bounded (.add (.add (.index 0) (.literal 1)) (.literal 1)), field])
    (.inject 0 0)] 0
def searching (statements : List Statement) : Def :=
  over [field, .bounded (.literal 1)] found statements 0 ⟨[], []⟩ 1
example : (searching [start, .search found (.parameter 0) counter 0 field attempt]).check =
    .ok () := rfl
example : (searching [.search found (.parameter 0) counter 0 field attempt]).check =
    .error (.type "initial") := rfl
example : (searching [start, .search found (.parameter 0) counter 0 group attempt]).check =
    .error (.type "search") := rfl
example : (searching [start, .search found (.parameter 0) counter 0 field
    (.mk [.compute (.variant [counter, field]) (.inject 0 0)] 0)]).check =
      .error (.type "round") := rfl
example : (searching [start, .search found (.parameter 0) counter 0 (.bounded (.index 0))
    attempt]).check = .error (.scope "result") := rfl
example : (searching [start, .search found (.parameter 4) counter 0 field attempt]).check =
    .error (.scope "bound") := rfl
example : (searching [start, .search found (.parameter 0) (.bounded (.index 1)) 0 field
    attempt]).check = .error (.scope "state") := rfl

/-! ### A call -/

def arguments : List Ty := [group, group, field, field]

example : (over arguments .bool [.call .bool 0 [] [3, 2, 1, 0]] 0 ⟨[], []⟩ 0
    [Thread.check.signature]).check = .ok () := rfl
example : (over arguments .bool [.call .bool 1 [] [3, 2, 1, 0]] 0 ⟨[], []⟩ 0
    [Thread.check.signature]).check = .error (.scope "slot") := rfl
example : (over arguments .bool [.call .bool 0 [.literal 0] [3, 2, 1, 0]] 0 ⟨[], []⟩ 0
    [Thread.check.signature]).check = .error (.scope "naturals") := rfl
example : (over arguments .bool [.call .bool 0 [] [0, 1, 2, 3]] 0 ⟨[], []⟩ 0
    [Thread.check.signature]).check = .error (.type "arguments") := rfl
example : (over arguments field [.call field 0 [] [3, 2, 1, 0]] 0 ⟨[], []⟩ 0
    [Thread.check.signature]).check = .error (.type "result") := rfl
-- A slot's types are read at the naturals of the call.
def sized : Signature := ⟨1, [.bounded (.parameter 0)], .sequence field (.parameter 0), ⟨[], []⟩⟩
example : (over [.bounded (.literal 4)] (.sequence field (.literal 4))
    [.call (.sequence field (.literal 4)) 0 [.literal 4] [0]] 0 ⟨[], []⟩ 0 [sized]).check =
      .ok () := rfl
example : (over [.bounded (.literal 4)] (.sequence field (.literal 4))
    [.call (.sequence field (.literal 4)) 0 [.literal 5] [0]] 0 ⟨[], []⟩ 0 [sized]).check =
      .error (.type "arguments") := rfl
example : (over [.bounded (.literal 4)] (.sequence field (.literal 4))
    [.call (.sequence field (.literal 4)) 0 [.parameter 2] [0]] 0 ⟨[], []⟩ 0 [sized]).check =
      .error (.scope "natural") := rfl
-- What a slot leaves unbound is in the interface of the code that calls it.
def drawing : Signature := ⟨0, [], field, [Core.coin.key]⟩
example : (over [] field [.call field 0 [] []] 0 [Core.coin.key] 0 [drawing]).check = .ok () := rfl
example : (over [] field [.call field 0 [] []] 0 ⟨[], []⟩ 0 [drawing]).check =
    .error (.role "interface") := rfl

/-! ### A body under a package

Under a package the body may perform what the package provides, beside what the code may
perform around it. The run gives the body's result and the package's last state. -/

def line : PackageSignature := ⟨1, [.bounded (.parameter 0)], .bytes, [Core.getCoin.key], [Core.send.key]⟩
def hears : Body := .mk [.op field Core.getCoin.key ⟨[], [field]⟩ []] 0
def under (statements : List Statement) (interface : Interface := [Core.send.key]) : Def :=
  over [.bounded (.literal 3), .bytes] (.tuple [field, .bytes]) statements 0 interface 0 [] [line]

example : (under [.run (.tuple [field, .bytes]) hears 0 [.literal 3] [1] 0]).check = .ok () := rfl
-- The same body with no package around it performs an operation outside the interface.
example : (over [] field [.op field Core.getCoin.key ⟨[], [field]⟩ []] 0 [Core.send.key]).check =
    .error (.role "operation") := rfl
example : (under [.run (.tuple [field, .bytes]) hears 1 [.literal 3] [1] 0]).check =
    .error (.scope "package") := rfl
example : (under [.run (.tuple [field, .bytes]) hears 0 [] [1] 0]).check =
    .error (.scope "naturals") := rfl
example : (under [.run (.tuple [field, .bytes]) hears 0 [.literal 4] [1] 0]).check =
    .error (.type "arguments") := rfl
example : (under [.run (.tuple [field, .bytes]) hears 0 [.literal 3] [1] 1]).check =
    .error (.type "state") := rfl
example : (under [.run (.tuple [.bytes, field]) hears 0 [.literal 3] [1] 0]).check =
    .error (.type "run") := rfl
-- What the package uses is in the interface of the code that runs it.
example : (under [.run (.tuple [field, .bytes]) hears 0 [.literal 3] [1] 0] ⟨[], []⟩).check =
    .error (.role "interface") := rfl

/-! ## A package

The body of an operation that a package provides is checked once for every static argument
of the operation: the operation's naturals follow the package's, and its type parameters the
package's families. It gives the package's state and the operation's reply. -/

def providing (operations : List (OperationKey × Body)) (uses : Interface := ⟨[], []⟩) :
    Package where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 1
  parameters := [.bounded (.parameter 0)]
  state := .bool
  uses := uses
  operations := operations

/-- A hearing of a coin answered by a sample, at the type that is asked for. -/
def sampled : OperationKey × Body := (Core.getCoin.key, .mk [
  .op (.parameter 0 []) Core.sample.key ⟨[], [.parameter 0 []]⟩ [],
  .compute (.tuple [.bool, .parameter 0 []]) (.tuple [1, 0])] 0)

/-- A private send answered by a public one. The channel's two naturals follow the
package's. -/
def published : OperationKey × Body := (Core.sendTo.key, .mk [
  .op unit Core.send.key ⟨[], [.parameter 0 []]⟩ [0],
  .compute .nat (.natural (.add (.parameter 1) (.parameter 2))),
  .compute (.tuple [.bool, unit]) (.tuple [3, 1])] 0)

example : (providing [sampled, published] [Core.sample.key, Core.send.key]).check = .ok () := rfl
-- An operation's body performs what the package uses and no more.
example : (providing [sampled]).check = .error (.role "operation") := rfl
-- A reply at one type where the operation is of every coin type.
example : (providing [(Core.getCoin.key, .mk [.compute (.tuple [.bool, .bool]) (.tuple [0, 0])] 0)]).check =
    .error (.type "reply") := rfl
-- A natural of neither the package nor the operation.
example : (providing [(Core.sendTo.key, .mk [
    .compute .nat (.natural (.parameter 3)),
    .compute (.tuple [.bool, unit]) (.tuple [2, 0])] 0)]).check = .error (.scope "natural") := rfl
-- An operation provided twice, and one with no declaration.
example : (providing [sampled, sampled] [Core.sample.key]).check =
    .error (.order "operations") := rfl
example : (providing [(.declared key% "draw", .mk [] 0)]).check =
    .error (.undeclared key% "draw") := rfl
example : ({ providing [] with state := .bounded (.parameter 1) } : Package).check =
    .error (.scope "signature") := rfl
example : ({ providing [] with slots := [⟨0, [.bounded (.parameter 0)], field, ⟨[], []⟩⟩] } :
    Package).check = .error (.scope "slot") := rfl
example : ({ providing [] with vocabulary := ⟨[], [], [Core.send], []⟩ } : Package).check =
    .error (.core key% "send") := rfl

/-! ## Code in hand

Code in hand is checked where it is an instance of its item and the item and every filler
under it are checked. -/

def calling : Def :=
  over arguments .bool [.call .bool 0 [] [3, 2, 1, 0]] 0 ⟨[], []⟩ 0 [Thread.check.signature]
def unchecked : Def := { Thread.check with body := .mk [] 9 }

example : (Resolved.mk calling 0 [] [] [(.mk Thread.check 0 [] [] [] [], [])] []).checked = true := by
  decide
-- A filler that is not checked code, though it has the slot's signature.
example : (Resolved.mk calling 0 [] [] [(.mk unchecked 0 [] [] [] [], [])] []).fits = true := by
  decide
example : (Resolved.mk calling 0 [] [] [(.mk unchecked 0 [] [] [] [], [])] []).checked = false := by
  decide
-- No filler for the slot.
example : (Resolved.mk calling 0 [] [] [] []).checked = false := by decide
-- Code that only a statement reads is checked so with everything under it.
example : (Resolved.mk logarithm 0 [] [] [] []).checked true = true := by decide
example : (Resolved.mk logarithm 0 [] [] [] []).checked = false := by decide
example : checkUnderBatch.checked = true := by decide +kernel
example : callerUnderPairs.checked = true := by decide +kernel

end QuodTests.Datum.Check.Code
