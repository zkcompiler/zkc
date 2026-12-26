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

/-- A natural at most a size: below one more, so that the type has a value by its form. -/
def atMost (size : Size) : Ty := .bounded (size.add (.literal 1))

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
    .error (.undeclared (.function key% "group.unit") "expression") := rfl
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
-- A size that code supplies is in normal form. The entry of a literal table at a literal
-- position is the entry; written as a read of the table it has the same value and is not the
-- same datum, and the declared types at it would not be in normal form either.
example : (over [.sequence field (.literal 2), .bounded (.literal 2)] field
    [.compute field (.function Core.sequenceItem.key
      ⟨[.mk [.mk 1 [.select [4, 2, 1] (.literal 1)] (.mk [])]], [field]⟩ [1, 0])]).check =
      .error (.scope "static natural") := by decide +kernel
example : (over [.sequence field (.literal 2), .bounded (.literal 2)] field
    [.compute field (.function Core.sequenceItem.key
      ⟨[Size.select [4, 2, 1] (.literal 1)], [field]⟩ [1, 0])]).check = .ok () := by
  decide +kernel
-- The written position is the position and the number of items after it, which add up to one
-- less than the length; the family reads both, as a sequence binds them. The item here is a
-- natural at most its position, or at most the number of items after it.
example : (over [.sequence (atMost (.index 0)) (.literal 2)] (atMost (.literal 1))
    [.compute (atMost (.literal 1)) (.function Core.sequenceGet.key
      ⟨[.literal 1, .literal 0], [atMost (.index 0)]⟩ [0])]).check = .ok () := by decide +kernel
example : (over [.sequence (atMost (.index 0)) (.literal 2)] (atMost (.literal 0))
    [.compute (atMost (.literal 0)) (.function Core.sequenceGet.key
      ⟨[.literal 1, .literal 0], [atMost (.index 0)]⟩ [0])]).check =
        .error (.type "result") := by decide +kernel
example : (over [.sequence (atMost (.index 1)) (.literal 2)] (atMost (.literal 0))
    [.compute (atMost (.literal 0)) (.function Core.sequenceGet.key
      ⟨[.literal 1, .literal 0], [atMost (.index 1)]⟩ [0])]).check = .ok () := by decide +kernel
-- A position and a number of items after it that do not add up to one less than the length.
example : (over [.sequence (atMost (.index 0)) (.literal 2)] (atMost (.literal 2))
    [.compute (atMost (.literal 2)) (.function Core.sequenceGet.key
      ⟨[.literal 2, .literal 0], [atMost (.index 0)]⟩ [0])]).check =
        .error (.type "arguments") := by decide +kernel
-- A family is written in scope under its own arguments, and no more.
example : (over [.sequence (atMost (.index 0)) (.literal 2)] (atMost (.literal 1))
    [.compute (atMost (.literal 1)) (.function Core.sequenceGet.key
      ⟨[.literal 1, .literal 0], [atMost (.index 2)]⟩ [0])]).check =
        .error (.type "static family") := by decide +kernel
-- A type that fills a family has a value by its form at every argument: a natural below its
-- position has none at the first position, so it fills no family, and a sequence of such
-- items has no item to give.
example : (over [.sequence (.bounded (.index 0)) (.literal 2)] (.bounded (.literal 1))
    [.compute (.bounded (.literal 1)) (.function Core.sequenceGet.key
      ⟨[.literal 1, .literal 0], [.bounded (.index 0)]⟩ [0])]).check =
        .error (.type "static family") := by decide +kernel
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
example : (over [] unit [nothing] 0 ⟨[], [.direct 0]⟩).check = .error (.scope "signature") := rfl
example : (over [] unit [nothing] 0 ⟨[], []⟩ 0 [⟨0, [.bounded (.parameter 0)], field, ⟨[], []⟩⟩]).check =
    .error (.scope "slot") := rfl
example : (over [] unit [nothing] 0 ⟨[], []⟩ 0 []
    [⟨0, [], .bounded (.parameter 0), [], ⟨[], []⟩, []⟩]).check = .error (.scope "package") := rfl
-- A binder's type is in scope where it is written.
example : (over [.bool] (.bounded (.parameter 0))
    [.compute (.bounded (.parameter 0)) (.natural (.literal 0))]).check =
      .error (.scope "signature") := rfl
example : (over [.bool] .bool [.compute (.bounded (.parameter 0)) (.natural (.literal 0))]
    1).check = .error (.scope "type") := rfl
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

/-! ### A type is one datum however its sizes are built

The table of one more round and the table of twice as many items are one written type, so a
value of the one is a value of the other with no statement between them. A size of another
value is another type. -/

/-- A table of two to one more than the natural. -/
def doubled : Ty := .sequence field (Size.two ((Size.parameter 0).add (.literal 1)))

example : (over [doubled] (.sequence field ((Size.literal 2).mul (Size.two (.parameter 0)))) []
    0 ⟨[], []⟩ 1).check = .ok () := rfl
example : (over [doubled] (.sequence field (Size.two (.parameter 0))) [] 0 ⟨[], []⟩ 1).check =
    .error (.type "result") := rfl

/-! ### An operation -/

def draw (type : Ty) : Statement := .op type Core.coin.key ⟨[], [type]⟩ []
def say (type : Ty) : Statement := .op unit Core.send.key ⟨[], [type]⟩ [0]
/-- A handle of a codeword of two field elements. -/
def word : Ty := Instance.codewordAt (.literal 2)

/-- The definition over the vocabulary that declares the kind of codewords. -/
def withKind (definition : Def) : Def := { definition with vocabulary := Instance.withCodeword }

example : (over [] field [draw field] 0 [Core.coin.key]).check = .ok () := rfl
-- An operation that the interface does not list.
example : (over [] field [draw field]).check = .error (.role "operation") := rfl
-- A coin of a type that is no coin type; a plain message that is not data.
example : (over [] group [draw group] 0 [Core.coin.key]).check =
    .error (.type "static family") := rfl
example : (withKind (over [word] unit [say word] 0 [Core.send.key])).check =
    .error (.type "static family") := by decide +kernel
example : (withKind (over [word] unit [nothing])).check = .ok () := by decide +kernel
-- A type names a kind that the vocabulary declares: where it declares none, a handle is no
-- type of a parameter, and the refusal names the kind.
example : (over [word] unit [nothing]).check =
    .error (.undeclared (.kind key% "codeword") "signature") := by decide +kernel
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
example : (over [] field [.op field (.declared key% "draw") ⟨[], [field]⟩ []]).check =
    .error (.undeclared (.operation (.declared key% "draw")) "statement") := rfl
example : (over [] group [.op group Core.coin.key ⟨[], [field]⟩ []] 0 [Core.coin.key]).check =
    .error (.type "reply") := rfl
example : (over [group] unit [say field] 0 [Core.send.key]).check =
    .error (.type "arguments") := rfl

/-! ### What an interface lists

Every operation that an interface lists has a declaration in scope, whether or not a body performs
it: in the signature of a definition, of a slot and of a package. So has every kind that a package
holds. The refusal names the operation, or its kind, and the place that lists it. -/

/-- An operation that no vocabulary here declares but `withDraw`. -/
def drawKey : OperationKey := .declared key% "draw"

/-- The definition over the vocabulary that declares it. -/
def withDraw (definition : Def) : Def :=
  { definition with vocabulary :=
    { definition.vocabulary with operations := [⟨drawKey, ⟨0, []⟩, [], field⟩] } }

/-- A definition that does nothing, whose interface lists these operations, over these slots and
packages. -/
def idle (keys : List OperationKey) (slots : List Signature := [])
    (packages : List PackageSignature := []) : Def :=
  over [] unit [nothing] 0 keys 0 slots packages

example : (idle [drawKey]).check = .error (.undeclared (.operation drawKey) "signature") := rfl
example : (withDraw (idle [drawKey])).check = .ok () := by decide +kernel
-- An operation that a body performs is declared, and the interface lists it.
example : [[], [drawKey]].map (fun keys =>
      (withDraw (over [] field [.op field drawKey ⟨[], []⟩ []] 0 ⟨keys, []⟩)).check) =
    [.error (.role "operation"), .ok ()] := by decide +kernel
example : (idle [] [⟨0, [], field, [drawKey]⟩]).check =
    .error (.undeclared (.operation drawKey) "slot") := rfl
example : (withDraw (idle [] [⟨0, [], field, [drawKey]⟩])).check = .ok () := by decide +kernel
-- What a package provides, and what it leaves unbound.
example : ([⟨0, [], .bool, [drawKey], ⟨[], []⟩, []⟩, ⟨0, [], .bool, [], [drawKey], []⟩] :
    List PackageSignature).map (fun signature => ((idle [] [] [signature]).check,
      (withDraw (idle [] [] [signature])).check)) =
    List.replicate 2 (.error (.undeclared (.operation drawKey) "package"), .ok ()) := by
  decide +kernel
-- An operation of a kind has a declaration where its kind has, and a package holds a declared
-- kind.
def queriesWord : Def := idle [.ofKind key% "codeword" .query]
def holdsWord : Def := idle [] [] [⟨0, [], .bool, [], ⟨[], []⟩, [key% "codeword"]⟩]
example : (queriesWord.check, (withKind queriesWord).check) =
    (.error (.undeclared (.kind key% "codeword") "signature"), .ok ()) := by decide +kernel
example : (holdsWord.check, (withKind holdsWord).check) =
    (.error (.undeclared (.kind key% "codeword") "package"), .ok ()) := by decide +kernel
-- Of the operations listed it is the first with no declaration. Where each has one, the refusal is
-- of what else the signature writes: a use of a parameter that there is not, or a type.
example : (idle [Core.sample.key, drawKey, .ofKind key% "codeword" .query]).check =
    .error (.undeclared (.operation drawKey) "signature") := rfl
example : [over [] unit [nothing] 0 ⟨[Core.sample.key], [.direct 0]⟩,
      over [.bounded (.parameter 0)] unit [nothing] 0 [Core.sample.key]].map (·.check) =
    List.replicate 2 (.error (.scope "signature")) := by decide +kernel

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
def same : Body := .mk [.compute .bool (.function Core.dataEq.key ⟨[], [group]⟩ [0, 0])] 0
example : (over [.variant [group, field]] .bool [.branch .bool .variant 0 [same, yes]]).check =
    .ok () := rfl
example : (over [.variant [group, field]] .bool [.branch .bool .variant 0 [same]]).check =
    .error (.type "branch") := rfl
example : (over [.variant [group, field]] .bool [.branch .bool .variant 0 [yes, same]]).check =
    .error (.type "arguments") := rfl
-- After an exit the code is of every type: the exit binds a value of the variant of no case.
example : (over [] group [.exit .reject, .branch group .variant 0 []]).check = .ok () := rfl

/-! ### A loop and a search

A round has two public naturals: the rounds done before it and the rounds after it. The state
is written under the rounds done and the rounds left. The loop starts from the state with no
round done and the bound left; a round is given the state with one more round left than there
are after it, and gives the state with one more done; the loop gives the state with the bound
done and none left, and the items. A value around the loop is in scope of its body at its own
type, written two public naturals further out. -/

/-- A natural below the rounds done and the rounds left, which add up to the bound: the state
is written over the round and is one type at every round. -/
def total : Ty := .bounded ((Size.index 0).add (.index 1))

/-- The state `total` as a round is given it: with one more round left. -/
def totalGiven : Ty := .bounded (((Size.index 0).add (.index 1)).add (.literal 1))

/-- The value of a loop of `total` from a natural below the bound. -/
def counted : Ty := .tuple [.bounded (.parameter 0), .sequence unit (.parameter 0)]

/-- A round that gives the state that it is given, as the state with one more round done. -/
def step : Body := .mk [nothing, .compute (.tuple [totalGiven, unit]) (.tuple [1, 0])] 0

/-- A definition of one natural, the bound, from a natural below it. -/
def counting (statements : List Statement) : Def :=
  over [.bounded (.parameter 0)] counted statements 0 ⟨[], []⟩ 1

example : (counting [.loop counted (.parameter 0) total 0 [] unit step]).check = .ok () := rfl
-- From a value that is not the state at round zero.
example : (counting [nothing, .loop counted (.parameter 0) total 0 [] unit step]).check =
    .error (.type "initial") := rfl

/-- A natural below the rounds left: the state that a round is given is below one more than the
state that it gives. -/
def belowLeft : Ty := .bounded (.index 1)

/-- The value of a loop of `belowLeft` from a natural below the bound. -/
def ended : Ty := .tuple [.bounded (.literal 0), .sequence unit (.parameter 0)]

-- A body that gives the state that it is given, where the state changes by round.
example : (over [.bounded (.parameter 0)] ended
    [.loop ended (.parameter 0) belowLeft 0 [] unit (.mk [nothing,
      .compute (.tuple [.bounded ((Size.index 1).add (.literal 1)), unit]) (.tuple [1, 0])] 0)]
    0 ⟨[], []⟩ 1).check = .error (.type "round") := rfl

/-- A loop's value with one item more than the rounds. -/
def short : Ty :=
  .tuple [.bounded (.parameter 0), .sequence unit ((Size.parameter 0).add (.literal 1))]
-- The loop's value bound at another type than the state at the bound and the items.
example : (over [.bounded (.parameter 0)] short
    [.loop short (.parameter 0) total 0 [] unit step] 0 ⟨[], []⟩ 1).check =
      .error (.type "loop") := rfl
-- A bound, a state and an item out of scope: the state and the item are written under the two
-- naturals of a round, and no more.
example : (counting [.loop counted (.parameter 4) total 0 [] unit step]).check =
    .error (.scope "bound") := rfl
example : (counting [.loop counted (.parameter 0) (.bounded (.index 2)) 0 [] unit step]).check =
    .error (.scope "state") := rfl
example : (counting [.loop counted (.parameter 0) total 0 [] (.bounded (.index 2)) step]).check =
    .error (.scope "item") := rfl

/-- The value of a loop that gives a value around it as the item of each round. -/
def kept : Ty := .tuple [unit, .sequence (.bounded (.parameter 0)) (.parameter 0)]
-- A value around a loop is in scope of its body at its own type: here an item of each round.
example : (over [.bounded (.parameter 0), unit] kept
    [.loop kept (.parameter 0) unit 0 [] (.bounded (.parameter 0))
      (.mk [.compute (.tuple [unit, .bounded (.parameter 0)]) (.tuple [0, 2])] 0)] 0 ⟨[], []⟩
    1).check = .ok () := rfl

/-- The state `total` as the outer round is given it, read inside an inner round. -/
def outerGiven : Ty := .bounded (((Size.index 2).add (.index 3)).add (.literal 1))

/-- The value of an inner loop of two rounds whose items are of type `item`. -/
def inner (item : Ty) : Ty := .tuple [unit, .sequence item (.literal 2)]

/-- A loop whose rounds run an inner loop that gives the outer state as its item, at the type
`item`. -/
def nested (item : Ty) : Def :=
  over [.bounded (.parameter 0)]
    (.tuple [.bounded (.parameter 0), .sequence (inner item) (.parameter 0)])
    [.loop (.tuple [.bounded (.parameter 0), .sequence (inner item) (.parameter 0)])
        (.parameter 0) total 0 [] (inner item) (.mk [
      nothing,
      .loop (inner item) (.literal 2) unit 0 [] item (.mk [
        .compute (.tuple [unit, item]) (.tuple [0, 2])] 0),
      .compute (.tuple [totalGiven, inner item]) (.tuple [2, 0])] 0)] 0 ⟨[], []⟩ 1
-- Inside a loop in a loop, the type of a value of the outer round is written two public
-- naturals further out: the inner round's two naturals are the nearest there.
example : (nested outerGiven).check = .ok () := rfl
example : (nested totalGiven).check = .error (.type "tuple") := rfl

/-- The value of a search of `total` from a natural below the bound, of a field element. -/
def found : Ty := .variant [.bounded (.parameter 0), field]

/-- A round that gives the state that it is given, as the state with one more round done. -/
def attempt : Body := .mk [.compute (.variant [totalGiven, field]) (.inject 0 0)] 0

/-- A definition of one natural, the bound, from a field element and a natural below it. -/
def searching (statements : List Statement) : Def :=
  over [field, .bounded (.parameter 0)] found statements 0 ⟨[], []⟩ 1
-- A search starts as a loop does; its body gives the state with one more round done or the
-- result, and the search the state with the bound done or the result.
example : (searching [.search found (.parameter 0) total 0 [] field attempt]).check =
    .ok () := rfl
example : (searching [.search found (.parameter 0) total 1 [] field attempt]).check =
    .error (.type "initial") := rfl
example : (searching [.search found (.parameter 0) total 0 [] group attempt]).check =
    .error (.type "search") := rfl
-- A body that gives the state that it is given, where the state changes by round.
example : (over [field, .bounded (.parameter 0)] (.variant [.bounded (.literal 0), field])
    [.search (.variant [.bounded (.literal 0), field]) (.parameter 0) belowLeft 0 [] field
      (.mk [.compute (.variant [.bounded ((Size.index 1).add (.literal 1)), field])
        (.inject 0 0)] 0)] 0 ⟨[], []⟩ 1).check = .error (.type "round") := rfl
example : (searching [.search found (.parameter 0) total 0 [] (.bounded (.index 0))
    attempt]).check = .error (.scope "result") := rfl
example : (searching [.search found (.parameter 4) total 0 [] field attempt]).check =
    .error (.scope "bound") := rfl
example : (searching [.search found (.parameter 0) (.bounded (.index 2)) 0 [] field
    attempt]).check = .error (.scope "state") := rfl

/-! ### What a type names

A written type names what the vocabulary declares. A primitive type or a kind with no declaration is
named by the refusal, as the one or as the other, with the place at which the type is written,
however deep in the type it stands. Where each is declared, the refusal is of the form of the type:
the tests above. -/

/-- A type inside another. -/
def deep (type : Ty) : Ty := .sequence (.tuple [.bool, type]) (.literal 2)

/-- A primitive type and a kind of oracle message that have two letters exchanged or one left out,
each with the type that names it. A type of the vocabulary is no kind of it. -/
def misspelt : List (Mention × Ty) :=
  [(.type key% "fild", .primitive key% "fild"),
    (.kind key% "codewrod", .handle key% "codewrod" [] []),
    (.kind key% "field", .handle key% "field" [] [])]

example : misspelt.all (fun (mention, type) =>
    [(over [.bool] .bool [.compute (deep type) (.tuple [])] 1, "type"),
      (over [.bool] unit [say (deep type)] 0 [Core.send.key], "static family"),
      (over [field] .bool [.compute .bool (.function Core.dataEq.key ⟨[], [deep type]⟩ [0, 0])],
        "static family"),
      (counting [.loop counted (.parameter 0) (deep type) 0 [] unit step], "state"),
      (counting [.loop counted (.parameter 0) total 0 [] (deep type) step], "item"),
      (searching [.search found (.parameter 0) (deep type) 0 [] field attempt], "state"),
      (searching [.search found (.parameter 0) total 0 [] (deep type) attempt], "result"),
      (over [deep type] unit [nothing], "signature"),
      (idle [] [⟨0, [deep type], field, ⟨[], []⟩⟩], "slot"),
      (idle [] [] [⟨0, [], deep type, [], ⟨[], []⟩, []⟩], "package")].all fun (code, place) =>
        code.check = .error (.undeclared mention place)) = true := by decide +kernel
-- Of two mentions it is the first that the type writes.
example : [[.primitive key% "fild", .handle key% "codewrod" [] []],
      [.handle key% "codewrod" [] [], .primitive key% "fild"]].map
      (fun parts => (over [deep (.tuple parts)] unit [nothing]).check) =
    [.error (.undeclared (.type key% "fild") "signature"),
      .error (.undeclared (.kind key% "codewrod") "signature")] := by decide +kernel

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

def line : PackageSignature := ⟨1, [.bounded (.parameter 0)], .bytes, [Core.getCoin.key],
  [Core.send.key], []⟩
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

/-- The operation that no vocabulary here declares but `declaringDraw`, answered by a sample. -/
def drawn : OperationKey × Body := (drawKey, .mk [
  .op field Core.sample.key ⟨[], [field]⟩ [],
  .compute (.tuple [.bool, field]) (.tuple [1, 0])] 0)

/-- The package over the vocabulary that declares the operation. -/
def declaringDraw (package : Package) : Package :=
  { package with vocabulary := (withDraw (idle [])).vocabulary }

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
example : (providing [drawn] [Core.sample.key]).check =
    .error (.undeclared (.operation drawKey) "signature") := rfl
example : (declaringDraw (providing [drawn] [Core.sample.key])).check = .ok () := by
  decide +kernel
-- One that the package uses and that has no declaration, though no body performs it.
example : (providing [] [drawKey]).check =
    .error (.undeclared (.operation drawKey) "signature") := rfl
example : (declaringDraw (providing [] [drawKey])).check = .ok () := by decide +kernel
example : (providing []).check = .ok () := rfl
example : ({ providing [] with state := .bounded (.parameter 1) } : Package).check =
    .error (.scope "signature") := rfl
-- A state and a parameter name what the package's vocabulary declares.
example : misspelt.all (fun (mention, type) =>
    [{ providing [] with state := deep type }, { providing [] with parameters := [type] }].all
      fun package => package.check = .error (.undeclared mention "signature")) = true := by
  decide +kernel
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

example : (Resolved.mk calling 0 [] [] [(.mk Thread.check 0 [] [] [] [], [])] []).checked
    vocabulary = true := by decide
-- A filler that is not checked code, though it has the slot's signature.
example : (Resolved.mk calling 0 [] [] [(.mk unchecked 0 [] [] [] [], [])] []).fits
    vocabulary = true := by decide
example : (Resolved.mk calling 0 [] [] [(.mk unchecked 0 [] [] [] [], [])] []).checked
    vocabulary = false := by decide
-- No filler for the slot.
example : (Resolved.mk calling 0 [] [] [] []).checked vocabulary = false := by decide
-- A parameter of an interface is bound to operations that the vocabulary of the use declares,
-- within the parameter's bound. The item lists none by itself and declares nothing, and is one item
-- in all of these but for its bound.
def performing (bound : InterfaceBound) (keys : List OperationKey) : Resolved :=
  .mk { over [] unit [nothing] 0 ⟨[], [.direct 0]⟩ with
    vocabulary := ⟨[], [], [], []⟩, interfaces := [bound] } 0 [] [keys] [] []
def declared (vocabulary : Vocabulary) (code : Resolved) : Bool × Bool × Bool :=
  (passed code.source.check, code.fits Thread.vocabulary, code.checked vocabulary)
example : [performing .any [drawKey], performing .localOnly [Core.sample.key, drawKey]].map
      (declared (withDraw (idle [])).vocabulary) =
    List.replicate 2 (true, false, true) := by decide +kernel
example : [performing .queries [.ofKind key% "codeword" .query],
      performing .sent [.ofKind key% "codeword" .send]].map (declared Instance.withCodeword) =
    List.replicate 2 (true, false, true) := by decide +kernel
example : ([InterfaceBound.queries, .localOnly].map fun bound =>
    (performing bound [Core.sample.key]).checked vocabulary) = [false, true] := by decide +kernel
-- So is what a package in hand leaves to a parameter.
def relaying (keys : List OperationKey) : ResolvedPackage :=
  .mk { providing [] ⟨[], [.direct 0]⟩ with interfaces := [.any] } 0 [] [keys] [] []
example : ((relaying [drawKey]).checked vocabulary,
    (relaying [drawKey]).checked (withDraw (idle [])).vocabulary,
    (relaying [Core.sample.key]).checked vocabulary) = (false, true, true) := by decide +kernel
-- Code that only a statement reads is checked so with everything under it.
example : (Resolved.mk logarithm 0 [] [] [] []).checked secret true = true := by decide
example : (Resolved.mk logarithm 0 [] [] [] []).checked secret = false := by decide
example : checkUnderBatch.checked Instance.withCodeword = true := by decide +kernel
example : callerUnderPairs.checked Instance.withCodeword = true := by decide +kernel
-- Code in hand is checked in a vocabulary, that of whoever uses it, which holds the
-- vocabulary of the code and of every filler under it. The check's item declares no kind
-- and its filler asks one: in the vocabulary of the item alone the two are not checked code.
example : checkUnderBatch.checked Instance.fieldOnly = false := by decide +kernel
example : (Resolved.mk calling 0 [] [] [(.mk Thread.check 0 [] [] [] [], [])] []).checked
    Instance.fieldOnly = false := by decide
-- The generic loop at the family of tables, its step filled by the step that halves a table:
-- the slot's type at the family is the step's.
example :
    (Resolved.mk iterate 0 [tables] [] [(.mk halve 0 [] [] [] [], [])] []).checked
      halve.vocabulary = true := by decide +kernel

end QuodTests.Datum.Check.Code
