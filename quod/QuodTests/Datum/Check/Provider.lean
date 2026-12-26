module

public import Quod.Datum.Check.Code
public import Quod.Description.Check
public import Quod.Description.Linked
meta import Quod.Codec.Resolved
import Quod.Codec.Resolved

/-!
# The code of a provider of a kind

A kind of oracle message of one Boolean, and the code of a package that provides it: its
receive replies the handle that the count in its state names and counts on, and its query
answers what it holds at the name of the handle that it is asked through. Both expressions of
a provider pass where the body is that of a package's operation of the handle's kind, and are
refused with an error of their own in a definition, in a description, in the body of a
declared operation and in the body of an operation of another kind. The package makes handles,
and code in hand that holds it is checked code, which makes handles; a package that passes a
kind's queries on outward and counts them reads no name and makes no handle, and neither does
code in hand that holds it. A description in hand that holds the provider among its packages
is not a checked description; the same description at the relay is.
-/

namespace QuodTests.Datum.Check.Provider

open Quod.Datum

@[expose] public section

/-- A kind of oracle message: one Boolean, asked at no index. -/
def flag : KindDecl where
  key := key% "flag"
  statics := ⟨0, []⟩
  payload := .bool
  index := .tuple []
  answer := .bool
  read := key% "flag.read"
  readArgs := ⟨[], []⟩

/-- Another kind of the same form. -/
def mark : KindDecl := { flag with key := key% "mark" }

/-- The read of either kind: the payload, whatever the index. -/
def flagRead : FunctionDecl := ⟨key% "flag.read", ⟨0, []⟩, [.bool, .tuple []], .bool, false, false⟩

/-- The next count. -/
def countNext : FunctionDecl := ⟨key% "count.next", ⟨0, []⟩, [.nat], .nat, false, false⟩

/-- A declared operation that gives a natural. -/
def tick : OperationDecl := ⟨.declared key% "tick", ⟨0, []⟩, [], .nat⟩

def vocabulary : Vocabulary := ⟨[], [flagRead, countNext], [tick], [flag, mark]⟩

example : vocabulary.check = .ok () := by decide +kernel

def noStatics : StaticArgs := ⟨[], []⟩

/-- The type of a handle of the kind. -/
def flagHandle : Ty := flag.handle

/-- What the provider holds at names 0 and 1. -/
def table : Ty := .tuple [.bool, .bool]

/-- The provider's state: the count of the handles it has made, and its table. -/
def counterState : Ty := .tuple [.nat, table]

/-- The body of the receive: in scope is the state. The handle that the count names, and the
state with the next count. -/
def receiveBody : Body := .mk [
  .compute .nat (.project 0 0),
  .compute table (.project 1 1),
  .compute flagHandle (.namedHandle flag.key noStatics 1),
  .compute .nat (.function countNext.key noStatics [2]),
  .compute counterState (.tuple [0, 2]),
  .compute (.tuple [counterState, flagHandle]) (.tuple [0, 2])] 0

/-- The body of the query: in scope are the index, the handle and the state. The entry of the
table at the handle's name (the second at every name from 1 on), and the state as it was. -/
def queryBody : Body := .mk [
  .compute .nat (.handleName 1),
  .compute table (.project 3 1),
  .branch .bool .natural 1 [.mk [.compute .bool (.project 0 0)] 0,
    .mk [.compute .bool (.project 0 1)] 0],
  .compute (.tuple [counterState, .bool]) (.tuple [5, 0])] 0

/-- A package of the given operations of the vocabulary, with no parameter. -/
def ofOperations (state : Ty) (uses : Interface)
    (operations : List (OperationKey × Body)) : Package where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := state
  uses := uses
  operations := operations

/-- The provider of the kind. -/
def counter : Package :=
  ofOperations counterState ⟨[], []⟩
    [(.ofKind flag.key .receive, receiveBody), (.ofKind flag.key .query, queryBody)]

/-- A package that passes the queries of the kind on outward and counts them. -/
def relay : Package :=
  ofOperations .nat ⟨[.ofKind flag.key .query], []⟩
    [(.ofKind flag.key .query, .mk [
      .op .bool (.ofKind flag.key .query) noStatics [1, 0],
      .compute .nat (.function countNext.key noStatics [3]),
      .compute (.tuple [.nat, .bool]) (.tuple [0, 1])] 0)]

/-- What code under the provider gives: the two handles that it received, the answer at the
second, and the provider's last state. -/
def received : Ty := .tuple [.tuple [flagHandle, flagHandle, .bool], counterState]

/-- What code under the provider runs: it receives twice and asks the second handle, and
gives the two handles and the answer. -/
def receiveTwice : Body := .mk [
  .op flagHandle (.ofKind flag.key .receive) noStatics [],
  .op flagHandle (.ofKind flag.key .receive) noStatics [],
  .compute (.tuple []) (.tuple []),
  .op .bool (.ofKind flag.key .query) noStatics [1, 0],
  .compute (.tuple [flagHandle, flagHandle, .bool]) (.tuple [3, 2, 0])] 0

/-- Code under the provider, from the count 0 and the table that holds false at 0 and true at
1. -/
def user : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := [counter.signature]
  signature := ⟨0, [], received, ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 0)),
    .compute .bool (.boolean false),
    .compute .bool (.boolean true),
    .compute table (.tuple [1, 0]),
    .compute counterState (.tuple [3, 0]),
    .run received receiveTwice 0 [] [] 0] 0

/-- A package of the declared operation only: it counts the ticks. -/
def ticker : Package :=
  ofOperations .nat ⟨[], []⟩ [(tick.key, .mk [
    .compute .nat (.function countNext.key noStatics [0]),
    .compute (.tuple [.nat, .nat]) (.tuple [0, 1])] 0)]

/-- Code under the relay: it receives a handle from outside and asks it through the relay. -/
def asker : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := [relay.signature]
  signature := ⟨0, [], .tuple [.bool, .nat],
    ⟨[.ofKind flag.key .receive, .ofKind flag.key .query], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 0)),
    .run (.tuple [.bool, .nat]) (.mk [
      .op flagHandle (.ofKind flag.key .receive) noStatics [],
      .compute (.tuple []) (.tuple []),
      .op .bool (.ofKind flag.key .query) noStatics [1, 0]] 0) 0 [] [] 0] 0

/-- Code under the package of the declared operation: it ticks once from the count 0. -/
def ticking : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := [ticker.signature]
  signature := ⟨0, [], .tuple [.nat, .nat], ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 0)),
    .run (.tuple [.nat, .nat]) (.mk [.op .nat tick.key noStatics []] 0) 0 [] [] 0] 0

def counterInHand : ResolvedPackage := .mk counter 0 [] [] [] []
def userInHand : Resolved := .mk user 0 [] [] [] [(counterInHand, [])]
def relayInHand : ResolvedPackage := .mk relay 0 [] [] [] []
def askerInHand : Resolved := .mk asker 0 [] [] [] [(relayInHand, [])]
def tickerInHand : ResolvedPackage := .mk ticker 0 [] [] [] []
def tickingInHand : Resolved := .mk ticking 0 [] [] [] [(tickerInHand, [])]

/-! ## The provider and the relay -/

-- The provider, the relay and the code under each pass their checks.
example : counter.check = .ok () := by decide +kernel
example : relay.check = .ok () := by decide +kernel
example : user.check = .ok () := by decide +kernel
example : asker.check = .ok () := by decide +kernel
example : ticker.check = .ok () := by decide +kernel
example : ticking.check = .ok () := by decide +kernel

-- The provider makes handles, and code in hand that holds it is checked code: whether code in
-- hand makes a handle is no part of its check.
example : counter.makesNoHandle = false := by decide +kernel
example : counterInHand.checked vocabulary false = true := by decide +kernel
example : counterInHand.makesNoHandle = false := by decide +kernel
example : userInHand.checked vocabulary = true := by decide +kernel
example : userInHand.makesNoHandle = false := by decide +kernel
/-- A kind of the same form that takes a type of data as its static argument. -/
def tagged : KindDecl := { flag with key := key% "tagged", statics := ⟨0, [.data]⟩ }

/-- A provider of that kind whose receive makes two handles: one at the kind's own parameter, which
it gives, and one at `type`, which is bound as a handle at the Booleans. -/
def making (type : Ty) : Package :=
  let own : Ty := .handle tagged.key [] [.parameter 0 []]
  { ofOperations .nat ⟨[], []⟩ [(.ofKind tagged.key .receive, .mk [
      .compute (.handle tagged.key [] [.bool]) (.namedHandle tagged.key ⟨[], [type]⟩ 0),
      .compute own (.namedHandle tagged.key ⟨[], [.parameter 0 []]⟩ 1),
      .compute (.tuple [.nat, own]) (.tuple [2, 0])] 0)] with
    vocabulary := { vocabulary with kinds := [tagged] } }

-- The static arguments of a handle that is made are those of its type and in scope. A size that is
-- not in scope is refused as such, and a primitive type or a kind that has no declaration is named.
example : [.bool, .nat, .bounded (.parameter 9), .primitive key% "fild",
      .handle key% "flog" [] []].map (fun type => (making type).check) =
    [.ok (), .error (.type "handle"), .error (.scope "handle"),
      .error (.undeclared (.type key% "fild") "handle"),
      .error (.undeclared (.kind key% "flog") "handle")] := by decide +kernel
-- The relay provides an operation of the kind and makes no handle, and neither does code in
-- hand that holds it; its reach provides a kind, so whether it makes one is read off the code.
example : relay.makesNoHandle = true := by decide +kernel
example : relayInHand.checked vocabulary false = true := by decide +kernel
example : askerInHand.checked vocabulary = true := by decide +kernel
example : askerInHand.makesNoHandle = true := by decide +kernel
example : askerInHand.providesNoKind = false := by decide +kernel
-- No package in the reach of the code under the ticker provides a kind.
example : tickingInHand.checked vocabulary = true := by decide +kernel
example : tickingInHand.providesNoKind = true := by decide +kernel

/-! ## The two expressions elsewhere

Each is refused with the error of a provider's expression, before any other rule. The same
expressions pass in the body of an operation of the handle's kind: in the provider above, and
in the queries at the end. -/

/-- A definition of the vocabulary of the given statements, with the last value its result. -/
def over (parameters : List Ty) (result : Ty) (statements : List Statement) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, parameters, result, ⟨[], []⟩⟩
  body := .mk statements 0

-- In a definition, with a handle and a natural in scope.
example : (over [flagHandle] .nat [.compute .nat (.handleName 0)]).check =
    .error (.provider "name") := by decide +kernel
example :
    (over [.nat] flagHandle [.compute flagHandle (.namedHandle flag.key noStatics 0)]).check =
      .error (.provider "handle") := by decide +kernel

/-- A description over the vocabulary of the kind: role 0 starts with a handle of the kind as
its witness, and its steps are `steps` and then a public empty tuple. -/
def describing (steps : List Step) : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [⟨false, flagHandle, .tuple [], ⟨[], []⟩, [], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [], []⟩]
    claim := .tuple []
    output := .tuple []
    transcript := .tuple []
    decisionInterface := ⟨[], []⟩ }
  body := .mk (steps ++ [.shared (.compute (.tuple []) (.tuple []))]) [0, 0, 0]

-- In a description, where role 0 holds the handle at 1 and then a natural at 0.
example : (describing [.own 0 (.compute .nat (.natural (.literal 0)))]).check = .ok () := by
  decide +kernel
example : (describing [.own 0 (.compute .nat (.handleName 1))]).check =
    .error (.provider "name") := by decide +kernel
example : (describing [.own 0 (.compute .nat (.natural (.literal 0))),
    .own 0 (.compute flagHandle (.namedHandle flag.key noStatics 0))]).check =
    .error (.provider "handle") := by decide +kernel

-- In the body of a declared operation, with a handle in the state.
example : (ofOperations flagHandle ⟨[], []⟩ [(tick.key, .mk [
      .compute .nat (.handleName 0),
      .compute (.tuple [flagHandle, .nat]) (.tuple [1, 0])] 0)]).check =
    .error (.provider "name") := by decide +kernel
example : (ofOperations .nat ⟨[], []⟩ [(tick.key, .mk [
      .compute flagHandle (.namedHandle flag.key noStatics 0),
      .compute (.tuple [.nat, .nat]) (.tuple [1, 1])] 0)]).check =
    .error (.provider "handle") := by decide +kernel

-- In the body of an operation of another kind: the receive of `mark` makes a handle of
-- `flag`, and its query reads the name of a handle of `flag` in its state.
example :
    (ofOperations counterState ⟨[], []⟩ [(.ofKind mark.key .receive, receiveBody)]).check =
      .error (.provider "handle") := by decide +kernel
example : (ofOperations flagHandle ⟨[], []⟩ [(.ofKind mark.key .query, .mk [
      .compute .nat (.handleName 2),
      .compute .bool (.boolean true),
      .compute (.tuple [flagHandle, .bool]) (.tuple [4, 0])] 0)]).check =
    .error (.provider "name") := by decide +kernel
-- The same query at `flag`, where the handle is of the kind provided, passes, and so does the
-- name of the handle that the query of `mark` is asked through.
example : (ofOperations flagHandle ⟨[], []⟩ [(.ofKind flag.key .query, .mk [
      .compute .nat (.handleName 2),
      .compute .bool (.boolean true),
      .compute (.tuple [flagHandle, .bool]) (.tuple [4, 0])] 0)]).check = .ok () := by
  decide +kernel
example : (ofOperations flagHandle ⟨[], []⟩ [(.ofKind mark.key .query, .mk [
      .compute .nat (.handleName 1),
      .compute .bool (.boolean true),
      .compute (.tuple [flagHandle, .bool]) (.tuple [4, 0])] 0)]).check = .ok () := by
  decide +kernel

/-! ## A description in hand that holds a provider

A description has no package of its own: its check refuses one. So a provider is in the reach
of a description in hand only through the code that fills one of its slots. The check of a
description in hand asks that no filler of its slots or of its packages makes a handle. A
description with one slot, which no role calls, filled by the code under the provider, fits
and its filler is checked code, but it is not a checked description; filled by the code under
the relay, it is. -/

/-- The description of `describing` with no step of its own, and one package of a signature. -/
def describingUnder (package : PackageSignature) : Description :=
  { describing [] with packages := [package] }

example : (describingUnder counter.signature).check = .error (.scope "package") := by
  decide +kernel

/-- The description of `describing` with no step of its own, and one slot of a signature. -/
def describingWith (slot : Signature) : Description :=
  { describing [] with slots := [slot] }

/-- The description in hand, its slot filled. -/
def describedWith (code : Resolved) : ResolvedDescription :=
  .mk (describingWith code.signature) 0 [] [] [(code, [])] [] []

example : (describingWith userInHand.signature).check = .ok () := by decide +kernel
example : (describingWith userInHand.signature).fits vocabulary 0 [] [] [(userInHand, [])] []
    [] = true := by decide +kernel
example : checkedAll vocabulary false [(userInHand, [])] = true := by decide +kernel
example : fillersMakeNoHandle [(userInHand, [])] = false := by decide +kernel
example : (describedWith userInHand).checked vocabulary = false := by decide +kernel
example : (describedWith askerInHand).checked vocabulary = true := by decide +kernel
-- Projection gives a program from the description that holds the provider, since it does not
-- ask the description's check, and that program makes handles.
example : ((describedWith userInHand).program? vocabulary (.live [0])).map
    (·.makesNoHandle) = some false := by decide +kernel

end

/-! ## The bytes of the two expressions

Each has a tag of its own after the tags of the other expressions, and the provider's code is
read back from its bytes. -/

meta section

/-- Whether code is read back from its canonical bytes, with no byte left. -/
def readsBack {α : Type} (read : Bytes.Reader α) (write : α → List UInt8) (value : α) : Bool :=
  match Bytes.readWhole read (write value) with
  | .ok back => write back == write value
  | .error _ => false

#guard Expression.write (.handleName 3) == [8, 3]
#guard (Expression.write (.namedHandle key% "flag" ⟨[], []⟩ 1)).head? == some 9
#guard [Expression.handleName 3, .namedHandle key% "flag" ⟨[.literal 1], [.bool]⟩ 2].all
  (readsBack Expression.read Expression.write)
#guard readsBack Package.read Package.write
  { vocabulary := ⟨[], [], [], []⟩, families := [], interfaces := [], slots := [],
    packages := [], naturals := 0, parameters := [], state := .nat, uses := ⟨[], []⟩,
    operations := [(.ofKind key% "flag" .receive, .mk [
      .compute .nat (.handleName 1),
      .compute (.handle key% "flag" [] []) (.namedHandle key% "flag" ⟨[], []⟩ 0)] 0)] }

end

end QuodTests.Datum.Check.Provider
