module

public import QuodTests.Datum.Check.Provider
import Quod.Datum.Resolved
import Quod.Codec.Resolved

/-!
# A package that holds a kind

The keeper holds two kinds of oracle message: for a handle of `flag` a Boolean, and for a handle
of `mark` a natural. Its bodies have what is held where a body of a provider has a handle. It
passes its check, and so does code under it. Then each rule of what a package holds, and each rule
of a body under a package that holds, refuses something, beside a case that differs in that alone
and is accepted; and a package that holds nothing is asked none of them.
Where a handle of a held kind may not go is `QuodTests.Datum.Check.Confined`.
-/

namespace QuodTests.Datum.Check.Holding

open Quod.Datum QuodTests.Datum.Check.Provider

@[expose] public section

/-- The type of a handle of the other kind. -/
def markHandle : Ty := mark.handle

def flagSend : OperationKey := .ofKind flag.key .send
def flagReceive : OperationKey := .ofKind flag.key .receive
def flagQuery : OperationKey := .ofKind flag.key .query
def markReceive : OperationKey := .ofKind mark.key .receive
def markQuery : OperationKey := .ofKind mark.key .query

/-- What is sent is what is held. In scope are the payload and the state. -/
def sendBody : Body := .mk [.compute (.tuple [.nat, .bool]) (.tuple [1, 0])] 0

/-- What is held of a flag that is received is true. In scope is the state. -/
def heldTrue : Body := .mk [
  .compute .bool (.boolean true),
  .compute (.tuple [.nat, .bool]) (.tuple [1, 0])] 0

/-- The answer is what is held, and the state counts on. In scope are the index, the value held
and the state. -/
def answerBody : Body := .mk [
  .compute .nat (.function countNext.key noStatics [2]),
  .compute (.tuple [.nat, .bool]) (.tuple [0, 2])] 0

/-- What is held of a mark that is received is the state. -/
def heldCount : Body := .mk [.compute (.tuple [.nat, .nat]) (.tuple [0, 0])] 0

/-- Whether what is held is zero. -/
def isZero : Body := .mk [
  .branch .bool .natural 1 [.mk [.compute .bool (.boolean true)] 0,
    .mk [.compute .bool (.boolean false)] 0],
  .compute (.tuple [.nat, .bool]) (.tuple [3, 0])] 0

/-- A package of the given operations that holds the given kinds, with a count for its state. -/
def holding (holds : List (Key × Ty)) (operations : List (OperationKey × Body))
    (uses : Interface := ⟨[], []⟩) : Package :=
  { ofOperations .nat uses operations with holds := holds }

/-- The keeper: it holds a Boolean for each flag and a natural for each mark, and its state
counts the queries of a flag. -/
def keeper : Package :=
  holding [(flag.key, .bool), (mark.key, .nat)]
    [(flagSend, sendBody), (flagReceive, heldTrue), (flagQuery, answerBody),
      (markReceive, heldCount), (markQuery, isZero)]

/-- Code whose one statement runs a body under the first of the given packages, from the count
that is its last parameter, and gives the body's result and the last count. -/
def under (packages : List Package) (parameters : List Ty) (result : Ty)
    (body : List Statement) (interface : Interface := ⟨[], []⟩) (slots : List Signature := [])
    (interfaces : List InterfaceBound := []) (families : List FamilySignature := []) : Def where
  vocabulary := vocabulary
  families := families
  interfaces := interfaces
  slots := slots
  packages := packages.map (·.signature)
  signature := ⟨0, parameters ++ [.nat], .tuple [result, .nat], interface⟩
  body := .mk [.run (.tuple [result, .nat]) (.mk body 0) 0 [] [] 0] 0

/-- A flag received, false sent as a flag and a mark received; each is asked, and the three
answers are given. -/
def askAll : List Statement := [
  .op flagHandle flagReceive noStatics [],
  .compute .bool (.boolean false),
  .op flagHandle flagSend noStatics [0],
  .op markHandle markReceive noStatics [],
  .compute (.tuple []) (.tuple []),
  .op .bool flagQuery noStatics [4, 0],
  .op .bool flagQuery noStatics [3, 1],
  .op .bool markQuery noStatics [3, 2],
  .compute (.tuple [.bool, .bool, .bool]) (.tuple [2, 1, 0])]

/-- Code that asks each message of the keeper. -/
def asksAll : Def := under [keeper] [] (.tuple [.bool, .bool, .bool]) askAll

def keeperInHand : ResolvedPackage := .mk keeper 0 [] [] [] []
def asksAllInHand : Resolved := .mk asksAll 0 [] [] [] [(keeperInHand, [])]

/-! ## The keeper and the code under it -/

example : keeper.check = .ok () := by decide +kernel
example : asksAll.check = .ok () := by decide +kernel
example : keeperInHand.checked vocabulary false = true := by decide +kernel
example : asksAllInHand.checked vocabulary = true := by decide +kernel
-- The signature shows the kinds that are held, which is all that the check of code under the
-- package sees of them.
example : keeper.signature.holds = [flag.key, mark.key] := rfl
-- No body writes the expression that makes a handle. The package makes handles all the same.
example : (keeper.operations.map (·.2)).all (·.makesNoHandle) = true := by decide +kernel
example : keeper.makesNoHandle = false := by decide +kernel
example : asksAllInHand.makesNoHandle = false := by decide +kernel

/-! ## A body of a held kind has no handle -/

/-- The keeper with another body for one operation. -/
def keeperWith (key : OperationKey) (body : Body) : Package :=
  { keeper with operations :=
      keeper.operations.map fun entry => if entry.1 = key then (key, body) else entry }

example : (keeperWith flagQuery answerBody).check = .ok () := by decide +kernel
-- A query that reads a name, of what stands where a provider's handle does; a receive and a
-- send that make a handle.
example : (keeperWith flagQuery (.mk [
      .compute .nat (.handleName 1),
      .compute (.tuple [.nat, .bool]) (.tuple [0, 2])] 0)).check =
    .error (.provider "name") := by decide +kernel
example : [flagReceive, flagSend].map (fun key => (keeperWith key (.mk [
      .compute .nat (.natural (.literal 0)),
      .compute flagHandle (.namedHandle flag.key noStatics 0),
      .compute (.tuple [.nat, flagHandle]) (.tuple [1, 0])] 0)).check) =
    [.error (.provider "handle"), .error (.provider "handle")] := by decide +kernel
-- A receive that gives a value of another type than the one held.
example : (keeperWith flagReceive heldCount).check = .error (.type "reply") := by decide +kernel
-- A send with nothing held is a send of a provider: it is to give a handle.
example : (holding [] [(flagSend, sendBody)]).check = .error (.type "reply") := by decide +kernel

/-- A package that holds `flag` and serves `mark` as a provider does: the receive of a mark
makes the handle that the state names. -/
def mixed : Package := holding [(flag.key, .bool)] [(flagSend, sendBody), (flagQuery, answerBody),
  (markReceive, .mk [
    .compute markHandle (.namedHandle mark.key noStatics 0),
    .compute (.tuple [.nat, markHandle]) (.tuple [1, 0])] 0),
  (markQuery, .mk [
    .compute .nat (.handleName 1),
    .compute .bool (.boolean true),
    .compute (.tuple [.nat, .bool]) (.tuple [1, 0])] 0)]

-- The meaning of a kind is chosen kind by kind.
example : mixed.check = .ok () := by decide +kernel
example : { mixed with holds := mixed.holds ++ [(mark.key, Ty.nat)] }.check =
    .error (.provider "handle") := by decide +kernel

/-! ## The rules of what is held -/

-- A kind is held once.
example : { keeper with holds := [(flag.key, .bool), (mark.key, .nat), (flag.key, .bool)] }.check =
    .error (.order "holds") := by decide +kernel

-- A kind that is held is queried.
example : (holding [(flag.key, .bool)] [(flagSend, sendBody), (flagQuery, answerBody)]).check =
    .ok () := by decide +kernel
example : (holding [(flag.key, .bool)] [(flagSend, sendBody)]).check =
    .error (.role "queried") := by decide +kernel

-- The state and what is held are data: neither holds a handle.
example : { keeper with state := flagHandle }.check = .error (.role "held") := by decide +kernel
example : { keeper with
      holds := [(flag.key, .bool), (mark.key, .tuple [.nat, flagHandle])] }.check =
    .error (.role "held") := by decide +kernel
-- Of a type that a family gives, that is known where the family is one of data.
example : [TypeClass.data, .any].map (fun bound =>
      ({ keeper with families := [⟨0, bound⟩], state := .parameter 0 [] } : Package).heldRules.map
        (·.1)) = [List.replicate 8 true,
      List.replicate 3 true ++ false :: List.replicate 4 true] := by decide +kernel

-- The kind that is held is declared, and what is held of it is written in scope, with sizes in
-- scope, and with types and kinds that the vocabulary declares, though no body gives a value of the
-- type.
example : [.bool, .bounded (.parameter 99), .sequence .bool (.index 7),
      .primitive key% "no.such.type", .handle key% "no.such.kind" [] []].map
      (fun held => (holding [(flag.key, held)]
        [(flagQuery, .mk [.compute .bool (.boolean true),
          .compute (.tuple [.nat, .bool]) (.tuple [3, 0])] 0)]).check) =
    [.ok (), .error (.scope "held"), .error (.scope "held"),
      .error (.undeclared (.type key% "no.such.type") "held"),
      .error (.undeclared (.kind key% "no.such.kind") "held")] := by
  decide +kernel
example : (holding [(key% "none", .bool)] []).heldRules.map (·.2) =
    [.order "holds", .role "queried", .role "taken", .role "held",
      .undeclared (.kind key% "none") "held"] := by
  decide +kernel

/-- A package that holds a flag and answers its query alone, over a vocabulary. -/
def holdsFlag (vocabulary : Vocabulary) : Package :=
  { holding [(flag.key, .bool)] [(flagQuery, answerBody)] with vocabulary }

example : ((holdsFlag vocabulary).check, (holdsFlag { vocabulary with kinds := [mark] }).check) =
    (.ok (), .error (.undeclared (.kind flag.key) "signature")) := by decide +kernel

/-- An operation and a kind of a key that the vocabulary does not declare. -/
def misspelt : Key := key% "falg"

-- A package is refused for such a key before the rules of what is held: for the operation, where a
-- body answers one of this key, and for the kind, where one is held.
example : [holding [(flag.key, .bool)] [(flagQuery, answerBody), (.declared misspelt, sendBody)],
      holding [(misspelt, .bool)] [(flagQuery, answerBody)]].map (fun package =>
        (package.check, (firstRefused package.heldRules))) =
    [(.error (.undeclared (.operation (.declared misspelt)) "signature"), .error (.role "taken")),
      (.error (.undeclared (.kind misspelt) "signature"), .error (.role "queried"))] := by
  decide +kernel

/-- A kind with a natural and a type parameter of a class: a sequence, read whole. -/
def cell (bound : TypeClass) : KindDecl where
  key := key% "cell"
  statics := ⟨1, [bound]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .tuple []
  answer := .sequence (.parameter 0 []) (.parameter 0)
  read := key% "cell.read"
  readArgs := ⟨[.parameter 0], [.parameter 0 []]⟩

/-- The read of a cell. -/
def cellRead : FunctionDecl :=
  ⟨key% "cell.read", ⟨1, [⟨0, .data⟩]⟩, [.sequence (.parameter 0 []) (.parameter 0), .tuple []],
    .sequence (.parameter 0 []) (.parameter 0), false, false⟩

/-- A package with a natural and a family of its own that holds of each cell what is sent, at a type
that is written over the package's parameters and then the kind's. -/
def cellKeeper (own : TypeClass) (held : Ty) : Package :=
  { holding [(key% "cell", held)] [
      (.ofKind key% "cell" .send, .mk [.compute (.tuple [.nat, held]) (.tuple [1, 0])] 0),
      (.ofKind key% "cell" .query, .mk [.compute (.tuple [.nat, held]) (.tuple [2, 1])] 0)] with
    vocabulary := ⟨[], [cellRead], [], [cell .data]⟩
    families := [⟨0, own⟩]
    naturals := 1 }

-- A type parameter of the kind follows the package's families, and is data by the kind's own class.
example : (cellKeeper .any (.sequence (.parameter 1 []) (.parameter 1))).check = .ok () := by
  decide +kernel
example : [TypeClass.data, .any].map (fun own =>
      (cellKeeper own (.tuple [.parameter 0 [], .parameter 1 []])).heldRules.map (·.1)) =
    [List.replicate 6 true, List.replicate 5 true ++ [false]] := by decide +kernel
example : (cellKeeper .data (.sequence (.parameter 1 []) (.parameter 2))).heldRules.map (·.1) =
    List.replicate 4 true ++ [false, true] := by decide +kernel

/-! ## The two rules of a body under a package that holds a kind

Under the keeper a flag's name is a place in the keeper's table, so every flag that a body has
is to be one that the keeper made. -/

/-- A query of the flag at the place given, whose index is computed before it. -/
def askFlag (handle : Nat) : List Statement :=
  [.compute (.tuple []) (.tuple []), .op .bool flagQuery noStatics [handle + 1, 0]]

/-- The provider without its table: its state is a count, its receive makes the handle that the
count names, and its query answers true. -/
def namer : Package := holding [] [
  (flagReceive, .mk [
    .compute flagHandle (.namedHandle flag.key noStatics 0),
    .compute .nat (.function countNext.key noStatics [1]),
    .compute (.tuple [.nat, flagHandle]) (.tuple [0, 1])] 0),
  (flagQuery, .mk [
    .compute .bool (.boolean true),
    .compute (.tuple [.nat, .bool]) (.tuple [3, 0])] 0)]

example : namer.check = .ok () := by decide +kernel

-- A flag in scope where the body stands, and a flag that the body gives: each is refused, and
-- each passes under a package that provides the same operations and does not hold the kind.
example : (under [keeper] [flagHandle] .bool (askFlag 1)).check = .error (.role "holds") := by
  decide +kernel
example : (under [namer] [flagHandle] .bool (askFlag 1)).check = .ok () := by decide +kernel
example : (under [keeper] [] flagHandle [.op flagHandle flagReceive noStatics []]).check =
    .error (.role "holds") := by decide +kernel
example : (under [namer] [] flagHandle [.op flagHandle flagReceive noStatics []]).check =
    .ok () := by decide +kernel
-- In a part of a value too, and not where the handle is of a kind that is not held.
example : (under [mixed] [.sequence (.tuple [.bool, flagHandle]) (.literal 2)] .bool
    [.compute .bool (.boolean true)]).check = .error (.role "holds") := by decide +kernel
example : (under [mixed] [markHandle] .bool [.compute .bool (.boolean true)]).check = .ok () := by
  decide +kernel
-- A value of a type that a family gives may hold a flag, unless the family is one of data.
example : [TypeClass.data, .any].map (fun bound => (under [keeper] [.parameter 0 []] .bool
      [.compute .bool (.boolean true)] ⟨[], []⟩ [] [] [⟨0, bound⟩]).check) =
    [.ok (), .error (.role "holds")] := by decide +kernel

/-- A package that holds a flag and provides no receive of one. -/
def sender : Package :=
  holding [(flag.key, .bool)] [(flagSend, sendBody), (flagQuery, answerBody)]

/-- The same with nothing held: its one operation passes the queries outward. -/
def passing : Package := holding [] [(flagQuery, .mk [
  .op .bool flagQuery noStatics [1, 0],
  .compute (.tuple [.nat, .bool]) (.tuple [3, 0])] 0)] ⟨[flagQuery], []⟩

-- A flag received from outside, by an operation that the package does not provide: refused
-- though the code may perform it around the body. Under a package that holds nothing it passes.
example : sender.check = .ok () := by decide +kernel
example : passing.check = .ok () := by decide +kernel
example : (under [sender] [] .bool (.op flagHandle flagReceive noStatics [] :: askFlag 0)
    ⟨[flagReceive], []⟩).check = .error (.role "operation") := by decide +kernel
example : (under [passing] [] .bool (.op flagHandle flagReceive noStatics [] :: askFlag 0)
    ⟨[flagReceive, flagQuery], []⟩).check = .ok () := by decide +kernel
-- An operation of a kind that is not held is performed around the package as elsewhere.
example : (under [sender] [] .bool [.op markHandle markReceive noStatics [],
    .compute .bool (.boolean true)] ⟨[markReceive], []⟩).check = .ok () := by decide +kernel

/-- A slot that gives a Boolean and performs what its interface says. -/
def slot (interface : Interface) : Signature := ⟨0, [], .bool, interface⟩

-- By a slot whose interface has the operation, or a parameter that may be bound to it.
example : (under [sender] [] .bool [.call .bool 0 [] []] ⟨[flagReceive], []⟩
    [slot ⟨[flagReceive], []⟩]).check = .error (.role "interface") := by decide +kernel
example : (under [sender] [] .bool [.call .bool 0 [] []] ⟨[], [.direct 0]⟩
    [slot ⟨[], [.direct 0]⟩] [.any]).check = .error (.role "interface") := by decide +kernel
example : (under [passing] [] .bool [.call .bool 0 [] []] ⟨[flagQuery], [.direct 0]⟩
    [slot ⟨[], [.direct 0]⟩] [.any]).check = .ok () := by decide +kernel
-- A parameter that is bound to queries alone makes no handle.
example : (under [sender] [] .bool [.call .bool 0 [] []] ⟨[], [.direct 0]⟩
    [slot ⟨[], [.direct 0]⟩] [.queries]).check = .ok () := by decide +kernel

-- What a body may perform, where a coin, the operations of a flag and three parameters are
-- allowed around it.
example : ((under [] [] .bool [] ⟨[], []⟩ [] [.localOnly, .queries]).place false).under
      sender.signature
      ⟨[Core.coin.key, flagReceive, flagQuery], [.direct 0, .direct 1, .hear 0]⟩ =
    ⟨[Core.coin.key, flagSend, flagQuery], [.direct 1]⟩ := by decide +kernel
example : ((under [] [] .bool [] ⟨[], []⟩ [] [.localOnly, .queries]).place false).under
      passing.signature
      ⟨[Core.coin.key, flagReceive, flagQuery], [.direct 0, .direct 1, .hear 0]⟩ =
    ⟨[Core.coin.key, flagReceive, flagQuery, flagQuery], [.direct 0, .direct 1, .hear 0]⟩ := by
  decide +kernel

/-! ### Two packages that hold the kind, one inside the other -/

/-- Code that runs a body under a keeper inside a body under a keeper: outside, true is received
as a flag, and inside, false is sent as one; the flag at `asked` is then asked, inside. -/
def nested (outside inside : Package) (asked : Nat) : Def :=
  under [outside, inside] [] .bool [
    .op flagHandle flagReceive noStatics [],
    .compute .nat (.natural (.literal 0)),
    .run (.tuple [.bool, .nat]) (.mk ([
      .compute .bool (.boolean false),
      .op flagHandle flagSend noStatics [0]] ++ askFlag asked) 0) 1 [] [] 0,
    .compute .bool (.project 0 0)]

-- The flag of the outer keeper is in scope at the inner run, whichever flag is asked.
example : [0, 3].map (fun asked => (nested keeper keeper asked).check) =
    [.error (.role "holds"), .error (.role "holds")] := by decide +kernel

/-- Code that runs a body under the sender inside a body under the keeper, with no flag in scope at
either run. -/
def inside (body : List Statement) : Def :=
  under [keeper, sender] [] .bool [
    .compute .nat (.natural (.literal 0)),
    .run (.tuple [.bool, .nat]) (.mk body 0) 1 [] [] 0,
    .compute .bool (.project 0 0)]

/-- Inside, a flag is received, which the keeper outside answers, false is sent as a flag, and the
flag received is asked. -/
def foreign : Def := inside ([
  .op flagHandle flagReceive noStatics [],
  .compute .bool (.boolean false),
  .op flagHandle flagSend noStatics [0]] ++ askFlag 2)

/-- Inside, false is sent as a flag and that flag is asked. -/
def own : Def := inside ([
  .compute .bool (.boolean false),
  .op flagHandle flagSend noStatics [0]] ++ askFlag 0)

-- The keeper's own operation makes no flag inside, though the body around the run may perform it.
example : foreign.check = .error (.role "operation") := by decide +kernel
example : own.check = .ok () := by decide +kernel

/-! ## A package that holds nothing -/

-- It has no rule of what it holds, though its state is a handle and it queries nothing.
example : ({ ofOperations flagHandle ⟨[], []⟩ [] with holds := [] } : Package).check =
    .ok () := by decide +kernel
example : [counter, relay, ticker, namer].all (fun package =>
    package.holds.isEmpty && package.heldRules.isEmpty && package.signature.holds.isEmpty) =
      true := by decide +kernel

/-! ## What a slot for a package shows -/

-- A package that holds a kind fills no slot that says that nothing is held, nor the other way,
-- since the body under the slot was checked against the slot's signature.
example : keeper.signature.fills keeper.signature = true := by decide +kernel
example : keeper.signature.fills { keeper.signature with holds := [] } = false := by
  decide +kernel
example : { keeper.signature with holds := [] }.fills keeper.signature = false := by
  decide +kernel
-- An instance of the package and the package at leading naturals show the kinds that it holds, so
-- the same is said of a filler in hand; and the order of the kinds counts.
example : (keeper.signature.atInstance 1 [] []).holds = [flag.key, mark.key] := rfl
example : (keeper.signature.atLeading 1 [.literal 2]).holds = [flag.key, mark.key] := rfl
example : [keeper, { keeper with holds := [(mark.key, .nat), (flag.key, .bool)] }].map
      (fun filler => (filler.check, (Resolved.mk asksAll 0 [] [] []
        [(.mk filler 0 [] [] [] [], [])]).checked vocabulary)) =
    [(.ok (), true), (.ok (), false)] := by decide +kernel
example : [keeper.signature, { keeper.signature with holds := [] }].map (fun slot =>
      (Resolved.mk { asksAll with packages := [slot] } 0 [] [] []
        [(keeperInHand, [])]).fits vocabulary) = [true, false] := by decide +kernel

/-! ## A flag that another package makes -/

/-- Under the keeper a mark is received and then a flag, which have the names 0 and 1 there. The
namer, run inside from the count that is given, makes a flag, and the keeper is asked for it. -/
def stray (count : Nat) : Def :=
  under [keeper, namer] [] .bool ([
    .op markHandle markReceive noStatics [],
    .op flagHandle flagReceive noStatics [],
    .compute .nat (.natural (.literal count)),
    .run (.tuple [flagHandle, .nat]) (.mk [.op flagHandle flagReceive noStatics []] 0) 1 [] [] 0,
    .compute flagHandle (.project 0 0)] ++ askFlag 0)

-- The keeper would be asked for a flag that it did not make.
example : (stray 0).check = .error (.role "serves") := by decide +kernel
example : keeper.signature.servesApart [flag.key] = true := by decide +kernel
example : namer.signature.servesApart [flag.key] = false := by decide +kernel
example : namer.signature.servesApart [mark.key] = true := by decide +kernel

end

/-! ## The bytes of what is held -/

-- The kinds that are held, each with its type, are the last bytes of a package, and their keys
-- the last bytes of its signature. A package is read back with what it holds.
example : Bytes.readWhole Package.read keeper.write = .ok keeper := Package.read_write.readWhole _
example : Bytes.readWhole PackageSignature.read keeper.signature.write = .ok keeper.signature :=
  PackageSignature.read_write.readWhole _
example : ({ keeper with holds := [] } : Package).write ≠ keeper.write :=
  fun same => nomatch congrArg (·.holds) (Package.write_injective same)
example : keeper.write = ({ keeper with holds := [] } : Package).write.dropLast ++
    Bytes.writeList Package.writeHeld keeper.holds := by decide +kernel
example : namer.write.getLast? = some 0 := by decide +kernel

end QuodTests.Datum.Check.Holding
