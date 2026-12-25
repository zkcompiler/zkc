module

public meta import QuodSchemesTests.Support.RunFunctions
public meta import QuodTests.Datum.Check.Holding

/-!
# The forms of the language as cases of the native interpreter

Small programs whose result shows how a form is run: each form of a natural and of a size, the
arms of a branch, the exits, a loop and a search, an operation that the world answers, a call at
leading naturals with a family of types, packages one inside another, and a package that holds a
kind.

A program is chosen so that another reading of its form gives another result: the round of a loop
adds each index and each item with a weight of its own, a family takes two arguments that count
differently, and a package appends its naturals, the operation's and the type's format to a
string of bytes.
-/

namespace QuodSchemesTests.Support.RunForms

open Demonstrandum Quod.Datum
open QuodSchemesTests.Support.RunCases QuodSchemesTests.Support.RunFunctions
open DemonstrandumTests.Kinds (counting)

public meta section

def noStatics : StaticArgs := ⟨[], []⟩
def empty : Ty := .tuple []

/-- A statement that adds two naturals. -/
def adding (left right : Nat) : Statement :=
  .compute .nat (.function Core.natAdd.key noStatics [left, right])

def natural (value : NatExpr) : Statement := .compute .nat (.natural value)

/-- The bytes of a value at a type. -/
def written (type : Ty) (value : Nat) : Statement :=
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal 0], [type]⟩ [value])

def joined (left right : Nat) : Statement :=
  .compute .bytes (.function Core.bytesConcat.key noStatics [left, right])

/-- An empty tuple, and the pair of a state and it: the end of a body that replies nothing. -/
def replied (state : Ty) (position : Nat) : List Statement :=
  [.compute empty (.tuple []), .compute (.tuple [state, empty]) (.tuple [position + 1, 0])]

/-- The least natural that is a result, of a body with one statement. -/
def arm (value : Nat) : Body := .mk [natural (.literal value)] 0

/-! ## Naturals and sizes -/

/-- Each operation on naturals at naturals where it stops, where it is zero, and beside. -/
def naturals : List (Runs counting) :=
  let first := NatExpr.parameter 0
  let second := NatExpr.parameter 1
  [("literal", .literal (2 ^ 80)), ("add", .add first second), ("sub", .sub first second),
    ("mul", .mul first second), ("div", .div first second), ("pow", .pow first second),
    ("bitLength", .bitLength first)].map fun (name, value) =>
      ⟨s!"natural.{name}", alone (program 2 [] .nat [natural value]),
        [[0, 0], [7, 2], [7, 7], [2, 7], [7, 0], [0, 7], [1, 1]].map (·, [])⟩

/-- Each form of a size as the bound of a natural that is read: the bound decides the result. -/
def sizes : List (Runs counting) :=
  let first := Size.parameter 0
  let second := Size.parameter 1
  [("sum", .sum ((Size.index 0).add first) second),
    ("nested", .sum (.sum (((Size.index 0).mul (.index 1)).add (.index 0)) first) second),
    ("two", (Size.two first).mul second), ("select", .select [5, 9, 40] first),
    ("polynomial", (first.mul first).add ((Size.literal 3).mul second))].map fun (name, size) =>
      let type : Ty := .variant [empty, .bounded size]
      ⟨s!"size.{name}", alone (program 2 [.nat] type
          [.compute type (.function Core.boundedOf.key ⟨[size], []⟩ [0])]),
        [[0, 0], [1, 2], [2, 1], [3, 4]].flatMap fun naturals =>
          [0, 1, 4, 5, 8, 9, 17, 18, 21, 22, 31, 32, 39, 40].map fun value =>
            (naturals, [nat value])⟩

/-! ## Expressions, branches and exits -/

def tuples : Runs counting :=
  let pair : Ty := .sequence .nat (.literal 2)
  let result : Ty := .tuple [pair, .nat, .bytes, .bool, .nat]
  ⟨"expression", alone (program 0 [.nat, .nat, .nat] result [
      .compute pair (.sequence [2, 0]),
      .compute .bytes (.bytes ⟨#[0, 128, 255]⟩),
      .compute .bool (.boolean true),
      .compute (.tuple [.nat, .nat]) (.tuple [4, 5]),
      .compute .nat (.project 0 1),
      .compute result (.tuple [4, 6, 3, 2, 0])]), [([], [nat 1, nat 2, nat 3])]⟩

def branches : List (Runs counting) :=
  let three : Ty := .variant [empty, .nat, .bool]
  let ending := fun which : Exit => alone (program 0 [.bool] .nat
    [.branch .nat .boolean 0 [arm 1, .mk [.exit which, .branch .nat .variant 0 []] 0]])
  let decisions := [([], [bool false]), ([], [bool true])]
  [⟨"branch.natural", alone (program 0 [.nat] .nat
      [.branch .nat .natural 0 [arm 10, arm 11, arm 12]]),
      [0, 1, 2, 3, 2 ^ 70].map fun value => ([], [nat value])⟩,
    ⟨"branch.variant", alone (program 0 [.nat, three] .nat
      [.branch .nat .variant 0 [arm 10, .mk [] 0, arm 5]]),
      [.inject 0 (.tuple []), .inject 1 (nat 8), .inject 2 (bool true)].map
        fun value => ([], [nat 3, value])⟩,
    ⟨"branch.scope", alone (program 0 [.nat, three] .nat [
        .branch .nat .variant 0 [arm 10, .mk [adding 0 0, adding 0 0] 0, .mk [] 2],
        adding 0 2]),
      [.inject 0 (.tuple []), .inject 1 (nat 8), .inject 2 (bool true)].map
        fun value => ([], [nat 300, value])⟩,
    ⟨"exit.stop", ending .stop, decisions⟩, ⟨"exit.reject", ending .reject, decisions⟩]

/-! ## Rounds -/

/-- A loop over two sequences, one of items with a bound by position. The state is multiplied by
ten in each round and has added to it seven times the rounds before, the rounds after, the first
item and twice the second; the round gives its first item and the state that it was given. -/
def rounds : Runs counting :=
  let item : Ty := .tuple [.bounded unevenBound, .nat]
  let result : Ty := .tuple [.nat, .sequence item (.parameter 0)]
  let body : Body := .mk [
    natural (.add (.mul (.literal 7) (.index 0)) (.index 1)),
    adding 0 2, adding 2 2, adding 1 0,
    natural (.literal 10),
    .compute .nat (.function Core.natMul.key noStatics [0, 5]),
    adding 0 2,
    .compute item (.tuple [9, 7]),
    .compute (.tuple [.nat, item]) (.tuple [1, 0])] 0
  ⟨"loop", alone (program 1 [.sequence (.bounded unevenBound) (.parameter 0),
      .sequence .nat (.parameter 0), .nat] result
      [.loop result (.parameter 0) .nat 0 [2, 1] item body]),
    [([0], [row [], row [], nat 3]),
      ([3], [row [nat 4, nat 5, nat 6], row [nat 100, nat 200, nat 300], nat 3])]⟩

/-- A search for the first item above a bound: the round and what is carried there, or what is
carried after the last round. -/
def searching : Runs counting :=
  let pair : Ty := .tuple [.nat, .nat]
  let result : Ty := .variant [.nat, pair]
  let body : Body := .mk [
    .compute .bool (.function Core.natLt.key noStatics [3, 1]),
    .branch result .boolean 0 [
      .mk [adding 1 2, .compute result (.inject 0 0)] 0,
      .mk [natural (.index 0), .compute pair (.tuple [0, 3]), .compute result (.inject 1 0)] 0]] 0
  ⟨"search", alone (program 1 [.sequence .nat (.parameter 0), .nat, .nat] result
      [.search result (.parameter 0) .nat 0 [2] pair body]),
    [([3], [row [nat 1, nat 2, nat 3], nat 9, nat 0]),
      ([3], [row [nat 1, nat 20, nat 30], nat 9, nat 0]), ([0], [row [], nat 9, nat 4])]⟩

/-- A search in each round of a loop, for as many rounds as the loop has run before. It finds
nothing, and adds to what it carries seven times its own rounds before and those of the loop. -/
def nestedSearch : Runs counting :=
  let found : Ty := .variant [.nat, .nat]
  let result : Ty := .tuple [.nat, .sequence found (.parameter 0)]
  ⟨"search.nested", alone (program 1 [.nat] result [
      .loop result (.parameter 0) .nat 0 [] found (.mk [
        .search found (.index 0) .nat 0 [] .nat (.mk [
          natural (.add (.mul (.literal 7) (.index 0)) (.index 2)),
          adding 0 1,
          .compute found (.inject 0 0)] 0),
        .compute (.tuple [.nat, found]) (.tuple [1, 0])] 0)]),
    [([4], [nat 5])]⟩

/-! ## Operations that the world answers -/

/-- Each operation of the core, answered by the world. -/
def core : Runs counting :=
  let five : Ty := .bounded (.literal 5)
  let result : Ty := .tuple [.nat, five, .bool, .bytes, five]
  let code : Def := { program 0 [] result [
      .op .nat Core.receive.key ⟨[], [.nat]⟩ [],
      .op five Core.coin.key ⟨[], [five]⟩ [],
      .op .bool Core.getCoin.key ⟨[], [.bool]⟩ [],
      .op .bytes Core.receiveFrom.key ⟨[.literal 1, .literal 2], [.bytes]⟩ [],
      .op five Core.sample.key ⟨[], [five]⟩ [],
      .op empty Core.send.key ⟨[], [.nat]⟩ [4],
      .op empty Core.sendTo.key ⟨[.literal 2, .literal 1], [.bytes]⟩ [2],
      .compute result (.tuple [6, 5, 4, 3, 2])] with
    signature := ⟨0, [], result, ⟨[Core.send.key, Core.receive.key, Core.coin.key,
      Core.getCoin.key, Core.sendTo.key, Core.receiveFrom.key, Core.sample.key], []⟩⟩ }
  ⟨"operation.core", alone code, [([], [])]⟩

/-- What is received has a type that differs by the round: an operation's static values are read
in the scope of the rounds around it, two of them here. -/
def received : Runs counting :=
  let item : Ty := .tuple [.bounded unevenBound, .sequence .bool ((Size.index 0).add (.index 3))]
  let inner : Ty := .tuple [empty, .sequence item (.literal 2)]
  let outer : Ty := .sequence (.sequence (.tuple [.bounded unevenBound,
    .sequence .bool ((Size.index 0).add (.index 3))]) (.literal 2)) (.literal 3)
  let result : Ty := .tuple [empty, outer]
  let code : Def := { program 0 [] result [
      .compute empty (.tuple []),
      .loop result (.literal 3) empty 0 [] (.sequence item (.literal 2)) (.mk [
        .loop inner (.literal 2) empty 0 [] item (.mk [
          .op item Core.receiveFrom.key ⟨[.index 0, .index 2], [item]⟩ [],
          .compute empty (.tuple []),
          .compute (.tuple [empty, item]) (.tuple [0, 1])] 0),
        .compute empty (.project 0 0),
        .compute (.sequence item (.literal 2)) (.project 1 1),
        .compute (.tuple [empty, .sequence item (.literal 2)]) (.tuple [1, 0])] 0)] with
    signature := ⟨0, [], result, ⟨[Core.receiveFrom.key], []⟩⟩ }
  ⟨"operation.rounds", alone code, [([], [])]⟩

/-! ## Calls and packages -/

/-- A call at a leading natural of the filler and two of the call, with a family of types of two
arguments. The callee reads the bytes of its value at the family, whose bound is the instance's
natural and three times the first argument and the second, and gives ten times its first natural
less its second. -/
def call : Runs counting :=
  let used : Ty := .parameter 0 [.parameter 0, .parameter 1]
  let read : Ty → Ty := fun type => .variant [empty, .tuple [type, .bytes]]
  let callee : Def := { program 2 [.nat] (.tuple [read used, .nat]) [
      written .nat 0,
      .compute (read used) (.function Core.formatRead.key ⟨[.literal 0], [used]⟩ [0]),
      natural (.sub (.mul (.literal 10) (.parameter 0)) (.parameter 1)),
      .compute (.tuple [read used, .nat]) (.tuple [1, 0])] with
    families := [⟨2, .data⟩] }
  let three := (Size.literal 3).mul
  let bound : Ty := .bounded ((((Size.parameter 0).add (three (.index 1))).add (.index 0)).add
    (.literal 1))
  let shown : Size → Ty := fun last =>
    .tuple [read (.bounded (((Size.literal 100).add (three (.parameter 0))).add last)), .nat]
  let caller : Def := program 1 [.nat] (shown (.literal 7))
    [.call (shown (.literal 7)) 0 [.parameter 0, .literal 7] [0]]
    (slots := [⟨2, [.nat], shown (.parameter 1), ⟨[], []⟩⟩])
  ⟨"call.family", .mk caller 0 [] [] [(.mk callee 1 [bound] [] [] [], [.literal 99])] [],
    [0, 109, 110, 111, 121, 122, 123].flatMap fun value =>
      [1, 5].map fun natural => ([natural], [nat value])⟩

/-- A package with a vocabulary of nothing whose state is bytes. -/
def package (naturals : Nat) (parameters : List Ty) (uses : List OperationKey)
    (operations : List (OperationKey × Body)) (families : List FamilySignature := []) :
    Package where
  vocabulary := ⟨[], [], [], []⟩
  families := families
  interfaces := []
  slots := []
  packages := []
  naturals := naturals
  parameters := parameters
  state := .bytes
  uses := ⟨uses, []⟩
  operations := operations
  holds := []

/-- Two packages, one inside the other. The inner takes `sendTo` at its two naturals and a type,
writes the value, its own natural and the operation's two, and its parameter, and performs a
`send` with what it wrote before, which the outer one takes; the outer appends what is sent. -/
def packages : Runs counting :=
  let sent : Ty := .parameter 0 []
  let log := package 1 [.bytes] [Core.send.key] [(Core.sendTo.key, .mk ([
    written sent 0,
    joined 2 0,
    natural (.add (.mul (.literal 100) (.parameter 0))
      (.add (.mul (.literal 10) (.parameter 1)) (.parameter 2))),
    written .nat 0,
    joined 2 0,
    joined 0 7,
    .op empty Core.send.key ⟨[], [.bytes]⟩ [5],
    .compute (.tuple [.bytes, empty]) (.tuple [1, 0])]) 0)]
  let gather := package 0 [] [] [(Core.send.key,
    .mk ([written sent 0, joined 2 0] ++ replied .bytes 0) 0)]
  let inner : Ty := .tuple [empty, .bytes]
  let outer : Ty := .tuple [inner, .bytes]
  let code := program 1 [.nat, .bytes] outer [
    .run outer (.mk [
      .run inner (.mk [
        .op empty Core.sendTo.key ⟨[.literal 2, .literal 3], [.nat]⟩ [1],
        .op empty Core.sendTo.key ⟨[.literal 4, .literal 5], [.bytes]⟩ [1],
        .op empty Core.send.key ⟨[], [.nat]⟩ [3]] 0) 1 [.parameter 0] [0] 0] 0) 0 [] [] 0]
    (packages := [gather.signature, log.signature])
  ⟨"package.nested", .mk code 0 [] [] []
    [(.mk gather 0 [] [] [] [], []), (.mk log 0 [] [] [] [], [])],
    [([9], [nat 300, bytes [170, 187]])]⟩

/-- A package with a family of its own that takes a `send` at any type: the format of its
parameter is at its own family, and that of what is sent at the operation's type. -/
def packageFamily : Runs counting :=
  let keeps := package 0 [.parameter 0 []] [] [(Core.send.key,
    .mk ([written (.parameter 0 []) 2, written (.parameter 1 []) 1, joined 1 0, joined 4 0] ++
      replied .bytes 0) 0)] (families := [⟨0, .data⟩])
  let filler : ResolvedPackage := .mk keeps 0 [.nat] [] [] []
  let result : Ty := .tuple [empty, .bytes]
  let code := program 0 [.nat, .bytes] result
    [.run result (.mk [.op empty Core.send.key ⟨[], [.bytes]⟩ [0]] 0) 0 [] [1] 0]
    (packages := [filler.signature])
  ⟨"package.family", .mk code 0 [] [] [] [(filler, [])],
    [([], [nat 300, bytes [170, 187]])]⟩

/-! ## Packages that provide or hold a kind -/

section Kinds

open QuodTests.Datum.Check.Provider QuodTests.Datum.Check.Holding

/-- Code under the package that holds one kind and serves the other as a provider. -/
def asksMixed : Def := under [mixed] [] (.tuple [.bool, .bool]) [
  .compute .bool (.boolean false),
  .op flagHandle flagSend ⟨[], []⟩ [0],
  .op markHandle markReceive ⟨[], []⟩ [],
  .compute empty (.tuple []),
  .op .bool flagQuery ⟨[], []⟩ [2, 0],
  .op .bool markQuery ⟨[], []⟩ [2, 1],
  .compute (.tuple [.bool, .bool]) (.tuple [1, 0])]

def kinds : List (Runs counting) :=
  let linked := fun (code : Def) (packages : List Package) => Resolved.mk code 0 [] [] []
    (packages.map fun package => (.mk package 0 [] [] [] [], []))
  [⟨"kind.held", linked asksAll [keeper], [0, 3].map fun count => ([], [nat count])⟩,
    ⟨"kind.mixed", linked asksMixed [mixed], [0, 3].map fun count => ([], [nat count])⟩,
    ⟨"kind.inside", linked own [keeper, sender], [([], [nat 0])]⟩]

end Kinds

/-- The programs of the forms with their runs. -/
def all : List (Runs counting) :=
  naturals ++ sizes ++ [tuples] ++ branches ++
    [rounds, searching, nestedSearch, core, received, call, packages, packageFamily] ++ kinds

end

end QuodSchemesTests.Support.RunForms
