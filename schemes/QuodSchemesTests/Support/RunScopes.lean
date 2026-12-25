module

public meta import QuodSchemesTests.Support.RunForms

/-!
# Forms inside one another as cases of the native interpreter

The programs show which scope a static value is read in: the indices of a round and of the round
around it in a natural, in the naturals of a call, in the type and the natural of a function, and
in the naturals of a package; and in a package the naturals of its instance, of its use and of the
operation, where its body calls a slot and runs a package of its own.
-/

namespace QuodSchemesTests.Support.RunScopes

open Demonstrandum Quod.Datum
open QuodSchemesTests.Support.RunCases QuodSchemesTests.Support.RunFunctions
open QuodSchemesTests.Support.RunForms
open DemonstrandumTests.Kinds (counting)

public meta section

/-- A loop that carries a natural and gives nothing else: its body ends at the next natural. -/
def turning (bound : Size) (initial : Nat) (statements : List Statement) : Statement :=
  .loop (.tuple [.nat, .sequence empty bound]) bound .nat initial [] empty
    (.mk (statements ++ replied .nat 0) 0)

/-- Zero to three rounds from a natural. -/
def counts (arguments : List Value) : List (List Nat × List Value) :=
  [0, 1, 2, 3].map fun count => ([count], arguments)

/-- Two loops, one in the other, whose inner bound is the number of the outer round and one. Each
inner round adds a hundred times the outer round, ten times its own and the rounds after it. -/
def nested : Resolved := alone (program 1 [.nat] .nat [
  turning (.parameter 0) 0 [
    turning ((Size.index 0).add (.literal 1)) 0 [
      natural (.add (.mul (.literal 100) (.index 2))
        (.add (.mul (.literal 10) (.index 0)) (.index 1))),
      adding 0 1],
    .compute .nat (.project 0 0)],
  .compute .nat (.project 0 0)])

/-- A call in a round at its two indices. -/
def called : Resolved :=
  let callee := program 2 [.nat] .nat
    [natural (.add (.mul (.literal 100) (.parameter 0)) (.parameter 1)), adding 0 1]
  .mk (program 1 [.nat] .nat [
      turning (.parameter 0) 0 [.call .nat 0 [.index 0, .index 1] [0]],
      .compute .nat (.project 0 0)] (slots := [callee.signature]))
    0 [] [] [(alone callee, [])] []

/-- How many rounds read bytes at a type whose bound is the number of the round and one. -/
def readAt : Resolved :=
  let type : Ty := .bounded ((Size.index 0).add (.literal 1))
  let found : Ty := .variant [empty, .tuple [type, .bytes]]
  alone (program 1 [.bytes, .nat] .nat [
    turning (.parameter 0) 0 [
      .compute found (.function Core.formatRead.key ⟨[.literal 0], [type]⟩ [2]),
      .branch .nat .variant 0 [.mk [] 2, .mk [natural (.literal 1), adding 0 3] 0]],
    .compute .nat (.project 0 0)])

/-- The same where the bound is a natural of the function. -/
def boundAt : Resolved :=
  let size := (Size.index 0).add (.literal 1)
  let found : Ty := .variant [empty, .bounded size]
  alone (program 1 [.nat, .nat] .nat [
    turning (.parameter 0) 0 [
      .compute found (.function Core.boundedOf.key ⟨[size], []⟩ [2]),
      .branch .nat .variant 0 [.mk [] 2, .mk [natural (.literal 1), adding 0 3] 0]],
    .compute .nat (.project 0 0)])

/-- What is left of a read is appended to another string, and another string to it; and it is
compared with the same bytes held elsewhere. -/
def parts : Runs counting :=
  let found : Ty := .variant [empty, .tuple [.nat, .bytes]]
  let result : Ty := .tuple [.bytes, .bytes, .bool]
  ⟨"scope.shared-bytes", alone (program 0 [.bytes, .bytes, .bytes] result [
    .compute found (.function Core.formatRead.key ⟨[.literal 0], [.nat]⟩ [0]),
    .branch result .variant 0 [
      .mk [.exit .reject, .branch result .variant 0 []] 0,
      .mk [.compute .bytes (.project 0 1),
        joined 5 0,
        joined 1 6,
        .compute .bool (.function Core.dataEq.key ⟨[], [.bytes]⟩ [2, 5]),
        .compute result (.tuple [2, 1, 0])] 0]]),
    [([], [bytes [9, 9], bytes [1, 2, 3], bytes [5, 1, 2, 3]]),
      ([], [bytes [9, 9], bytes [1, 2], bytes [5, 1, 2, 3]]),
      ([], [bytes [9, 9], bytes [1, 2], bytes [0x80]])]⟩

/-! ## Packages with naturals -/

/-- A package whose state is a natural, which each `send` adds to. -/
def adds (naturals : Nat) (statements : List Statement) : Package :=
  { package naturals [] [] [(Core.send.key, .mk (statements ++ replied .nat 0) 0)] with
    state := .nat }

/-- One `send` of a natural under a package at naturals. -/
def sending (value position : Nat) (naturals : List Size) (state : Nat) : Statement :=
  .run (.tuple [empty, .nat]) (.mk [.op empty Core.send.key ⟨[], [.nat]⟩ [value]] 0) position
    naturals [] state

/-- It adds its natural. -/
def counted : Package := adds 1 [natural (.parameter 0), adding 0 2]

/-- A package at a natural of its instance, a leading one and one of its use, run in a loop: its
body calls a slot at the instance's natural and runs a body under a package of its own. -/
def leading : Resolved :=
  let slot := program 1 [] .nat [natural (.mul (.literal 1000) (.parameter 0))]
  let outer : Package := { adds 2 [
      natural (.add (.mul (.literal 10) (.parameter 0)) (.parameter 1)),
      adding 0 2,
      .call .nat 0 [] [],
      adding 0 1,
      sending 0 0 [.parameter 0] 0,
      .compute .nat (.project 0 1)] with
    slots := [⟨0, [], .nat, ⟨[], []⟩⟩], packages := [counted.signature] }
  let signature : PackageSignature := { outer.signature with naturals := 1 }
  .mk (program 1 [.nat] .nat [
      turning (.parameter 0) 0 [sending 0 0 [.index 0] 0, .compute .nat (.project 0 1)],
      .compute .nat (.project 0 0)] (packages := [signature])) 0 [] [] []
    [(.mk outer 1 [] [] [(alone slot, [.parameter 0])] [(.mk counted 0 [] [] [] [], [])],
      [.literal 7, .literal 3])]

/-- A package whose own package is at the instance's natural, where it is bound. -/
def bound : Resolved :=
  let outer : Package := { adds 1 [
      sending 1 0 [] 1,
      .compute .nat (.project 0 1),
      natural (.mul (.literal 10) (.parameter 0)),
      adding 0 1] with
    packages := [{ counted.signature with naturals := 0 }] }
  .mk (program 0 [.nat] .nat [sending 0 0 [.literal 4] 0, .compute .nat (.project 0 1)]
      (packages := [outer.signature])) 0 [] [] []
    [(.mk outer 1 [] [] [] [(.mk counted 0 [] [] [] [], [.parameter 0])], [.literal 9])]

/-- A slot whose filler performs a `send` that the package around the call takes. -/
def underCall : Resolved :=
  let callee : Def := { program 0 [.nat] empty [.op empty Core.send.key ⟨[], [.nat]⟩ [0]] with
    signature := ⟨0, [.nat], empty, ⟨[Core.send.key], []⟩⟩ }
  .mk (program 0 [.nat] .nat [
      .run (.tuple [empty, .nat]) (.mk [.call empty 0 [] [0], .call empty 0 [] [1]] 0) 0
        [.literal 5] [] 0,
      .compute .nat (.project 0 1)]
      (slots := [callee.signature]) (packages := [counted.signature])) 0 [] []
    [(alone callee, [])] [(.mk counted 0 [] [] [] [], [])]

/-- A program that is an instance itself: its own natural comes before that of the run, and is the
length of the row that its family of types is. -/
def instanced : Runs counting :=
  let used : Ty := .parameter 0 []
  let result : Ty := .tuple [used, .nat]
  ⟨"scope.instance", .mk { program 1 [used] result [
      natural (.parameter 0), .compute result (.tuple [1, 0])] with
    families := [⟨0, .data⟩] } 1 [.sequence .nat (.parameter 0)] [] [] [],
    [([2, 3], [row [nat 5, nat 6]])]⟩

/-- A verifier: the claim is the sum of the two loops at a count, and any other is rejected. -/
def claimed : Runs counting := ⟨"scope.claimed", .mk (program 1 [.nat] empty [
    natural (.literal 0), .call .nat 0 [.parameter 0] [0],
    .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [0, 2]),
    .branch empty .boolean 0 [.mk [.exit .reject, .compute empty (.tuple [])] 0,
      .mk [.compute empty (.tuple [])] 0]]
    (slots := [nested.signature])) 0 [] [] [(nested, [])] [],
  [0, 120, 121, 122, 377].map fun value => ([2], [nat value])⟩

/-- The programs of the scopes with their runs. -/
def all : List (Runs counting) := [
  ⟨"scope.nested", nested, counts [nat 5]⟩, ⟨"scope.called", called, counts [nat 5]⟩,
  ⟨"scope.read-type", readAt, counts [bytes [1], nat 0]⟩,
  ⟨"scope.function-natural", boundAt, counts [nat 1, nat 0]⟩, parts,
  ⟨"scope.leading", leading, counts [nat 5]⟩, ⟨"scope.bound", bound, [([], [nat 5])]⟩,
  ⟨"scope.under-call", underCall, [([], [nat 5])]⟩, instanced, claimed]

end

end QuodSchemesTests.Support.RunScopes
