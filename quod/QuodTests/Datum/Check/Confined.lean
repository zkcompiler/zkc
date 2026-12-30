module

public import QuodTests.Datum.Check.Holding
import Quod.Datum.Resolved

/-!
# Where a handle of a held kind may not go

A handle of a kind that a package holds is made by that package alone, and reaches no operation,
package, slot, parameter or result outside it (`Demonstrandum.Provenance.code_holdsApart`). Each
case here is code that would break that, and the check refuses it: an argument of an operation, of
the package's own or of one around it; a parameter of an interface; a package inside that serves the
kind and does not hold it, in the body, in what fills a slot or around the run; a flag that outlives
its run in the state of another package. Beside each is code that differs in that alone and is
accepted.
-/

namespace QuodTests.Datum.Check.Confined

open Quod.Datum QuodTests.Datum.Check.Provider QuodTests.Datum.Check.Holding

@[expose] public section

/-- A declared operation that takes a flag and gives a Boolean. -/
def peek : OperationDecl := ⟨.declared key% "peek", ⟨0, []⟩, [flagHandle], .bool⟩

/-- A declared operation that takes a Boolean and gives one. -/
def shows : OperationDecl := ⟨.declared key% "show", ⟨0, []⟩, [.bool], .bool⟩

/-- A declared operation that takes a value of any type. -/
def pass : OperationDecl := ⟨.declared key% "pass", ⟨0, [.any]⟩, [.parameter 0 []], .bool⟩

/-- The vocabulary of the keeper with three operations more. -/
def wider : Vocabulary :=
  ⟨[], [flagRead, countNext], [pass, peek, shows, tick], [flag, mark]⟩

example : wider.check = .ok () := by decide +kernel

/-- A package in the wider vocabulary. -/
def wide (package : Package) : Package := { package with vocabulary := wider }

/-- Code in the wider vocabulary whose body has in scope only the count that it is given. -/
def code (packages : List Package) (result : Ty) (body : List Statement)
    (interface : Interface := ⟨[], []⟩) (slots : List Signature := [])
    (interfaces : List InterfaceBound := []) : Def :=
  { under packages [] result body interface slots interfaces with vocabulary := wider }

/-- Code in hand with packages that hold no filler, and with fillers of its slots. -/
def inHand (code : Def) (packages : List Package) (slots : List Resolved := [])
    (interfaces : List (List OperationKey) := []) : Resolved :=
  .mk code 0 [] interfaces (slots.map (·, []))
    (packages.map fun package => (.mk package 0 [] [] [] [], []))

/-- False is sent as a flag. -/
def sendFlag : List Statement :=
  [.compute .bool (.boolean false), .op flagHandle flagSend noStatics [0]]

/-- A run of a body under the package at a position, from a count of zero; its Boolean. -/
def runInside (package : Nat) (body : List Statement) : List Statement := [
  .compute .nat (.natural (.literal 0)),
  .run (.tuple [.bool, .nat]) (.mk body 0) package [] [] 0,
  .compute .bool (.project 0 0)]

/-! ## An operation around the package -/

-- A flag that the sender made is given to an operation of the world; a Boolean may be.
example : (code [wide sender] .bool (sendFlag ++ [.op .bool peek.key noStatics [0]])
    ⟨[peek.key], []⟩).check = .error (.role "operation") := by decide +kernel
example : (code [wide sender] .bool (sendFlag ++ [.op .bool shows.key noStatics [1]])
    ⟨[shows.key], []⟩).check = .ok () := by decide +kernel
-- An operation at any type is refused at a type of data too, since it is the declaration that is
-- read.
example : (code [wide sender] .bool (sendFlag ++ [.op .bool pass.key ⟨[], [.bool]⟩ [1]])
    ⟨[pass.key], []⟩).check = .error (.role "operation") := by decide +kernel
-- Under a package that holds nothing each passes.
example : (code [wide namer] .bool [.op flagHandle flagReceive noStatics [],
    .op .bool peek.key noStatics [0]] ⟨[peek.key], []⟩).check = .ok () := by decide +kernel

/-- The body of `peek` that asks outward for the flag that it is given. -/
def peekBody : Body := .mk [
  .compute (.tuple []) (.tuple []),
  .op .bool flagQuery noStatics [1, 0],
  .compute (.tuple [.nat, .bool]) (.tuple [3, 0])] 0

/-- A package that holds nothing and provides `peek`, by a query of what is around it. -/
def teller : Package := wide (holding [] [(peek.key, peekBody)] ⟨[flagQuery], []⟩)

/-- Under the keeper, a body under the teller and a body under the sender, one inside the other: the
flag that is sent is given to `peek`, which asks the keeper. -/
def throughTeller (outside inside : Nat) : Def :=
  code [wide keeper, teller, wide sender] .bool
    (runInside outside (runInside inside (sendFlag ++ [.op .bool peek.key noStatics [0]])))

-- The teller around the sender would ask the keeper for the sender's flag. Inside the sender it
-- asks the sender, which made the flag.
example : teller.check = .ok () := by decide +kernel
example : [throughTeller 1 2, throughTeller 2 1].map (·.check) =
    [.error (.role "operation"), .ok ()] := by decide +kernel

/-- The code whose slot gives a flag to `peek`, called under the package at a position. -/
def throughSlot (bound : InterfaceBound) (interface : Interface) : Def :=
  { code [wide keeper, teller, wide sender] .bool
      (runInside 1 (runInside 2 (sendFlag ++ [.call .bool 0 [] [0]])))
      ⟨[], [.direct 0]⟩ [⟨0, [flagHandle], .bool, interface⟩] with interfaces := [bound] }

-- By the interface of a slot: the key, and a parameter that may be bound to it. A parameter of
-- queries is bound to none that takes a flag but its own query, which the package provides.
example : (throughSlot .localOnly ⟨[peek.key], []⟩).check = .error (.role "interface") := by
  decide +kernel
example : [InterfaceBound.localOnly, .sent, .any, .queries].map (fun bound =>
      (throughSlot bound ⟨[], [.direct 0]⟩).check) =
    [.error (.role "interface"), .error (.role "interface"), .error (.role "interface"),
        .ok ()] := by
  decide +kernel

/-! ## An operation of the package itself -/

/-- A package that holds a flag and provides an operation more. -/
def senderWith (declaration : OperationDecl) (body : Body) : Package :=
  wide (holding [(flag.key, .bool)]
    [(flagSend, sendBody), (flagQuery, answerBody), (declaration.key, body)] ⟨[flagQuery], []⟩)

-- The query is given the value held; another operation would be given the handle itself, which its
-- body could ask of what is around the package.
example : (senderWith peek peekBody).check = .error (.role "taken") := by decide +kernel
example : (senderWith shows (.mk [.compute (.tuple [.nat, .bool]) (.tuple [1, 0])] 0)).check =
    .ok () := by decide +kernel
example : ({ senderWith peek peekBody with holds := [] } : Package).heldRules = [] := rfl

/-! ## A package inside that serves the kind and does not hold it -/

/-- A package that tells whether the name of the flag that it is asked for is zero. -/
def reader : Package := wide (holding [] [(flagQuery, .mk [
  .compute .nat (.handleName 1),
  .branch .bool .natural 0 [.mk [.compute .bool (.boolean true)] 0,
    .mk [.compute .bool (.boolean false)] 0],
  .compute (.tuple [.nat, .bool]) (.tuple [4, 0])] 0)])

/-- Under the first package a flag is received, and under the second, inside, it is asked. -/
def askInside (outside inside : Package) : Def :=
  code [wide outside, wide inside] .bool
    (.op flagHandle flagReceive noStatics [] :: runInside 1 (askFlag 1))

/-- A package that holds a natural for each mark. -/
def marker : Package :=
  holding [(mark.key, .nat)] [(markReceive, heldCount), (markQuery, isZero)]

-- A flag of the keeper is asked of a package that answers for its own, of one that tells its name,
-- and of one that passes the queries on. Each may be inside a package that holds nothing.
example : reader.check = .ok () := by decide +kernel
example : [namer, reader, passing].map (fun inside => (askInside keeper inside).check) =
    [.error (.role "serves"), .error (.role "serves"), .error (.role "serves")] := by
  decide +kernel
example : [namer, reader, passing].map (fun inside => (askInside namer inside).check) =
    [.ok (), .ok (), .ok ()] := by decide +kernel
-- A package inside that serves another kind may hold it or not.
example : [marker, { marker with holds := [], operations := [] }].map (fun inside =>
      (askInside keeper inside).check) = [.ok (), .ok ()] := by decide +kernel
-- It is seen at any depth: in an arm of a branch, and inside a run of a package that is accepted.
example : (code [wide keeper, wide namer] .bool [.compute .bool (.boolean true),
    .branch .bool .boolean 0 [.mk [.compute .bool (.boolean true)] 0,
      .mk (runInside 1 [.compute .bool (.boolean true)]) 0]]).check = .error (.role "serves") := by
  decide +kernel
example : [namer, sender].map (fun inside => (code [wide keeper, wide marker, wide inside] .bool
      (runInside 1 (runInside 2 [.compute .bool (.boolean true)]))).check) =
    [.error (.role "serves"), .ok ()] := by decide +kernel

/-- A package that serves a kind and holds nothing. The body of its receive runs another under the
sender, gives that body's flag by `made`, and names the handle that it gives by its state. -/
def serving (kind : KindDecl) (made : List Statement) : Package :=
  { holding [] [(.ofKind kind.key .receive, .mk [
      .run (.tuple [.bool, .nat]) (.mk (made ++ askFlag 0) 0) 0 [] [] 0,
      .compute kind.handle (.namedHandle kind.key noStatics 1),
      .compute (.tuple [.nat, kind.handle]) (.tuple [2, 0])] 0)] with
    packages := [sender.signature] }

-- The body of an operation of a kind names the handles of the kind, so under a package that holds
-- the kind it could name one that the package did not give it.
example : (serving flag [.compute .nat (.natural (.literal 0)),
    .compute flagHandle (.namedHandle flag.key noStatics 0)]).check = .error (.role "serves") := by
  decide +kernel
example : (serving mark sendFlag).check = .ok () := by decide +kernel

/-! ## What fills a slot

The signature of a slot does not show the packages that its filler runs bodies under. So the filler
is asked where it is in hand. -/

/-- The slot that gives a flag, and may receive one. -/
def giving : Signature := ⟨0, [.nat], .tuple [flagHandle, .nat], ⟨[flagReceive], []⟩⟩

/-- Under a package a flag is asked for that a slot gives. -/
def asksGiven (package : Package) : Def :=
  code [package] .bool ([.compute .nat (.natural (.literal 0)),
    .call (.tuple [flagHandle, .nat]) 0 [] [0],
    .compute flagHandle (.project 0 0)] ++ askFlag 0) ⟨[], []⟩ [giving]

/-- What fills the slot with a flag received from around it. -/
def receives : Def :=
  { code [] .bool [] with
    signature := giving
    body := .mk [.op flagHandle flagReceive noStatics [],
      .compute (.tuple [flagHandle, .nat]) (.tuple [0, 1])] 0 }

/-- What fills the slot with a flag of the namer, which it holds as a package of its own. -/
def names : Def := code [wide namer] flagHandle [.op flagHandle flagReceive noStatics []]

example : (asksGiven (wide keeper)).check = .ok () := by decide +kernel
example : [receives, names].map (·.check) = [.ok (), .ok ()] := by decide +kernel
example : [keeper, namer].map (fun package => [inHand receives [], inHand names [wide namer]].map
      fun filler => (inHand (asksGiven (wide package)) [wide package] [filler]).checked wider) =
    [[true, false], [true, true]] := by decide +kernel

/-- The filler that hands on what fills a slot of its own. -/
def handsOn : Def :=
  { code [] .bool [] with
    slots := [giving]
    signature := giving
    body := .mk [.call (.tuple [flagHandle, .nat]) 0 [] [0]] 0 }

-- At any depth, and through a package's own fillers too.
example : [inHand receives [], inHand names [wide namer]].map (fun filler =>
      (inHand (asksGiven (wide keeper)) [wide keeper] [inHand handsOn [] [filler]]).checked wider) =
    [true, false] := by decide +kernel
example : [ResolvedPackage.mk (wide keeper) 0 [] [] [] [],
      .mk (wide keeper) 0 [] [] [(inHand names [wide namer], [])] []].map (fun package =>
        (asksGiven (wide keeper)).toHeader.fillersApart [(inHand receives [], [])]
            [(package, [])]) =
    [true, false] := by decide +kernel

/-! ## A package that keeps a flag -/

/-- Nothing yet, or a flag. -/
def kept : Ty := .variant [.tuple [], flagHandle]

/-- A package that holds nothing, whose state is the last flag that `peek` was given. -/
def stasher : Package := wide (ofOperations kept ⟨[], []⟩ [(peek.key, .mk [
  .compute kept (.inject 1 0),
  .compute .bool (.boolean true),
  .compute (.tuple [kept, .bool]) (.tuple [1, 0])] 0)])

/-- Code that gives a flag to `peek`: one received from around it, or one that is made under a
package of its own. -/
def stashes (packages : List Package) (flags : List Statement) : Def :=
  let body := flags ++ [.op .bool peek.key noStatics [0]]
  { code (packages.map wide) .bool body ⟨[], []⟩ with
    signature := ⟨0, [.nat], .bool, ⟨[peek.key, flagReceive], []⟩⟩
    body := match packages with
      | [] => .mk body 0
      | _ => .mk [.run (.tuple [.bool, .nat]) (.mk body 0) 0 [] [] 0, .compute .bool (.project 0 0)]
          0 }

/-- Under the keeper a slot is called with the stasher around it, and the flag that is kept at the
end of that run is asked of the keeper. -/
def asksKept : Def :=
  code [wide keeper, stasher] .bool [
    .compute .nat (.natural (.literal 0)),
    .compute (.tuple []) (.tuple []),
    .compute kept (.inject 0 0),
    .run (.tuple [.bool, kept]) (.mk [.call .bool 0 [] [2]] 0) 1 [] [] 0,
    .compute kept (.project 0 1),
    .branch .bool .variant 0 [.mk [.compute .bool (.boolean false)] 0, .mk (askFlag 0) 0]]
    ⟨[], []⟩ [⟨0, [.nat], .bool, ⟨[peek.key, flagReceive], []⟩⟩]

/-- A flag is received. -/
def receiveFlag : List Statement := [.op flagHandle flagReceive noStatics []]

-- What the slot gives to the stasher may be a flag of the keeper. A flag of the sender is refused
-- in the code that fills the slot, since it would outlive the run that made it, and one of the
-- namer where that code is in hand.
example : [stasher.check, asksKept.check] = [.ok (), .ok ()] := by decide +kernel
example : [stashes [] receiveFlag, stashes [sender] sendFlag, stashes [namer] receiveFlag].map
      (·.check) = [.ok (), .error (.role "operation"), .ok ()] := by decide +kernel
example : [([], receiveFlag), ([sender], sendFlag), ([namer], receiveFlag)].map (fun (own, flags) =>
      (inHand asksKept [wide keeper, stasher]
        [inHand (stashes own flags) (own.map wide)]).checked wider) =
    [true, false, false] := by decide +kernel

end

end QuodTests.Datum.Check.Confined
