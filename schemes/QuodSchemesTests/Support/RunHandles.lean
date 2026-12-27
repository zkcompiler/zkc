module

public meta import QuodSchemesTests.Support.RunForms

/-!
# Handles with static values as cases of the native interpreter

A package that holds a kind with a natural and a type: a cell, which is a row of values. What is
asked of a handle is found at the natural and the type at which the handle was made, and two types
are one where they are one at each position, however they are written.

No checked code has a handle that its package did not make, or asks a handle at a type that is
written otherwise than that of its making. Lean's interpreter is defined on such code as on any
other, so the programs that show how a handle is found are not checked code.
-/

namespace QuodSchemesTests.Support.RunHandles

open Demonstrandum Quod.Datum
open QuodSchemesTests.Support.RunCases
open QuodSchemesTests.Support.RunFunctions (nat row unevenBound)
open QuodSchemesTests.Support.RunForms (empty noStatics natural)
open QuodTests.Datum.Check.Holding (cell cellKeeper cellRead under)

@[expose] public meta section

def words : Vocabulary := ⟨[], [cellRead], [], [cell .data]⟩

/-- A cell is read whole. -/
def cells : Interpretation words where
  checked := by decide +kernel
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  carrier := DemonstrandumTests.Kinds.carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions := ((.total fun _ (payload, _, ()) => payload :
    FunctionMeaning DemonstrandumTests.Kinds.carrier cellRead), ())

/-- The unit that declares the function which reads the kind, beside the kind. -/
def deployment : Deployed := .one ⟨key% "tests", ⟨key% "tests", 1⟩, [], []⟩ words

/-- What a cell is at: the number of its items and their type. -/
structure At where
  length : Nat
  item : Ty

def At.statics (cell : At) : StaticArgs := ⟨[.literal cell.length], [cell.item]⟩
def At.handle (cell : At) : Ty := .handle key% "cell" [.literal cell.length] [cell.item]
def At.row (cell : At) : Ty := .sequence cell.item (.literal cell.length)

/-- A cell sent with the value at a position. -/
def At.send (cell : At) (value : Nat) : Statement :=
  .op cell.handle (.ofKind key% "cell" .send) cell.statics [value]

/-- The handle at a position asked, where the empty tuple is at another. -/
def At.ask (cell : At) (handle index : Nat) : Statement :=
  .op cell.row (.ofKind key% "cell" .query) cell.statics [handle, index]

/-- Code under a package that holds cells, with two parameters and then the state. -/
def asking (first second : At) (result : Ty) (body : List Statement) : Resolved :=
  let keeper := cellKeeper .any (.sequence (.parameter 1 []) (.parameter 1))
  let run : Statement := .run (.tuple [result, .nat]) (.mk body 0) 0 [.literal 5] [] 0
  let code := { under [keeper] [first.row, second.row] result [] with
    vocabulary := words, body := .mk [run] 0 }
  .mk code 0 [] [] [] [(.mk keeper 0 [.bool] [] [] [], [])]

/-- Two rows of two naturals, each below a bound that differs by the position: one and two. -/
def rising : Ty := .sequence (.bounded ((Size.index 0).add (.literal 1))) (.literal 2)
/-- The same type, written otherwise. -/
def alike : Ty :=
  .sequence (.bounded (((Size.literal 2).mul (.index 0)).add (.index 1))) (.literal 2)
/-- Another type of the same length: two and one. -/
def falling : Ty := .sequence (.bounded ((Size.index 1).add (.literal 1))) (.literal 2)

/-- Two cells sent and asked in the other order. -/
def sent : Runs cells :=
  let first : At := ⟨3, .nat⟩
  let second : At := ⟨1, .sequence (.bounded unevenBound) (.literal 2)⟩
  ⟨"handle.asked", asking first second (.tuple [second.row, first.row]) [
      first.send 2, second.send 2, .compute empty (.tuple []),
      second.ask 1 0, first.ask 3 1, .compute (.tuple [second.row, first.row]) (.tuple [1, 0])],
    [([], [row [nat 1, nat 2, nat 3], row [row [nat 3, nat 4]], nat 0])]⟩

/-- A cell asked through a name, at what the cell is at or at something else. The first cell is at
one row of `rising`; the second, which has the name one, at two of them. -/
def named : List (Runs cells) :=
  let first : At := ⟨1, rising⟩
  let second : At := ⟨2, rising⟩
  let rows := [row [row [nat 0, nat 1]], row [row [nat 0, nat 0], row [nat 0, nat 1]], nat 0]
  [("made", first), ("alike", ⟨1, alike⟩), ("falling", ⟨1, falling⟩), ("longer", second)].flatMap
    fun (label, cell) => [0, 1, 2, 2 ^ 70].map fun name =>
      ⟨s!"handle.{label}-{name}", asking first second cell.row [
          first.send 2, second.send 2, natural (.literal name),
          .compute cell.handle (.namedHandle key% "cell" cell.statics 0),
          .compute empty (.tuple []), cell.ask 1 0], [([], rows)]⟩

/-- A handle asked at a type that is written otherwise than that of its making. -/
def rewritten : Runs cells :=
  let first : At := ⟨1, rising⟩
  ⟨"handle.rewritten", asking first first first.row [
      first.send 2, .compute empty (.tuple []), { first with item := alike }.ask 1 0],
    [([], [row [row [nat 0, nat 1]], row [row [nat 0, nat 0]], nat 0])]⟩

/-- A cell whose items are two naturals below bounds that no machine's word holds: one, and two to
the power of two million. The label of its handle is the one that it was sent at, also where the
cell has no item and nothing is read at its bounds. -/
def steep : List (Runs cells) :=
  [("empty", []), ("one", [row [nat 0, nat 5]])].map fun (label, items) =>
    let bound := Size.two ((Size.literal (2 ^ 21)).mul (.index 0))
    let cell : At := ⟨items.length, .sequence (.bounded bound) (.literal 2)⟩
    ⟨s!"handle.steep.{label}", asking cell cell cell.row [
        cell.send 2, .compute empty (.tuple []), cell.ask 1 0],
      [([], [row items, row items, nat 0])]⟩

/-- The cases of handles. -/
def lines : Except String (List String) := do
  let made ← (sent :: steep).mapM (Runs.lines cells deployment)
  let runs ← (rewritten :: named).mapM (Runs.lines cells deployment · (checked := false))
  return deploymentLines "cells" deployment ++ made.flatten ++ runs.flatten

end

end QuodSchemesTests.Support.RunHandles
