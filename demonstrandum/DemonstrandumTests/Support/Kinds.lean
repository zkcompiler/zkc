module

public import Demonstrandum.Semantics.Function
public import DemonstrandumTests.Support.Unwritten
public import QuodTests.Datum.Check.Provider

/-!
Interpretations for the tests of packages that provide or hold a kind of oracle message: one at the
vocabulary of `QuodTests.Datum.Check.Provider`, whose kinds take no static value, and one at a
vocabulary with a kind that takes a natural.
-/

namespace DemonstrandumTests.Kinds

open Demonstrandum Quod.Datum
open QuodTests.Datum.Check.Provider

@[expose] public section

/-- No primitive type. -/
def carrier : Carriers := fun _ => Unit

/-- The read of either kind gives the payload; the next count is one more. -/
def counting : Interpretation vocabulary where
  checked := by decide +kernel
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions :=
    ((.total fun _ ((payload : Bool), _, ()) => payload : FunctionMeaning carrier flagRead),
     (.total fun _ ((count : Nat), ()) => count + 1 : FunctionMeaning carrier countNext), ())

/-- The type of a row of Booleans, of the length that is the parameter at a position. -/
def rowType (position : Nat) : Ty := .sequence .bool (.parameter position)

/-- A kind with a natural of its own, whose payload is a row of that length. -/
def row : KindDecl :=
  ⟨key% "row", ⟨1, []⟩, rowType 0, .tuple [], rowType 0, key% "row.read", ⟨[.parameter 0], []⟩⟩

/-- The read of a row: the payload. -/
def rowRead : FunctionDecl :=
  ⟨key% "row.read", ⟨1, []⟩, [rowType 0, .tuple []], rowType 0, false, false⟩

/-- A vocabulary of two kinds: a row, and a mark, which takes no static value. -/
def rows : Vocabulary := ⟨[], [rowRead, flagRead], [], [row, mark]⟩

/-- A row and a mark are read as they are. -/
def reading : Interpretation rows where
  checked := by decide +kernel
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions :=
    ((.total fun _ (payload, _, ()) => payload : FunctionMeaning carrier rowRead),
     (.total fun _ ((payload : Bool), _, ()) => payload : FunctionMeaning carrier flagRead), ())

end

end DemonstrandumTests.Kinds
