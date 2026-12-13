module

import Demonstrandum.Semantics.Spec.Kind
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import Demonstrandum.Semantics.Kind
import Demonstrandum.Statement.Messages

/-! The read of a kind of oracle message: the typed meaning of the function that the kind
names, total at every admitted label, and what a call of the same key computes. -/

namespace DemonstrandumTests.Semantics.Kind

open Demonstrandum Quod.Datum

/-- Items of a type, as many as a natural says, asked one at a time: written as the core
function of an item of a sequence is, so that function is its read. -/
def table : KindDecl where
  key := key% "table"
  statics := ⟨1, [.data]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .parameter 0 []
  read := Core.sequenceItem.key
  readArgs := ⟨[.parameter 0], [.parameter 0 []]⟩

/-- Booleans, as many as a natural says. A kind with no type parameter: its read is a function
of its own unit. -/
def word : KindDecl where
  key := key% "word"
  statics := ⟨1, []⟩
  payload := .sequence .bool (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .bool
  read := key% "word.last"
  readArgs := ⟨[.parameter 0], []⟩

/-- The read of a word, which is not the item at the position: the item at the position from
the end. So a test that the read is this function is no test of the core function. -/
def wordLast : FunctionDecl :=
  ⟨key% "word.last", ⟨1, []⟩, [.sequence .bool (.parameter 0), .bounded (.parameter 0)], .bool,
    false, false⟩

abbrev vocabulary : Vocabulary := ⟨[], [wordLast], [], [word, table]⟩

example : vocabulary.check = .ok () := rfl

/-! ## At every interpretation

A kind that is read by a core function is read the same at every interpretation: the read
computes with the interpretation a variable. -/

section Any

variable (I : Interpretation vocabulary)

example (items : Fin 3 → Nat) (position : Fin 3) :
    I.read ⟨key% "table", [3], [.nat]⟩ items ⟨position, rfl⟩ = items position := rfl

-- The label decides the types: the same kind at Booleans.
example (items : Fin 2 → Bool) (position : Fin 2) :
    I.read ⟨key% "table", [2], [.bool]⟩ items ⟨position, rfl⟩ = items position := rfl

-- A label of no kind of the vocabulary has no position, so nothing is read at it.
example : PositionOf I ⟨key% "absent", [], []⟩ = Empty := rfl

-- Type reduction is independent of admission, even for an arbitrary row or a long one.
example (row : GroundTy) : PositionOf I ⟨table.key, [3], [row]⟩ = Fin 3 := rfl
example (row : GroundTy) : AnswerOf I ⟨table.key, [3], [row]⟩ = El I.carrier row := rfl
example (row : GroundTy) : PayloadOf I ⟨table.key, [3], [row]⟩ =
    (Fin 3 → El I.carrier row) := rfl
example : PositionOf I ⟨table.key, [3], [.sequence 1048576 fun _ => .bool]⟩ = Fin 3 := rfl

-- The very same symbolic row works during a read and during the extraction of a
-- query. Neither needs to recompute the class of a supplied type.
example (row : GroundTy)
    (admitted : (OracleLabel.mk table.key [3] [row]).admitted vocabulary = true)
    (items : Fin 3 → El I.carrier row) (index : Fin 3) :
    I.read ⟨table.key, [3], [row]⟩ items ⟨index, admitted⟩ = items index := rfl

example (row : GroundTy) (name : Nat)
    (admitted : admits vocabulary (table.operation .query) [3] [row] = true) :
    let op : Operation I :=
      ⟨table.operation .query, [3], [row], admitted, (⟨name⟩, (2 : Fin 3), ())⟩
    op.query? = some ⟨⟨table.key, [3], [row]⟩, name, (2 : Fin 3), op.admitted_query rfl⟩ := rfl

-- A position can be well typed at a label that cannot be queried.
example : (OracleLabel.mk table.key [] [.nat]).admitted vocabulary = false := rfl
example : (OracleLabel.mk table.key [3] [.nat, .nat]).admitted vocabulary = false := rfl
example : (OracleLabel.mk table.key [3] [.variant []]).admitted vocabulary = false := rfl
example : (OracleLabel.mk table.key [3] [.handle key% "word" [1] []]).admitted vocabulary =
    false := rfl
example : IsEmpty (QueryPosition I ⟨table.key, [3], [.variant []]⟩) :=
  ⟨fun position => Bool.false_ne_true position.property⟩

-- A call of the read's key on what is written is the read written: for a table, the core
-- function of an item.
example (items : Fin 3 → Nat) (position : Fin 3) :
    I.apply Core.sequenceItem.key (Statics.ofTypes [3] [.nat])
        [encode I.carrier (.sequence 3 fun _ => .nat) items, encode I.carrier (.bounded 3) position] =
      .ok (.nat (items position)) :=
  I.apply_read table (key := table.key) rfl
    (naturals := [3]) (types := [.nat]) ⟨rfl, rfl, rfl⟩ items position

end Any

/-! ## At an interpretation that gives the unit's function -/

/-- An interpretation whose one function reads a word from its end. -/
def interpretation : Interpretation vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions :=
    ((.total fun statics arguments =>
        arguments.1 ⟨(Size.parameter 0).eval statics.values.naturals [] - 1 - arguments.2.1.val,
          by have below := arguments.2.1.isLt; omega⟩ :
      FunctionMeaning (fun _ => Unit) wordLast), ())
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

-- The read of a word is the unit's function, and not the item at the position.
example (bits : Fin 3 → Bool) :
    interpretation.read ⟨key% "word", [3], []⟩ bits ⟨(0 : Fin 3), rfl⟩ = bits 2 := rfl
example (bits : Fin 3 → Bool) :
    interpretation.read ⟨key% "word", [3], []⟩ bits ⟨(2 : Fin 3), rfl⟩ = bits 0 := rfl

-- A call of the key is that read.
example (bits : Fin 3 → Bool) :
    interpretation.apply key% "word.last" (Statics.ofTypes [3] [])
        [encode _ (.sequence 3 fun _ => .bool) bits, encode _ (.bounded 3) (0 : Fin 3)] =
      .ok (.bool (bits 2)) :=
  interpretation.apply_read word (key := word.key) rfl
    (naturals := [3]) (types := []) ⟨rfl, rfl, rfl⟩ bits (0 : Fin 3)

/-! ## The core functions of a sequence -/

-- The item at a position that is a value of the run.
example (items : Fin 3 → Nat) :
    interpretation.apply Core.sequenceItem.key ⟨[3], [fun _ => .nat]⟩
        [.sequence #[.nat (items 0), .nat (items 1), .nat (items 2)], .nat 1] =
      .ok (.nat (items 1)) := rfl

-- The item at a position that is known statically, at its two naturals: the position and the
-- items after it. The sequence has one more item than the two together: the last of three
-- items is at position 2 with none after it. Where the sequence has another length it does
-- not read at the declared type, and the call is a fault: a position at or above the length
-- is no position of the sequence that `sequence.get` takes.
example (items : Fin 3 → Nat) :
    interpretation.apply Core.sequenceGet.key ⟨[2, 0], [fun _ => .nat]⟩
        [.sequence #[.nat (items 0), .nat (items 1), .nat (items 2)]] =
      .ok (.nat (items 2)) := rfl
example (items : Fin 3 → Nat) :
    interpretation.apply Core.sequenceGet.key ⟨[3, 0], [fun _ => .nat]⟩
        [.sequence #[.nat (items 0), .nat (items 1), .nat (items 2)]] = .error .fault := rfl

-- The item's type may depend on the position: a Boolean at 0 and a natural at 1. The family
-- reads the items after and the position.
example :
    interpretation.apply Core.sequenceGet.key
        ⟨[1, 0], [fun arguments => if arguments = [1, 0] then .bool else .nat]⟩
        [.sequence #[.bool true, .nat 7]] = .ok (.nat 7) := rfl

/-! ## Different message labels with a common reader -/

def bits : KindDecl :=
  { word with read := Core.sequenceItem.key, readArgs := ⟨[.parameter 0], [.bool]⟩ }

def length := (Size.parameter 1).add (.literal 1)
def block : KindDecl :=
  { table with
    statics := ⟨2, [.data]⟩
    payload := .sequence (.parameter 0 []) length
    index := .bounded length
    readArgs := ⟨[length], [.parameter 0 []]⟩ }

def messages : Vocabulary := ⟨[], [], [], [bits, block]⟩

def core : Interpretation messages where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

def blockAt (row : Nat) : OracleLabel := ⟨block.key, [row, 2], [.nat]⟩

example : (blockAt 19).statics.reader block = (blockAt 21).statics.reader block := rfl
example : blockAt 19 ≠ blockAt 21 := by decide +kernel

example (values : Fin 3 → Bool) (i : Fin 3) :
    core.read ⟨bits.key, [3], []⟩ values ⟨i, rfl⟩ = values i := by kernel_rfl

example (items : Fin 3 → Nat) (i : Fin 3) :
    core.read (blockAt 19) items ⟨i, rfl⟩ = items i := by kernel_rfl

example (items : Fin 3 → Nat) (i : Fin 3) :
    core.apply Core.sequenceItem.key (Statics.ofTypes [3] [.nat])
        [encode core.carrier (.sequence 3 fun _ => .nat) items, .nat i.val] =
      .ok (.nat (items i)) :=
  core.apply_label (blockAt 19) block rfl items ⟨i, rfl⟩

-- Projection to identical reader arguments must not allow a different row.
example (items : Fin 3 → Nat) :
    Sent.answer core [⟨blockAt 19, items⟩] ⟨blockAt 21, 0, (0 : Fin 3), rfl⟩ = none := by
  kernel_rfl

end DemonstrandumTests.Semantics.Kind
