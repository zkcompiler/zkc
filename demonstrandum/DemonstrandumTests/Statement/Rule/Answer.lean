module

import Demonstrandum.Statement.Rule.Answer
import DemonstrandumTests.Statement.Rule

/-!
What the hash of a use answers (`Demonstrandum.HashRule.answer`), at the vocabulary of two hashes:
the bytes of the named function and the value of a line's hash, each against bytes that another
implementation of SHA-256 gives. A use that names no function that is known, or two, answers
nothing, nor does one whose function has fewer bytes than a reply. Which uses answer all that their
units declare (`HashRule.answerAll`) is written out, one that does not for each part of the
condition, and with it the hash of a value of any type of data has an answer. The kernel computes
each of them.
-/

namespace DemonstrandumTests.Statement.Rule.Answer

open Demonstrandum Quod.Datum

/-! ## The named function -/

/-- Fifty bytes of the function at three bytes, `bar`. -/
def fifty : List UInt8 :=
  [0x38, 0x25, 0x76, 0xa7, 0x84, 0x10, 0x21, 0xcc, 0x28, 0xfc, 0x4c, 0x09, 0x48, 0x75, 0x3f, 0xb8,
    0x31, 0x20, 0x90, 0xce, 0xa9, 0x42, 0xea, 0x4c, 0x4e, 0x73, 0x5d, 0x10, 0xdc, 0x72, 0x4b, 0x15,
    0x5f, 0x9f, 0x60, 0x69, 0xf2, 0x89, 0xd6, 0x1d, 0xac, 0xa0, 0xcb, 0x81, 0x45, 0x02, 0xef, 0x04,
    0xea, 0xe1]

/-- What the function that a name stands for gives at `bar`. -/
def atBar (name : Key) (count : Nat) : Option (List UInt8) :=
  (HashRule.named name).map fun function => function.bytes [98, 97, 114] count

-- Fewer bytes are the first of more, on both sides of the end of a block.
example : ∀ count ∈ [0, 1, 31, 32, 33, 50],
    atBar key% "sha2-256.mgf1" count = some (fifty.take count) := by decide +kernel

-- A name that has no row has no function: the empty name, and those beside the one that has.
example : ∀ name ∈ [⟨0⟩, key% "sha2-256", key% "sha2-256.mgf", key% "sha2-256.mgf1x",
    key% "SHA2-256.MGF1", key% "sha2-256.other"], HashRule.named name = none := by
  intro name
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

-- The number of a block has four bytes, so the function has 2 ^ 37 bytes at an input and no more.
example : HashRule.sha256Mgf1.most = 2 ^ 37 := by decide +kernel

/-! ## The answer -/

/-- The naturals of the reply to the hash of a line that a use answers. -/
def answered (use : UnitUse) : Option (List Nat) :=
  (HashRule.answer I use (lineAt [7, 8])).map fun value : Fin 32 → Fin 256 =>
    List.ofFn fun position => (value position).val

-- The input of this line is written out in the tests of the rule.
example : answered (use key% "first") =
    some [0x2d, 0x6a, 0xb7, 0x52, 0x65, 0xd1, 0x6a, 0x64, 0xf5, 0x61, 0xd9, 0xbd, 0x78, 0xb1, 0x5d,
      0xd0, 0x68, 0x17, 0x4b, 0xcd, 0x7d, 0xa8, 0x4f, 0xc9, 0xfb, 0x58, 0x2e, 0xea, 0x5d, 0x00,
      0x6d, 0x00] := by decide +kernel

-- Another use has another input, and so another value.
example : (answered (use key% "second")).isSome ∧
    answered (use key% "second") ≠ answered (use key% "first") := by decide +kernel

-- No name, two names, and a name that is not known.
example : ∀ names ∈ [[], [.named key% "sha2-256.mgf1", .named key% "sha2-256.mgf1"],
    [.named key% "other"]],
    answered { use key% "first" with implementations := names } = none := by decide +kernel

/-- **A name that is not known answers nothing**, whatever the operation. -/
theorem unanswered {use : UnitUse} {name : Key} (gives : use.implementations = [.named name])
    (unknown : HashRule.named name = none) (operation : Operation I) :
    HashRule.answer I use operation = none := by
  simp [HashRule.answer, HashRule.output, gives, unknown]

/-- **A function answers no reply of more bytes than it has.** -/
theorem unanswered_of_many {use : UnitUse} {name : Key} {function : HashRule.ByteFunction}
    (gives : use.implementations = [.named name]) (known : HashRule.named name = some function)
    {operation : Operation I} {count : Nat}
    (counted : HashRule.byteCount operation.reply = some count) (many : function.most < count) :
    HashRule.answer I use operation = none := by
  simp [HashRule.answer, HashRule.output, gives, known, counted, Nat.not_le.mpr many]

/-- An operation whose reply is not bytes has none. -/
example (key : Key) : HashRule.answer I (use key) flipped = none := rfl

/-! ## Uses that answer all that their units declare -/

abbrev mgf : Key := key% "sha2-256.mgf1"
abbrev other : Key := key% "other"

/-- A use whose unit declares some operations, under these names of functions. -/
def naming (names : List Key) (operations : List OperationDecl) : UnitUse × Vocabulary :=
  ({ use key% "first" with implementations := names.map .named }, ⟨[], [], operations, []⟩)

/-- A hash of a string of bytes whose reply is so many naturals below a bound. -/
def long (bound count : Size) : OperationDecl :=
  ⟨.declared key% "long", ⟨1, []⟩, [.bytes], .sequence (.bounded bound) count⟩

/-- A hash of a string of bytes whose reply is so many strings of so many bytes. -/
def rows (count each : Nat) : OperationDecl :=
  let row : Ty := .sequence (.bounded (.literal 256)) (.literal each)
  ⟨.declared key% "rows", ⟨0, []⟩, [.bytes], .sequence row (.literal count)⟩

/-- A hash at a type that may hold a handle, with arguments. -/
def beside (parameters : List Ty) : OperationDecl :=
  ⟨.declared key% "beside", ⟨0, [.any]⟩, parameters, digest⟩

-- The two hashes, a reply of as many bytes as the function has, in one string and in some, a type
-- that no argument has, and units that declare no operation, with a name and without.
example : HashRule.answerAll [naming [mgf] [line, typed],
    naming [mgf] [long (.literal 256) (.literal (2 ^ 37)), rows (2 ^ 17) (2 ^ 20), beside [.bytes]],
    naming [mgf] [], naming [] []] = true := by decide +kernel

-- No name, two names, and a name that is not known; and at the name that is known: a reply that is
-- no bytes, one of naturals below another bound, one of a byte more than the function has, one of
-- strings that have more together, one whose length or bound is asked with the operation, an
-- argument that may hold a handle, and one of a type that is not declared. Each is refused beside a
-- use that answers.
example : ∀ use ∈ [naming [] [line], naming [mgf, mgf] [line], naming [mgf, mgf] [],
    naming [other] [line], naming [other] [], naming [mgf] [line, flip],
    naming [mgf] [long (.literal 255) (.literal 32)],
    naming [mgf] [long (.literal 256) (.literal (2 ^ 37 + 1))],
    naming [mgf] [rows (2 ^ 17 + 1) (2 ^ 20)], naming [mgf] [long (.literal 256) (.parameter 0)],
    naming [mgf] [long (.parameter 0) (.literal 32)], naming [mgf] [beside [.parameter 0 []]],
    naming [mgf] [beside [.parameter 1 []]]],
    HashRule.answerAll [naming [mgf] [line], use] = false := by decide +kernel

/-- **The hash of a string of bytes and the hash of a value of any type of data answer**, whatever
the string, the type and the value. -/
theorem answered_all (key : Key) (operation : Operation I)
    (one : operation.declaration ∈ [line, typed]) :
    (HashRule.answer I (use key) operation).isSome :=
  HashRule.isSome_answer I (uses := [(use key, ⟨[], [], [line, typed], []⟩)]) rfl
    (List.mem_singleton_self _) one

end DemonstrandumTests.Statement.Rule.Answer
