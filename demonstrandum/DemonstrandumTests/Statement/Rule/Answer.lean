module

import Demonstrandum.Statement.Rule.Answer
import DemonstrandumTests.Statement.Rule

/-!
What the hash of a use answers (`Demonstrandum.HashRule.answer`), at the vocabulary of two hashes:
the bytes of the named function and the value of a line's hash, each against bytes that another
implementation of SHA-256 gives, and that the hash of each line has an answer. A use that names no
function that is known, or two, has none. The names of a deployment are known where each of its uses
names one function at most, and one that is known. The kernel computes each of them.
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
  (HashRule.named name).bind fun function => function [98, 97, 114] count

-- Fewer bytes are the first of more, on both sides of the end of a block.
example : ∀ count ∈ [0, 1, 31, 32, 33, 50],
    atBar key% "sha2-256.mgf1" count = some (fifty.take count) := by decide +kernel

-- A name that has no row has no function: the empty name, and those beside the one that has.
example : ∀ name ∈ [⟨0⟩, key% "sha2-256", key% "sha2-256.mgf", key% "sha2-256.mgf1x",
    key% "SHA2-256.MGF1", key% "sha2-256.other"], HashRule.named name = none := by
  intro name
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- The number of a block has four bytes, so the function has 2 ^ 37 bytes at an input and no
more. -/
example (input : List UInt8) : (HashRule.sha256Mgf1 input (2 ^ 37)).isSome ∧
    HashRule.sha256Mgf1 input (2 ^ 37 + 1) = none := by
  simp [HashRule.sha256Mgf1]

/-! ## The names of a deployment -/

/-- Choices whose transport, commitment and unit of the protocol name these functions. -/
def naming (transport commitment protocol : List Key) : DeploymentChoices :=
  let named (key : Key) (names : List Key) :=
    { use key with implementations := names.map .named }
  ⟨0, .line [] (named key% "line" transport), [named key% "kind" commitment],
    [named key% "unit" protocol]⟩

abbrev mgf : Key := key% "sha2-256.mgf1"
abbrev other : Key := key% "other"

-- Each name of each use is asked for, and a use may name nothing. A use of two names is refused,
-- also where both are known.
example : ∀ choices ∈ [naming [mgf] [mgf] [mgf], naming [] [] [], naming [mgf] [] [mgf]],
    HashRule.known choices = true := by decide +kernel
example : ∀ choices ∈ [naming [other] [mgf] [mgf], naming [mgf] [other] [mgf],
    naming [mgf] [mgf] [other], naming [mgf] [mgf] [mgf, mgf], naming [mgf, mgf] [mgf] [mgf]],
    HashRule.known choices = false := by decide +kernel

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

/-- **The hash of every line has an answer.** -/
theorem line_answered (key : Key) (bytes : List UInt8) :
    ∃ value, HashRule.answer I (use key) (lineAt bytes) = some value :=
  (HashRule.exists_answer_iff I (use key) (lineAt bytes)).mpr rfl

/-- An operation whose reply is not bytes has none. -/
example (key : Key) : HashRule.answer I (use key) flipped = none := rfl

end DemonstrandumTests.Statement.Rule.Answer
