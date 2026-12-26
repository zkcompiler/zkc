module

public import Demonstrandum.Statement.Rule
import Quod.Bytes.Digest.Laws

/-!
# What the hash of a use answers

A unit may leave open a function from bytes and a length to that many bytes
(`Quod.Datum.Opened.bytes`), and a use of the unit in a deployment names the one that answers it.
**What a name stands for** is `HashRule.named`. One name is known (`HashRule.functions`),
`sha2-256.mgf1`: MGF1 of RFC 8017 with SHA-256 (`HashRule.sha256Mgf1`). Closing a deployment takes
any name. What is published of an instance asks that each use names one function at most, and one
that is known (`HashRule.known`).

**The answer** to an operation of a use (`HashRule.answer`) is what stands in the place of an ideal
service where a program is run: the function that the use names, at the input that the rule makes of
the operation and at the number of bytes of its reply, and the value that those bytes are.
**What the function gives is a value** (`HashRule.exists_answer_iff`). The kernel computes it, so
what a hash answers to an operation is decided.

There is no answer where the use names no function, two, or one that is not known; where the
operation has no input; and where its reply has more bytes than the function gives, which for the
one that is known are 2^37.

A deployment holds the name alone. That the function behaves as the random functions of a statement
is an assumption.
-/

namespace Demonstrandum.HashRule

open Quod.Datum

@[expose] public section

/-- A function from bytes and a length to that many bytes. None where it has not so many. -/
abbrev ByteFunction := List UInt8 → Nat → Option (List UInt8)

/-- The SHA-256 of an input and the number of a block, as compiled code computes it. -/
def sha256BlockCompiled (input : List UInt8) (number : Nat) : List UInt8 :=
  (Digest.ofBytes (input ++ lastBytes 4 number)).write

/-- **The SHA-256 of an input and the number of a block**, written in four bytes, the high byte
first, as the kernel computes it. -/
noncomputable def sha256Block (input : List UInt8) (number : Nat) : List UInt8 :=
  lastBytes 32 (Sha256.packed (.of (input ++ lastBytes 4 number)))

/-- The kernel and compiled code compute one block. -/
@[csimp] theorem sha256Block_eq : @sha256Block = @sha256BlockCompiled := by
  funext input number
  rw [sha256Block, ← Digest.number_ofBytes]
  exact Digest.write_toNumber _

/-- **MGF1 with SHA-256** (RFC 8017, B.2.1): the first bytes of the blocks of an input, one after
the other. None where the number of a block does not fit in its four bytes. -/
def sha256Mgf1 : ByteFunction := fun input count =>
  if count ≤ 2 ^ 32 * 32 then
    some (((List.range ((count + 31) / 32)).flatMap (sha256Block input)).take count)
  else none

/-- **The functions that are known**, each with its name. -/
def functions : List (Key × ByteFunction) := [(key% "sha2-256.mgf1", sha256Mgf1)]

/-- **What a name of a function stands for**, where it is known. -/
def named (name : Key) : Option ByteFunction := functions.lookup name

/-- Whether each use of a deployment names one function at most, and one that is known. Of a use that
names two, no rule says which of them an operation is asked of. -/
def known (choices : DeploymentChoices) : Bool :=
  choices.all.all fun use => match use.implementations with
    | [] => true
    | [.named name] => (named name).isSome
    | _ => false

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The bytes that the function of a use gives for an operation. None where the use does not name
one function that is known, where the operation has no input, and where the function has not so
many bytes. -/
def output (use : UnitUse) (operation : Operation I) : Option (List UInt8) :=
  match use.implementations with
  | [.named name] => do
    (← named name) (← input I use operation) (← byteCount operation.reply)
  | _ => none

/-- **The answer** to an operation of a use: the value that the bytes of the function are. -/
def answer (use : UnitUse) (operation : Operation I) : Option (El I.carrier operation.reply) :=
  (output I use operation).bind (reply I.carrier operation.reply)

/-- A known function gives as many bytes as asked. -/
theorem length_of_named {name : Key} {function : ByteFunction} (known : named name = some function)
    {input bytes : List UInt8} {count : Nat} (given : function input count = some bytes) :
    bytes.length = count := by
  obtain rfl : function = sha256Mgf1 := by
    simp only [named, functions, List.lookup] at known
    split at known <;> cases known
    rfl
  unfold sha256Mgf1 at given
  split at given <;> cases given
  have blocks (number : Nat) : (sha256Block input number).length = 32 := length_lastBytes 32 _
  simp only [List.length_take, List.length_flatMap, blocks, List.map_const', List.length_range,
    List.sum_replicate, smul_eq_mul]
  omega

/-- **What the function gives is a value**: an operation has an answer where the function of the use
gives bytes for it. -/
theorem exists_answer_iff (use : UnitUse) (operation : Operation I) :
    (∃ value, answer I use operation = some value) ↔ (output I use operation).isSome := by
  unfold answer
  cases gives : output I use operation with
  | none => simp
  | some bytes =>
    simp only [Option.bind_some, Option.isSome_some, iff_true]
    unfold output at gives
    split at gives
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at gives
      obtain ⟨function, known, input, _, count, counted, given⟩ := gives
      exact (exists_reply_iff counted bytes).mpr (length_of_named known given)
    · cases gives

end

end Demonstrandum.HashRule
