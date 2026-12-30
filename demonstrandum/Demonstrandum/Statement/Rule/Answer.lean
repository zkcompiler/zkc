module

public import Demonstrandum.Semantics.Spec.Answered
public import Demonstrandum.Statement.Rule
import Demonstrandum.Semantics.Checked.HeldTypes
import Demonstrandum.Semantics.Types.Facts
import Quod.Bytes.Digest.Laws

/-!
# What the hash of a use answers, and the hashes of a deployment

A unit may leave open a function from bytes and a length to that many bytes
(`Quod.Datum.Opened.bytes`), and a use of the unit in a deployment names the one that answers it.
**What a name stands for** is `HashRule.named`. One name is known (`HashRule.functions`),
`sha2-256.mgf1`: MGF1 of RFC 8017 with SHA-256 (`HashRule.sha256Mgf1`). Closing a deployment takes
any name.

**The answer** to an operation of a use (`HashRule.answer`) is what stands in the place of an ideal
service where a program is run: the function that the use names, at the input that the rule makes of
the operation and at the number of bytes of its reply, and the value that those bytes are.
**What the function gives is a value** (`HashRule.exists_answer_iff`). The kernel computes it, so
what a hash answers to an operation is decided.

There is no answer where the use names no function, two, or one that is not known; where the
operation has no input; and where its reply has more bytes than the function gives, which for the
one that is known are 2^37.

**The uses of a deployment answer together** (`HashRule.answers`): an operation is answered by the
use whose unit declares it. One that no unit declares, such as a draw, has no answer.

**Whether they answer all that their units declare** is decided on the declarations
(`HashRule.answerAll`), and what is published of an instance asks it. Then each operation of the
units has an answer, at whatever static values and arguments (`HashRule.isSome_answer`). The
converse fails: a declaration that does not write the number of bytes of its reply as a number is
refused, though each operation of it may have an answer.

A deployment holds the name alone. That the function behaves as the random functions of a statement
is an assumption.
-/

namespace Demonstrandum.HashRule

open Quod.Datum Quod.Datum.Bytes

@[expose] public section

/-- A function from bytes and a number to that many bytes, up to the greatest number of them that it
has. -/
structure ByteFunction where
  /-- The greatest number of bytes. -/
  most : Nat
  /-- The bytes at an input, as many as asked. -/
  bytes : List UInt8 → Nat → List UInt8
  /-- They are as many as asked, up to the greatest number. -/
  length_bytes : ∀ input count, count ≤ most → (bytes input count).length = count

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
the other. It has as many blocks as four bytes have numbers. -/
def sha256Mgf1 : ByteFunction where
  most := 2 ^ 32 * 32
  bytes input count := ((List.range ((count + 31) / 32)).flatMap (sha256Block input)).take count
  length_bytes input count _ := by
    have blocks (number : Nat) : (sha256Block input number).length = 32 := length_lastBytes 32 _
    simp only [List.length_take, List.length_flatMap, blocks, List.map_const', List.length_range,
      List.sum_replicate, smul_eq_mul]
    omega

/-- **The functions that are known**, each with its name. -/
def functions : List (Key × ByteFunction) := [(key% "sha2-256.mgf1", sha256Mgf1)]

/-- **What a name of a function stands for**, where it is known. -/
def named (name : Key) : Option ByteFunction := functions.lookup name

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The bytes that the function of a use gives for an operation. None where the use does not name
one function that is known, where the operation has no input, and where the function has not so
many bytes. -/
def output (use : UnitUse) (operation : Operation I) : Option (List UInt8) :=
  match use.implementations with
  | [.named name] => do
    let function ← named name
    let input ← input I use operation
    let count ← byteCount operation.reply
    if count ≤ function.most then some (function.bytes input count) else none
  | _ => none

/-- **The answer** to an operation of a use: the value that the bytes of the function are. -/
def answer (use : UnitUse) (operation : Operation I) : Option (El I.carrier operation.reply) :=
  (output I use operation).bind (reply I.carrier operation.reply)

/-- The use whose unit declares an operation, among uses with what their units declare. -/
def owner (uses : List (UnitUse × Vocabulary)) (key : OperationKey) : Option UnitUse :=
  (uses.find? fun (_, declared) => declared.operations.any (·.key == key)).map (·.1)

/-- **What uses answer**: to an operation, the answer of the use whose unit declares it. -/
def answers (uses : List (UnitUse × Vocabulary)) : AnswerFunction I := fun operation =>
  (owner uses operation.declaration.key).bind fun use => answer I use operation

/-! ## Whether uses answer all that their units declare -/

/-- Whether a declaration shows that a function with some greatest number of bytes answers the
operation wherever it is asked: the arguments are data, whatever types it is asked at, and it writes
how many bytes a reply has, which are no more. -/
def answerable (most : Nat) (declaration : OperationDecl) : Bool :=
  Ty.isDataAll (fun position =>
      (declaration.statics.types[position]?.map (·.isData)).getD false) declaration.parameters &&
    (declaredCount declaration.reply).any (· ≤ most)

/-- **Whether uses answer** every operation that their units declare, as the declarations show it:
each use names one function, which is known, and each declaration of the unit shows that this one
answers. A use whose unit declares no operation may name none. Of a use that names two, no rule says
which of them an operation is asked of. -/
def answerAll (uses : List (UnitUse × Vocabulary)) : Bool :=
  uses.all fun (use, declared) => match use.implementations with
    | [] => declared.operations.isEmpty
    | [.named name] =>
      (named name).any fun function => declared.operations.all (answerable function.most)
    | _ => false

/-! ## Laws -/

/-- What uses answer to an operation is the answer of the use that owns it. -/
theorem answers_of_owner {uses : List (UnitUse × Vocabulary)} {use : UnitUse}
    {operation : Operation I} (owns : owner uses operation.declaration.key = some use) :
    answers I uses operation = answer I use operation := by
  rw [answers, owns, Option.bind_some]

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
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.ite_none_right_eq_some, Option.some.injEq] at gives
      obtain ⟨function, _, input, _, count, counted, room, rfl⟩ := gives
      exact (exists_reply_iff counted _).mpr (function.length_bytes input count room)
    · cases gives

/-- **Uses that answer all that their units declare answer each such operation**, at whatever static
values and arguments it is asked. -/
theorem isSome_answer {uses : List (UnitUse × Vocabulary)} (all : answerAll uses = true)
    {use : UnitUse} {declared : Vocabulary} (listed : (use, declared) ∈ uses)
    {operation : Operation I} (own : operation.declaration ∈ declared.operations) :
    (answer I use operation).isSome := by
  refine Option.isSome_iff_exists.mpr ((exists_answer_iff I use operation).mpr ?_)
  have answers := List.all_eq_true.mp all _ listed
  dsimp only at answers
  unfold output
  split at answers
  · rw [List.isEmpty_iff.mp answers] at own
    cases own
  · next name names =>
    obtain ⟨function, known, each⟩ := (Option.any_eq_true _ _).mp answers
    obtain ⟨data, counts⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp each _ own)
    obtain ⟨count, written, room⟩ := (Option.any_eq_true _ _).mp counts
    have counted : byteCount operation.reply = some count := byteCount_eval _ _ _ written _
    have asked : input I use operation = some (write I use operation count) := by
      rw [input, counted]
      exact ite_eq_left
        (isDataAll_evalAll _ _ _ (Provenance.Operation.dataTypes operation) _ _ data)
    simp only [names, known, asked, counted, Option.bind_eq_bind, Option.bind_some,
      ite_eq_left (of_decide_eq_true room), Option.isSome_some]
  · cases answers

end

end Demonstrandum.HashRule
