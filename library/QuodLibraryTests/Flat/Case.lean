module

public import QuodLibraryTests.Transport.Opening.Stage
public import QuodLibrary.Flat.Law
public import DemonstrandumTests.Support.KernelRfl

/-! The flat hash as the commitment of the stage's kind (`spec`). The vocabulary of the stage does
not hold the vocabulary of the flat code (`absent`), and at any fixed functions of the stage the
hash of a payload asked at bytes has no answer (`unanswered`). The vocabulary `extended` declares
the hash beside the operations of the stage: it holds the stage's vocabulary and the code's, and
declares the stage's kind (`keeps`, `holds`, `declared`), and `model` interprets it as the stage
does. At the fixed functions `fixed`, the hash of bytes is the digest of their sum from one
(`answers`, `hashes`). At the payload `payload` and the root `root`, the hash of the payload is the
root and its read at the position 2 is a natural exactly where the natural is 4 (`means`), and the
code's check at the evidence `known` accepts the answer 4 and refuses the answer 9 (`trial`,
`accepted`, `refused`). -/

@[expose] public section

/-! ## The flat hash requires a declaration outside the two deployments -/

namespace QuodLibraryTests.Commitment.Premises.FlatCase

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.VectorStage (digestOf byteSum)

/-- The flat hash as the code of a commitment to the stage's kind, at the use `vector`, the profile
0 and one-byte digests, with no type and no function. -/
abbrev spec := Flat.code vectorUse 0 1 [] [] Run.kind

/-- The vocabulary of the stage does not hold the vocabulary of `spec`. -/
theorem absent : (jointAt 3).holds spec.vocabulary = false := by decide +kernel
/-- At any fixed functions of the stage, the hash of a payload asked at bytes has no answer. -/
theorem unanswered (w : World) (b : ByteArray) :
    simulateQ (fixedAll J w) (askAt J (Flat.payloadHash vectorUse 1).key [.bytes b]) = none := by
  kernel_rfl

/-- The vocabulary of the stage with the hash of a payload declared after its first three
operations. -/
def extended : Vocabulary :=
  { jointAt 3 with operations := (jointAt 3).operations.take 3 ++
      Flat.payloadHash vectorUse 1 :: (jointAt 3).operations.drop 3 }

/-- The interpretation of `extended` with the carriers, the functions, the equality and the formats
of the stage's interpretation. -/
def model : Interpretation extended where
  checked := by decide +kernel
  carrier := J.carrier
  inhabited := J.inhabited
  functions := J.functions
  equal := J.equal
  formats := J.formats
  readers := ReadersAligned.of_check (by decide +kernel)

/-- `extended` holds the vocabulary of the stage. -/
theorem keeps : extended.holds (jointAt 3) = true := by decide +kernel
/-- `extended` holds the vocabulary of `spec`. -/
theorem holds : extended.holds spec.vocabulary = true := by decide +kernel
/-- `extended` declares the stage's kind at its key. -/
theorem declared : extended.kind? Run.kind.key = some Run.kind := rfl

/-- The hash of bytes at `fixed`: the digest of their sum from one, modulo 256. -/
def answers (bytes : List UInt8) := digestOf (byteSum 1 bytes)

/-- The fixed functions at `model`: at the hash of a payload at bytes, the digest `answers` of the
bytes; none at any other operation. -/
def fixed (op : Operation model) : Option (El model.carrier op.reply) :=
  if op.declaration.key = (Flat.payloadHash vectorUse 1).key then
    match encodeAll model.carrier _ op.arguments with
    | [.bytes b] =>
      if e : op.reply = HashTree.digestType 1 then
        some (e.symm ▸ (show El model.carrier (HashTree.digestType 1) from answers b.data.toList))
      else none
    | _ => none
  else none

/-- At `fixed`, the hash of a payload asked at bytes answers the digest `answers` of the bytes. -/
theorem hashes (b : ByteArray) :
    simulateQ (fixedAll model fixed) (askAt model (Flat.payloadHash vectorUse 1).key [.bytes b]) =
      some (encode model.carrier (HashTree.digestType 1) (answers b.data.toList)) := by kernel_rfl

/-- The position 2 at the label served. -/
def p : QueryPosition model served := ⟨(show Fin 3 from 2), by decide +kernel⟩
/-- The payload at the label served: the vector `known`. -/
def payload : PayloadOf model served := known
/-- The root: the digest of the byte 19. -/
def root := digestOf 19
/-- A natural as an answer at the label served. -/
def answer (n : Nat) : AnswerOf model served := n

/-- **The answer 4 alone meets the check's condition**: a natural `n` is 4 exactly where the hash of
`payload` written at the profile 0 is `root` and the read of `payload` at `p` is `n`. -/
theorem means (n : Nat) :
    n = 4 ↔ answers (writeValue model.formats 0 _ payload) = root ∧
      model.read served payload p = answer n := by
  have eq : answers (writeValue model.formats 0 _ payload) = root := by kernel_rfl
  rw [eq, and_iff_right rfl]
  change n = 4 ↔ 4 = n
  exact eq_comm

/-- The meaning of the check of `spec` at `fixed`, at the empty tuple as the setup, the root
`root`, the position 2, the answer `n` and the evidence `known`. -/
noncomputable def trial (n : Nat) := simulateQ (fixedAll model fixed)
  (meaning model spec.check []
    [.tuple [], encode model.carrier (HashTree.digestType 1) root, .nat 2, .nat n,
    encode model.carrier witness known])

/-- The check at the answer 4 gives true. -/
theorem accepted : trial 4 = some (.bool true) := by kernel_rfl
/-- The check at the answer 9 gives false. -/
theorem refused : trial 9 = some (.bool false) := by kernel_rfl

end QuodLibraryTests.Commitment.Premises.FlatCase

end
