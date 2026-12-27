module

public import QuodLibraryTests.Transport.Opening.Stage
public import QuodLibrary.Flat.Asked
public import QuodLibrary.Flat.Law
public import DemonstrandumTests.Support.KernelRfl

/-! The flat hash as the commitment of the stage's kind (`spec`). The vocabulary of the stage does
not hold the vocabulary of the flat code (`absent`), and at any fixed functions of the stage the
hash of a payload asked at bytes has no answer (`unanswered`). The vocabulary `extended` has the
stage's kind with what the unit of the line and the flat hash's declare: it holds the code's
vocabulary (`holds`, `declared`). The two units together are its library (`library`), and `model`
the interpretation. At the fixed functions `fixed`, the hash of bytes is the digest of their sum
from one (`answers`, `hashes`). At the payload `payload` and the root `root`, the hash of the
payload is the root and its read at the position 2 is a natural exactly where the natural is 4
(`means`), and the code's check with the payload in evidence accepts the answer 4 and refuses the
answer 9 (`trial`, `accepted`, `refused`). -/

@[expose] public section

/-! ## The flat hash requires a declaration outside the two deployments -/

namespace QuodLibraryTests.Commitment.Premises.FlatCase

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.FixedRun (bytesHash digestOf leafDigest)

/-- The flat hash as the code of a commitment to the stage's kind, at the use `vector`, the profile
0 and one-byte digests, with no type and no function. -/
abbrev spec := Flat.code vectorUse 0 1 [] [] Run.kind

/-- The vocabulary of the stage does not hold the vocabulary of `spec`. -/
theorem absent : (jointAt 3).holds spec.vocabulary = false := by decide +kernel
/-- At any fixed functions of the stage, the hash of a payload asked at bytes has no answer. -/
theorem unanswered (w : World) (b : ByteArray) :
    simulateQ (fixedAll J w) (askAt J (Flat.payloadHash vectorUse 1).key [.bytes b]) = none := by
  kernel_rfl

/-- The vocabulary of the stage's kind with what the unit of the line and that of the flat hash
declare. -/
def extended : Vocabulary :=
  UnitData.vocabulary [Run.kind] [QuodLibrary.Transport.declarations 1 1,
    Flat.declarations vectorUse 1]

/-- The type that the flat hash supplies: its digests. -/
def types : List SuppliedType := [Digest.supplied (Flat.names vectorUse) 1]

/-- The library of the line's unit and the flat hash's. -/
def library : Library extended where
  checked := by decide +kernel
  carrier := SuppliedType.carriers types
  inhabited := SuppliedType.inhabited_carriers types
  units := [QuodLibrary.Transport.entry _ 1 1, Flat.entry _ vectorUse 1 rfl]
  equal := SuppliedType.equals types
  formats := SuppliedType.formats types
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The interpretation of `extended`. -/
abbrev model : Interpretation extended := library.interpretation

/-- The library packs and unpacks the digests that the flat hash says. -/
theorem packs : Digest.Packs model (Flat.names vectorUse) 1 :=
  Flat.packs_of_valid library (by decide +kernel) rfl
    (List.mem_cons_of_mem _ List.mem_cons_self)

/-- `extended` holds the vocabulary of `spec`. -/
theorem holds : extended.holds spec.vocabulary = true := by decide +kernel
/-- `extended` declares the stage's kind at its key. -/
theorem declared : extended.kind? Run.kind.key = some Run.kind := rfl

/-- The hash of bytes at `fixed`: the digest of their sum from one, modulo 256. -/
def answers (bytes : List UInt8) : Digest 1 := leafDigest bytes

/-- The fixed functions at `model`: at the hash of a payload at bytes, the digest `answers` of the
bytes; none at any other operation. -/
def fixed (op : Operation model) : Option (El model.carrier op.reply) :=
  (bytesHash model 1 (Flat.payloadHash vectorUse 1).key "flat" answers).functions op

/-- At `fixed`, the hash of a payload asked at bytes answers the digest `answers` of the bytes. -/
theorem hashes (b : ByteArray) :
    simulateQ (fixedAll model fixed) (askAt model (Flat.payloadHash vectorUse 1).key [.bytes b]) =
      some (encode model.carrier (Digest.digestType 1) (answers b.data.toList)) := by kernel_rfl

/-- The position 2 at the label served. -/
def p : QueryPosition model served := ⟨(show Fin 3 from 2), by decide +kernel⟩
/-- The payload at the label served: the vector 5, 9, 4, as the stage's witness `known`. -/
def payload : PayloadOf model served := (show Vector from ![5,9,4])
/-- The root: the digest of the byte 19. -/
def root : Digest 1 := digestOf 19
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
`root`, the position 2, the answer `n` and the payload in evidence. -/
noncomputable def trial (n : Nat) := simulateQ (fixedAll model fixed)
  (meaning model spec.check []
    [.tuple [], packs.written root, .nat 2, .nat n, .sequence #[.nat 5, .nat 9, .nat 4]])

/-- The check at the answer 4 gives true. -/
theorem accepted : trial 4 = some (.bool true) := by kernel_rfl
/-- The check at the answer 9 gives false. -/
theorem refused : trial 9 = some (.bool false) := by kernel_rfl

end QuodLibraryTests.Commitment.Premises.FlatCase

end
