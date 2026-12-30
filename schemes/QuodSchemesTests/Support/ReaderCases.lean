module

public meta import Quod.Codec.Digest
public meta import QuodSchemes.Schnorr.Datum
public meta import QuodSchemesTests.EqualLogarithm.Programs
public meta import QuodSchemesTests.EqualRatio.Programs
public meta import QuodSchemesTests.EqualRatioLine.Programs
public meta import QuodSchemesTests.OpenedEntry.Programs
public meta import QuodSchemesTests.RepeatedRound.Programs
public meta import QuodSchemesTests.Schnorr.Programs
public meta import QuodSchemesTests.SumCheck.Programs
public meta import QuodTests.Codec.Forms
public meta import QuodTests.Support.NativeCommand

/-!
# The cases of the native reader of code

`writeCases` writes what the reader and the writer of code in hand do here, as lines of text that
the tests in `erat/` compare the native reader with. A file is written for each kind of case, in
the folder that is given:

* `forms.txt`: the forms of the language with the names of their parts;
* `tree.txt`: programs, each with its name, its stored bytes, its digest and the words of its
  tree, in full for a short program and by their SHA-256 for a longer one;
* `read.txt`: damaged copies of the bytes of each program, at every place of a short one and at
  about ten of a longer one, each with what was done at which place and the answer of the reader: of
  the tree that was read, the first eight bytes of the SHA-256 of its words and the first eight of
  its digest, or why the bytes were refused.

The programs are small ones that hold every form of the language
(`QuodTests.Codec.Forms`) and those of the schemes. Of each scheme they are the verifier and the
prover whose digests its tests pin, named by the folder of the scheme, and by the scheme too where
the text of the folder has more: `scripts/check_native_cases.py` compares the digests here with the
pinned ones.

A copy that is read is also written, and no file is written unless each gives its own bytes
again.
-/

namespace QuodSchemesTests.Support.ReaderCases

open Quod.Datum QuodTests.Codec
open QuodTests.NativeCommand (writeLines)

public meta section

/-- The programs by name: the small ones, the verifier and the prover of each scheme, and two more
functions of the scheme of signatures. -/
def programs : List (String × Resolved) := Forms.programs ++ [
  ("EqualLogarithm.verifier", EqualLogarithm.Programs.verifier),
  ("EqualLogarithm.prover", EqualLogarithm.Programs.prover),
  ("EqualRatio.verifier", EqualRatio.Programs.verifier),
  ("EqualRatio.prover", EqualRatio.Programs.prover),
  ("EqualRatioLine.verifier", EqualRatioLine.Programs.verifier),
  ("EqualRatioLine.prover", EqualRatioLine.Programs.prover),
  ("OpenedEntry.verifier", OpenedEntry.Programs.verifier),
  ("OpenedEntry.prover", OpenedEntry.Programs.prover),
  ("RepeatedRound.verifier", RepeatedRound.Programs.verifier),
  ("RepeatedRound.prover", RepeatedRound.Programs.prover),
  ("Schnorr.verifier", Schnorr.Programs.verifier),
  ("Schnorr.prover", Schnorr.Programs.prover),
  ("Schnorr.check", QuodSchemes.Schnorr.check_signature.linked),
  ("Schnorr.extractor", QuodSchemes.Schnorr.extract.linked),
  ("SumCheck.Table.verifier", SumCheck.Programs.Table.verifier),
  ("SumCheck.Table.prover", SumCheck.Programs.Table.prover),
  ("SumCheck.Tree.verifier", SumCheck.Programs.Tree.verifier),
  ("SumCheck.Tree.prover", SumCheck.Programs.Tree.prover),
  ("SumCheck.Circuit.verifier", SumCheck.Programs.Circuit.verifier),
  ("SumCheck.Circuit.prover", SumCheck.Programs.Circuit.prover),
  ("SumCheck.CircuitAt.verifier", SumCheck.Programs.CircuitAt.verifier),
  ("SumCheck.CircuitAt.prover", SumCheck.Programs.CircuitAt.prover)]

def stored (code : Resolved) : List UInt8 := Bytes.encode Resolved.write code

/-- Whether a program is short: its bytes are 400 or fewer. -/
def short (code : Resolved) : Bool := (stored code).length ≤ 400

def sha256 (text : String) : ByteArray := Sha256.hash text.toUTF8

/-! ## Damaged copies -/

/-- What is done to a sequence of bytes at a place. -/
inductive Damage where
  /-- The bits of a mask in the byte at the place are turned. -/
  | turned (mask : UInt8)
  /-- The byte at the place is left out. -/
  | dropped
  /-- The bytes end before the place. -/
  | cut

def Damage.apply (bytes : List UInt8) (place : Nat) : Damage → List UInt8
  | .turned mask => bytes.modify place (· ^^^ mask)
  | .dropped => bytes.eraseIdx place
  | .cut => bytes.take place

def Damage.name : Damage → String
  | .turned mask => s!"turned:{mask}"
  | .dropped => "dropped"
  | .cut => "cut"

def damages : List Damage := [.turned 1, .turned 2, .turned 4, .turned 128, .dropped, .cut]

/-- The name of a refusal and what it says. -/
def refusal : Bytes.ReadError → String
  | .truncated => "truncated"
  | .longNatural => "longNatural"
  | .unknownTag kind tag => s!"unknownTag {kind.replace " " "_"} {tag}"
  | .version found => s!"version {found}"
  | .trailing left => s!"trailing {left}"

/-- The answer of the reader on some bytes. -/
def answer (bytes : List UInt8) : Except String String :=
  match Bytes.decode Resolved.read bytes with
  | .ok code =>
    if stored code == bytes then
      let digest := (code.digestNumber.write.take 8).toByteArray
      .ok s!"read {Bytes.hex ((sha256 (words code)).extract 0 8)} {Bytes.hex digest}"
    else .error "bytes that were read are written as other bytes"
  | .error error => .ok (refusal error)

/-- The answers on the copies of some bytes that are damaged at a place. -/
def damagedAt (bytes : List UInt8) (place : Nat) : Except String (List String) :=
  damages.mapM fun damage => do
    return s!"{damage.name} {place} {← answer (damage.apply bytes place)}"

/-- The answers on the damaged copies of a program, a task for each place: at every place of a
short program and at about ten of a longer one. -/
def damaged (name : String) (code : Resolved) : List (Task (Except String (List String))) :=
  let bytes := stored code
  let step := if short code then 1 else bytes.length / 10 + 1
  let places := (List.range ((bytes.length + step - 1) / step)).map (step * ·)
  .pure (.ok [s!"program {name}"]) ::
    places.map fun place => Task.spawn fun _ => damagedAt bytes place

/-! ## The files -/

/-- A program with the words of its tree, in full for a short one. -/
def tree (name : String) (code : Resolved) : List String :=
  let text := words code
  [s!"program {name}", s!"bytes {Bytes.hex ⟨(stored code).toArray⟩}",
    s!"digest {code.digestNumber.hex}",
    if short code then s!"words {text}" else s!"sha256 {Bytes.hex (sha256 text)}"]

/-- The value of each task, in order, or the first error. -/
def gather {α : Type} (tasks : List (Task (Except String α))) : IO (List α) :=
  tasks.mapM fun task => IO.ofExcept task.get

/-- Write the files of cases to a folder. -/
def writeCases (folder : System.FilePath) : IO Unit := do
  let trees := programs.map fun (name, code) => Task.spawn fun _ => .ok (tree name code)
  let reads := programs.flatMap fun (name, code) => damaged name code
  IO.FS.createDirAll folder
  writeLines (folder / "forms.txt") language
  writeLines (folder / "tree.txt") (← gather trees).flatten
  writeLines (folder / "read.txt") (← gather reads).flatten

end

end QuodSchemesTests.Support.ReaderCases
