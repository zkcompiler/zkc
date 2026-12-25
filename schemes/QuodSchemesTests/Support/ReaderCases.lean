module

public meta import Quod.Codec.Digest
public meta import QuodSchemes.EqualRatio.Generated
public meta import QuodSchemes.OpenedEntry.Generated
public meta import QuodSchemes.RepeatedRound.Installation
public meta import QuodSchemes.Schnorr.Datum
public meta import QuodTests.Codec.Forms

/-!
# The cases of the native reader of code

`writeCases` writes what the reader and the writer of code in hand do here, as lines of text that
the tests in `erat/` compare the native reader with. A file is written for each kind of case, in
the folder that is given:

* `forms.txt`: the forms of the language with the names of their parts;
* `tree.txt`: programs, each with its name, its stored bytes, its digest and the words of its
  tree, in full for a small program and by their SHA-256 for a program of a scheme;
* `read.txt`: damaged copies of the bytes of each program, each with what was done at which
  place and the answer of the reader: of the tree that was read, the first eight bytes of the
  SHA-256 of its words and the first eight of its digest, or why the bytes were refused.

A copy that is read is also written, and no file is written unless each gives its own bytes
again.
-/

namespace QuodSchemesTests.Support.ReaderCases

open Quod.Datum QuodTests.Codec

public meta section

/-- The programs of the schemes by name. -/
def schemePrograms : List (String × Resolved) := [
  ("equal-ratio.verifier", QuodSchemes.EqualRatio.linkedVerify),
  ("equal-ratio.prover", QuodSchemes.EqualRatio.linkedProve),
  ("schnorr.check", QuodSchemes.Schnorr.linkedCheckSignature),
  ("schnorr.extractor", QuodSchemes.Schnorr.linkedExtract),
  ("repeated-round.verifier", QuodSchemes.RepeatedRound.verifierCode),
  ("repeated-round.prover", QuodSchemes.RepeatedRound.proverCode),
  ("opened-entry.verifier", QuodSchemes.OpenedEntry.Generated.verifierCode),
  ("opened-entry.prover", QuodSchemes.OpenedEntry.Generated.proverCode)]

def stored (code : Resolved) : List UInt8 := Bytes.encode Resolved.write code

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
  | .notText => "notText"
  | .unknownTag kind tag => s!"unknownTag {kind.replace " " "_"} {tag}"
  | .version found => s!"version {found}"
  | .trailing left => s!"trailing {left}"

/-- The answer of the reader on some bytes. -/
def answer (bytes : List UInt8) : Except String String :=
  match Bytes.decode Resolved.read bytes with
  | .ok code =>
    if stored code == bytes then
      let digest := (code.digest.write.take 8).toByteArray
      .ok s!"read {Bytes.hex ((sha256 (words code)).extract 0 8)} {Bytes.hex digest}"
    else .error "bytes that were read are written as other bytes"
  | .error error => .ok (refusal error)

/-- The answers on the copies of some bytes that are damaged at a place. -/
def damagedAt (bytes : List UInt8) (place : Nat) : Except String (List String) :=
  damages.mapM fun damage => do
    return s!"{damage.name} {place} {← answer (damage.apply bytes place)}"

/-- The answers on the copies of a program that are damaged at every `step`-th place, a task
for each place. -/
def damaged (step : Nat) (name : String) (code : Resolved) :
    List (Task (Except String (List String))) :=
  let bytes := stored code
  let places := (List.range ((bytes.length + step - 1) / step)).map (step * ·)
  .pure (.ok [s!"program {name}"]) ::
    places.map fun place => Task.spawn fun _ => damagedAt bytes place

/-! ## The files -/

/-- A program with the words of its tree, in full where `inFull` says so. -/
def tree (inFull : Bool) (name : String) (code : Resolved) : List String :=
  let text := words code
  [s!"program {name}", s!"bytes {Bytes.hex ⟨(stored code).toArray⟩}", s!"digest {code.digest.hex}",
    if inFull then s!"words {text}" else s!"sha256 {Bytes.hex (sha256 text)}"]

/-- The value of each task, in order, or the first error. -/
def gather {α : Type} (tasks : List (Task (Except String α))) : IO (List α) :=
  tasks.mapM fun task => IO.ofExcept task.get

def writeLines (path : System.FilePath) (lines : List String) : IO Unit :=
  IO.FS.writeFile path (String.intercalate "\n" lines ++ "\n")

/-- About ten places of a program of a scheme are damaged. -/
def step (code : Resolved) : Nat := (stored code).length / 10 + 1

/-- Write the files of cases to a folder. -/
def writeCases (folder : System.FilePath) : IO Unit := do
  let trees :=
    Forms.programs.map (fun (name, code) => Task.spawn fun _ => .ok (tree true name code)) ++
    schemePrograms.map (fun (name, code) => Task.spawn fun _ => .ok (tree false name code))
  let reads := Forms.programs.flatMap (fun (name, code) => damaged 1 name code) ++
    schemePrograms.flatMap (fun (name, code) => damaged (step code) name code)
  IO.FS.createDirAll folder
  writeLines (folder / "forms.txt") language
  writeLines (folder / "tree.txt") (← gather trees).flatten
  writeLines (folder / "read.txt") (← gather reads).flatten

end

end QuodSchemesTests.Support.ReaderCases
