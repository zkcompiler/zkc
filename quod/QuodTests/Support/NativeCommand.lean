module

public meta import Quod.Codec.Digest
public meta import Quod.Codec.Instance

/-!
# What the native command is given of an instance

`erat prove` and `erat verify` read a folder with the items of an instance and of its prover
(`writeItems`), and a file each for the claim, the witness and the proof. `callsIn` writes such a
folder and says the words of both. The files of lines that the tests in `erat/` read are written
here too (`writeLines`), and a digest in one of them, in a word and in what is said to a person
(`digestText`).
-/

namespace QuodTests.NativeCommand

open Quod.Datum

public meta section

def digestText (digest : DigestNumber) : String := "0x" ++ Bytes.hex ⟨digest.write.toArray⟩

def writeLines (path : System.FilePath) (lines : List String) : IO Unit :=
  IO.FS.writeFile path (String.intercalate "\n" lines ++ "\n")

variable (records : List UnitRecord)

/-- **The items of an instance and of some provers of it**, each a line: every sequence of bytes
that is hashed for the record, for what its units declare, for its verifier and for the provers. An
error where the records lack a unit of the instance. -/
def itemLines (whole : Instance) (provers : List Resolved) : Except String (List String) :=
  match whole.items records with
  | some items => .ok <| (items ++ provers.flatMap (·.inputs)).map fun item =>
      Bytes.hex ⟨item.toArray⟩
  | none => .error "the library does not have a unit of the instance"

/-- Write the items of an instance and of its prover to a folder, each once. -/
def writeItems (folder : System.FilePath) (whole : Instance) (prover : Resolved) : IO Unit := do
  writeLines (folder / "items.txt") (← IO.ofExcept (itemLines records whole [prover])).eraseDups

/-- The words of the command for a proof of a claim and for the verdict on it, and the files of the
witness and of the proof. -/
structure Calls where
  prove : List String
  verify : List String
  witness : System.FilePath
  proof : System.FilePath

/-- Write to a folder what the command reads to prove a claim at an instance and to verify the
proof, and give the words for both. The limit is that of each string and each natural of a run. -/
def callsIn (folder : System.FilePath) (whole : Instance) (prover : Resolved)
    (claim witness : ByteArray) (limit : Nat) : IO Calls := do
  let (claimed, witnessed, proof) := (folder / "claim", folder / "witness", folder / "proof")
  writeItems records folder whole prover
  IO.FS.writeBinFile claimed claim
  IO.FS.writeBinFile witnessed witness
  let words := ["--release", folder.toString, "--instance", digestText whole.digest, "--claim",
    claimed.toString, "--proof", proof.toString, "--limit", toString limit]
  return ⟨"prove" :: words ++
      ["--prover", digestText prover.number, "--witness", witnessed.toString],
    "verify" :: words, witnessed, proof⟩

end

end QuodTests.NativeCommand
