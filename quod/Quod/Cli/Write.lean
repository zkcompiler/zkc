module

public import Quod.Bytes.Digest
public import Quod.Cli.Data

/-!
# The module of data beside a text

A text is a file, and the module of its data stands beside it as `Datum.lean`. `printed` gives the
source of that module from the bytes of the file, or says why there is none, and `writeData` reads
the file and writes the module.

A test ties the module to the text: the kernel evaluates what the text gives and compares. The test
is built again when the module changes, and not when the file of the text alone does. So the module
holds the SHA-256 of the file (`fileDigest`), which `scripts/check_texts.py` compares with the file.
-/

namespace Quod.Cli

open Quod.Datum Quod.Frontend Quod.Printer

public section

/-- The module of the data that a text gives, where the text is a file with this SHA-256. -/
def beside (made : Module) (space : Lean.Name) (file : String) (digest : Nat) : Source :=
  let source := made.source space [
    s!"`just data` writes this module from `{file}`, the text beside it, and nothing here is " ++
      "written by hand. A test says that the text gives these values."]
  { source with declarations :=
      ⟨`fileDigest, s!"The SHA-256 of the file `{file}`.", .digest digest⟩ :: source.declarations }

/-- The source of the module of a text's data, from the bytes of the file, or why there is none. The
text is read beside these units and these records of units. -/
def printed (units : List TextUnit) (records : List UnitRecord) (space : Lean.Name) (file : String)
    (bytes : ByteArray) : Except String String := do
  let some text := String.fromUTF8? bytes | throw s!"{file}: these bytes are no text in UTF-8"
  match elaborateWith units (text.toList.map (·.toNat)) records with
  | .error refusal => throw s!"{file}:{refusal.shown}"
  | .ok made => return (beside made space file (Digest.ofBytes bytes.toList).number).text

/-- Read a text and write the module of its data beside it. -/
def writeData (units : List TextUnit) (records : List UnitRecord) (space : Lean.Name)
    (path : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  let source ← IO.ofExcept (printed units records space (path.fileName.getD "") bytes)
  IO.FS.writeFile (path.withFileName "Datum.lean") source

end

end Quod.Cli
