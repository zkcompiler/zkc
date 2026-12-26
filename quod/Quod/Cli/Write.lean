module

public import Quod.Bytes.Digest
public import Quod.Cli.Data

/-!
# The module of data beside a text

A text is a file `NAME.quod`, and the module of its data stands beside it as `Datum.lean`. `printed`
gives the source of that module from the bytes of the file, or says why there is none, and
`writeAll` reads the texts below a folder and writes the module of each.

A test ties the module to the text: the kernel evaluates what the text gives and compares. The test
is built again when what the module gives its importers changes, and not when the file of the text
alone does. So the module holds the SHA-256 of the file (`fileDigest`), which
`scripts/check_texts.py` compares with the file. The script asks also that there is such a test.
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
def printed (units : List UnitData) (records : List UnitRecord) (space : Lean.Name) (file : String)
    (bytes : ByteArray) : Except String String := do
  let some text := String.fromUTF8? bytes | throw s!"{file}: these bytes are no text in UTF-8"
  match elaborateWith units (text.toList.map (·.toNat)) records with
  | .error refusal => throw s!"{file}:{refusal.shown}"
  | .ok made => return (beside made space file (Digest.ofBytes bytes.toList).number).text

/-- **Read each text below a folder and write the module of its data beside it.** The folder is that
of the modules below `root`, so the place of a text says the namespace of its data. A folder with
two texts is refused, since both have one module. -/
def writeAll (units : List UnitData) (records : List UnitRecord) (root : Lean.Name)
    (folder : System.FilePath) : IO Unit := do
  let texts := (← folder.walkDir).filter (·.extension == some "quod")
  for path in texts do
    let inside := (path.parent.getD folder).components.drop folder.components.length
    if (texts.filter (·.parent == path.parent)).size ≠ 1 then
      throw (IO.userError s!"{path}: another text stands in this folder")
    let source ← IO.ofExcept (printed units records (inside.foldl .str root)
      (path.fileName.getD "") (← IO.FS.readBinFile path))
    IO.FS.writeFile (path.withFileName "Datum.lean") source
    IO.println s!"{path.withFileName "Datum.lean"}"

end

end Quod.Cli
