module

public import Quod.Bytes.Digest.Pieces
public import Quod.Cli.Data
public import Quod.Cli.Rules.Modules

/-!
# The modules beside a text

A text is a file `NAME.quod`, and the module of its data stands beside it as `Datum.lean`.
`readFile` gives what the bytes of the file say, or why there is nothing, and `dataSource` the
source of the module. `writeAll` reads the texts below a folder and writes the module of each.
Beside the texts that it is given by name it writes also the modules of their rules
(`Quod.Cli.Rules.modulesOf`), each over the unit that its text uses of those that it is given.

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

/-- What a text gives, from the bytes of its file, or why there is nothing. The text is read beside
these units and these records of units. -/
def readFile (units : List UnitData) (records : List UnitRecord) (file : String)
    (bytes : ByteArray) : Except String Module := do
  let some text := String.fromUTF8? bytes | throw s!"{file}: these bytes are no text in UTF-8"
  match elaborateWith units (text.toList.map (·.toNat)) records with
  | .error refusal => throw s!"{file}:{refusal.shown}"
  | .ok made => return made

/-- The source of the module of the data of a text that is read. -/
def dataSource (made : Module) (space : Lean.Name) (file : String) (bytes : ByteArray) : String :=
  (beside made space file (Bytes.Pieces.raw bytes.toList).digest.val).text

/-- **Read each text below a folder and write the module of its data beside it**, and beside each
text whose data has one of the namespaces `ruled` the modules of its rules, over the unit of
`algebras` that it uses. The folder is that of the modules below `root`, so the place of a text says
the namespace of its data. Refused are a folder with two texts, since both have one module, a
namespace of `ruled` that no text has, a text of `ruled` that uses no such unit, and a module of the
rules that has something for which the printer has no word. Where a module of the rules leaves
something out, what it says of this is said here too. -/
def writeAll (units : List UnitData) (records : List UnitRecord) (root : Lean.Name)
    (folder : System.FilePath) (ruled : List Lean.Name := [])
    (algebras : List Rules.Algebra := []) : IO Unit := do
  let texts := (← folder.walkDir).filter (·.extension == some "quod")
  let spaceOf (path : System.FilePath) : Lean.Name :=
    ((path.parent.getD folder).components.drop folder.components.length).foldl .str root
  for space in ruled do
    unless texts.any (spaceOf · == space) do
      throw (IO.userError s!"{space}: no text below {folder} has its data there")
  for path in texts do
    if (texts.filter (·.parent == path.parent)).size ≠ 1 then
      throw (IO.userError s!"{path}: another text stands in this folder")
    let space := spaceOf path
    let file := path.fileName.getD ""
    let bytes ← IO.FS.readBinFile path
    let made ← IO.ofExcept (readFile units records file bytes)
    let write (name source : String) : IO Unit := do
      let path := path.withFileName s!"{name}.lean"
      IO.FS.writeFile path source
      IO.println s!"{path}"
    write "Datum" (dataSource made space file bytes)
    if ruled.contains space then
      let some _ := algebras.find? fun one => made.uses.contains one.unit.name
        | throw (IO.userError s!"{path}: the text uses no unit that the rules of a text are over")
      for one in Rules.modulesOf made { title := shown made.name, file, space } do
        if let some reason := Rules.lacking [one.source] then
          throw (IO.userError s!"{path}: something in `{one.name}` has no word: {reason}")
        write one.name one.source
        for sentence in one.missing do
          IO.println s!"  {sentence}"

end

end Quod.Cli
