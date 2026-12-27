module

public import Quod.Printer.Scheme

/-!
# A module of data as Lean source

A module of data (`Source`) is declarations in their order, each a value under a name
(`Declaration`), below a text that says what they are. `Source.text` gives the source. Where a value
holds another that is declared above it, or a field of one, the name stands in its place: code in
hand names its definition, and a slot a definition that has its signature. Where more than one name
has the value, a name that begins as that of the declaration is taken before the others
(`ownFirst`). So of two schemes with equal parts the record of each names its own.

The names are given with the declarations, and are written as they are. A name with two parts may
begin with any word, also with one of Lean as `end`: Lean reads the whole as one name, and finds it
before any that is shorter.
-/

namespace Quod.Printer

open Quod.Datum Written

public section

/-- What a module of data declares. -/
inductive Datum where
  | kind (value : KindDecl)
  | vocabulary (value : Vocabulary)
  | definition (value : Def)
  | code (value : Resolved)
  | description (value : Description)
  | protocol (value : ResolvedDescription)
  | stages (value : List ResolvedDescription)
  | choices (value : DeploymentChoices)
  | numbers (value : List Number)
  | goals (value : List (Goal Resolved))
  | scheme (value : Scheme)
  /-- A digest of 32 bytes as one natural, written in hexadecimal. -/
  | digest (value : Nat)

/-- A digest in hexadecimal: the mark `0x` and 64 digits. -/
def hexadecimal (value : Nat) : String :=
  let digits := Nat.toDigits 16 value
  "0x" ++ String.ofList (List.replicate (64 - digits.length) '0' ++ digits)

/-- The type and the value, as they are written. -/
def Datum.written : Datum → String × Written
  | .kind value => ("KindDecl", Prints.written value)
  | .vocabulary value => ("Vocabulary", Prints.written value)
  | .definition value => ("Def", Prints.written value)
  | .code value => ("Resolved", Prints.written value)
  | .description value => ("Description", Prints.written value)
  | .protocol value => ("ResolvedDescription", Prints.written value)
  | .stages value => ("List ResolvedDescription", Prints.written value)
  | .choices value => ("DeploymentChoices", Prints.written value)
  | .numbers value => ("List Number", Prints.written value)
  | .goals value => ("List (Goal Resolved)", Prints.written value)
  | .scheme value => ("Scheme", Prints.written value)
  | .digest value => ("Nat", .word (hexadecimal value))

/-- The fields of a value that the name of its declaration gives a name to: the signature of a
definition and of a description, which stands again in the slot of what calls it. -/
def Datum.fields : Datum → List (String × Written)
  | .definition value => [("signature", Prints.written value.signature)]
  | .description value => [("signature", Prints.written value.signature)]
  | _ => []

/-- A value under a name. -/
structure Declaration where
  name : Lean.Name
  /-- What stands above the declaration. -/
  text : String
  value : Datum

/-- A module of data. -/
structure Source where
  imports : List Lean.Name
  /-- The heading of the text at the head of the module. -/
  title : String
  /-- The paragraphs below the heading. -/
  paragraphs : List String
  /-- The namespace of the declarations. -/
  space : Lean.Name
  declarations : List Declaration

/-- A declaration as it is written. -/
structure Declared where
  name : Lean.Name
  text : String
  type : String
  value : Written

/-- The names in the order in which a declaration takes them: first those that begin as its own,
and then the others, each in the order given. -/
def ownFirst (name : Lean.Name) (names : List Known) : List Known :=
  let (own, others) := names.partition (·.name.getRoot == name.getRoot)
  own ++ others

/-- The declarations as they are written, with the names of those above in the place of their
values. -/
def declared (names : List Known) : List Declaration → List Declared
  | [] => []
  | ⟨name, text, value⟩ :: rest =>
    let (type, whole) := value.written
    let fields := value.fields.map fun (field, part) =>
      (⟨.str name field, part.type, part.bare⟩ : Known)
    ⟨name, text, type, (whole.naming (ownFirst name names)).bare⟩ ::
      declared (names ++ ⟨name, type, whole.bare⟩ :: fields) rest

namespace Written.Page

/-- The page with the words of a text, each in the line where it fits, with so many columns after
it. -/
def words (page : Page) (after : Nat) (text : String) : Page :=
  match text.splitOn " " with
  | [] => page
  | first :: rest => rest.foldl (init := page.put first) fun page word =>
    if page.column + 1 + word.length + after ≤ width then page.put (" " ++ word)
    else (page.newLine page.indent).put word

/-- The page with lines, each as it is. -/
def lines (page : Page) (texts : List String) : Page :=
  texts.foldl (init := page) fun page text => (page.put text).newLine 0

end Written.Page

/-- The page with a declaration. -/
def Declared.placed (declaration : Declared) (page : Page) : Page :=
  let page := ((page.put "/-- ").words 3 declaration.text).put " -/" |>.newLine 0
  let page := page.put s!"def {declaration.name.toString (escape := false)} : {declaration.type}"
  let line := declaration.value.inLine false
  match declaration.value with
  | .fields values => rowsOfFields "" 0 2 values (page.put " where")
  | value =>
    if page.column + 4 + line.length ≤ width then page.put (" := " ++ line)
    else if 2 + line.length ≤ width then (page.put " :=").newLine 2 |>.put line
    else value.placed false 0 (page.put " := ")

/-- The text of a module of data. -/
def Source.text (source : Source) : String :=
  let page : Page := {}
  let page := page.lines (["module", ""] ++
    source.imports.map (fun name => s!"public import {name}") ++
    ["", "/-!", "# " ++ source.title])
  let page := source.paragraphs.foldl (init := page) fun page paragraph =>
    (page.newLine 0).words 0 paragraph |>.newLine 0
  let page := page.lines ["-/", "", s!"namespace {source.space}", "", "open Quod.Datum", "",
    "@[expose] public section", ""]
  let page := (declared [] source.declarations).foldl (init := page) fun page declaration =>
    (declaration.placed page).lines ["", ""]
  (page.lines ["end", "", s!"end {source.space}"]).text

end

end Quod.Printer
