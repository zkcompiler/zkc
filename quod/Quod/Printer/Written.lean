module

public import Lean.Data.Name

/-!
# Terms of Lean as they are written

Data is printed as Lean source in two steps. The first gives the term that says the data
(`Written`), with no layout. The second lays the term out in lines (`Written.placed`). Between the
two, a part of a term that a declaration has a name for is replaced by the name
(`Written.naming`).

A part is replaced only where the term says its type (`Written.known`), and only by a name of that
type: `⟨[], []⟩` says an interface, and static arguments as well.

The layout is this file's own, so a source that was printed is printed again in the same lines
under another version of Lean. A term stands in one line where it fits. Where it does not, its parts
go on in the next line, two columns further in than the line in which it begins, and the parts of a
block, such as the statements of a body, take a line each.
-/

namespace Quod.Printer

public section

/-! ## Terms -/

/-- A term of Lean as it is written. -/
inductive Written where
  /-- What stands alone: a name, a number, a string. -/
  | word (text : String)
  /-- A function or a constructor, and its arguments. -/
  | apply (function : String) (arguments : List Written)
  /-- Items between two marks, with commas. Where they do not fit in a line, the items of a block
  take a line each. -/
  | enclosed (opening closing : String) (block : Bool) (items : List Written)
  /-- A structure with the names of its fields, which is a block. -/
  | fields (values : List (String × Written))
  /-- A value whose type is known, so that the name of a declaration can stand for it. -/
  | known (type : String) (value : Written)
  deriving BEq

namespace Written

/-- The parts of a structure in their order. -/
def parts (values : List Written) : Written :=
  .enclosed "⟨" "⟩" false values

def pair (first second : Written) : Written :=
  .enclosed "(" ")" false [first, second]

def list (block : Bool) (items : List Written) : Written :=
  .enclosed "[" "]" block items

/-- The term without its type. -/
def bare : Written → Written
  | .known _ value => value
  | written => written

/-- The type of a term, where it is known. -/
def type : Written → String
  | .known type _ => type
  | _ => ""

/-- A name that stands for a value of a type. The value is written in full, with no name in it. -/
structure Known where
  name : Lean.Name
  type : String
  value : Written

mutual

/-- The term with the names of what is known in the place of the values. A value is compared before
anything inside it is named, so it does not matter which other names there were when it was
declared. -/
def naming (names : List Known) : Written → Written
  | .word text => .word text
  | .apply function arguments => .apply function (namingAll names arguments)
  | .enclosed opening closing block items =>
    .enclosed opening closing block (namingAll names items)
  | .fields values => .fields (namingFields names values)
  | .known type value =>
    match names.find? fun one => one.type == type && one.value == value with
    | some one => .word (one.name.toString (escape := false))
    | none => .known type (value.naming names)
termination_by structural written => written

def namingAll (names : List Known) : List Written → List Written
  | [] => []
  | first :: rest => first.naming names :: namingAll names rest
termination_by structural terms => terms

def namingFields (names : List Known) : List (String × Written) → List (String × Written)
  | [] => []
  | (field, value) :: rest => (field, value.naming names) :: namingFields names rest
termination_by structural fields => fields

end

/-! ## One line -/

mutual

/-- The term in one line. An application that is an argument stands in parentheses. -/
def inLine (argument : Bool) : Written → String
  | .word text => text
  | .apply function arguments =>
    let applied := " ".intercalate (function :: inLines true arguments)
    if argument && !arguments.isEmpty then "(" ++ applied ++ ")" else applied
  | .enclosed opening closing _ items =>
    opening ++ ", ".intercalate (inLines false items) ++ closing
  | .fields values => "{ " ++ ", ".intercalate (inLineFields values) ++ " }"
  | .known _ value => value.inLine argument
termination_by structural written => written

def inLines (argument : Bool) : List Written → List String
  | [] => []
  | first :: rest => first.inLine argument :: inLines argument rest
termination_by structural terms => terms

def inLineFields : List (String × Written) → List String
  | [] => []
  | (field, value) :: rest => (field ++ " := " ++ value.inLine false) :: inLineFields rest
termination_by structural fields => fields

end

mutual

/-- Whether a term holds a block. -/
def hasBlock : Written → Bool
  | .word _ => false
  | .apply _ arguments => haveBlock arguments
  | .enclosed _ _ block items => block && !items.isEmpty || haveBlock items
  | .fields values => !values.isEmpty
  | .known _ value => value.hasBlock
termination_by structural written => written

def haveBlock : List Written → Bool
  | [] => false
  | first :: rest => first.hasBlock || haveBlock rest
termination_by structural terms => terms

end

mutual

/-- The number of columns that a term needs in the line in which it begins. -/
def head : Written → Nat
  | .word text => text.length
  | .apply function _ => function.length + 1
  | .enclosed opening _ block items =>
    opening.length + if block then 0 else headOfFirst items
  | .fields _ => 1
  | .known _ value => value.head
termination_by structural written => written

def headOfFirst : List Written → Nat
  | [] => 1
  | first :: _ => first.head
termination_by structural terms => terms

end

/-! ## Lines -/

/-- The number of columns of a source. -/
def width : Nat := 100

/-- What is written of a source so far. -/
structure Page where
  text : String := ""
  /-- The number of columns that the last line has. -/
  column : Nat := 0
  /-- The number of columns by which the last line is indented. -/
  indent : Nat := 0

namespace Page

/-- The page with a text that has no line break. -/
def put (page : Page) (text : String) : Page :=
  { page with text := page.text ++ text, column := page.column + text.length }

/-- The page with a new line. -/
def newLine (page : Page) (indent : Nat) : Page :=
  ⟨page.text ++ "\n" ++ "".pushn ' ' indent, indent, indent⟩

/-- The page with the mark that closes a block. What follows in the line is indented as the line in
which the block began. -/
def close (page : Page) (indent : Nat) (mark : String) : Page :=
  { page.put mark with indent }

/-- The page at which an item begins that has another before it: after a space, or in a new line.
A new line is taken for an item that fits in it whole, or whose head does not fit here. So many
columns are needed after the item. -/
def next (page : Page) (argument : Bool) (after indent : Nat) (item : Written) : Page :=
  let length := (item.inLine argument).length + after
  if page.column + 1 + length ≤ width then page.put " "
  else if (item.hasBlock || indent + length > width) && page.column + 1 + item.head ≤ width then
    page.put " "
  else page.newLine indent

end Page

mutual

/-- The page with a term, after which so many columns are needed in the last line. -/
def placed (argument : Bool) (after : Nat) : Written → Page → Page
  | .word text, page => page.put text
  | .known _ value, page => value.placed argument after page
  | .apply function arguments, page =>
    let line := Written.inLine argument (.apply function arguments)
    if arguments.isEmpty || page.column + line.length + after ≤ width then page.put line
    else if argument then
      (others true "" (after + 1) (page.indent + 2) arguments (page.put ("(" ++ function))).put ")"
    else others true "" after (page.indent + 2) arguments (page.put function)
  | .enclosed opening closing block values, page =>
    let line := Written.inLine argument (.enclosed opening closing block values)
    let after' := after + closing.length
    if page.column + line.length + after ≤ width then page.put line
    else if block then
      (rows after' (page.indent + 2) values (page.put opening)).close page.indent closing
    else (items after' (page.indent + 2) values (page.put opening)).put closing
  | .fields values, page =>
    let line := Written.inLine argument (.fields values)
    if page.column + line.length + after ≤ width then page.put line
    else
      let rows := rowsOfFields "," (after + 2) (page.indent + 2) values (page.put "{")
      rows.close page.indent " }"
termination_by structural written => written

/-- The page with items that have another before them, each with a mark after it but the last. -/
def others (argument : Bool) (mark : String) (after indent : Nat) : List Written → Page → Page
  | [], page => page
  | item :: rest, page =>
    let needed := if rest.isEmpty then after else mark.length
    let placed := item.placed argument needed (page.next argument needed indent item)
    others argument mark after indent rest (if rest.isEmpty then placed else placed.put mark)
termination_by structural terms => terms

/-- The page with items between two marks, which are no block. -/
def items (after indent : Nat) : List Written → Page → Page
  | [], page => page
  | first :: rest, page =>
    if rest.isEmpty then first.placed false after page
    else others false "," after indent rest ((first.placed false 1 page).put ",")
termination_by structural terms => terms

/-- The page with the items of a block, each in a new line. -/
def rows (after indent : Nat) : List Written → Page → Page
  | [], page => page
  | item :: rest, page =>
    if rest.isEmpty then item.placed false after (page.newLine indent)
    else rows after indent rest ((item.placed false 1 (page.newLine indent)).put ",")
termination_by structural terms => terms

/-- The page with the fields of a structure, each in a new line. -/
def rowsOfFields (mark : String) (after indent : Nat) : List (String × Written) → Page → Page
  | [], page => page
  | (field, value) :: rest, page =>
    let page := (page.newLine indent).put (field ++ " := ")
    if rest.isEmpty then value.placed false after page
    else rowsOfFields mark after indent rest ((value.placed false mark.length page).put mark)
termination_by structural fields => fields

end

/-- A term as the text of a source. -/
def text (written : Written) : String :=
  (written.placed false 0 {}).text

end Written

end

end Quod.Printer
