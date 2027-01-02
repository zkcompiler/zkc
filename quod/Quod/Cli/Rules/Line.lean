module

public import Quod.Cli.Rules.Phrase

/-!
# Lines of the width

What is printed is written in lines of any length first, and here they get the width. A line is
broken at a blank. `filled` takes the last one that fits, and `balanced` one with the fewest open
brackets before it, which keeps the parts of a term together. A line that has no such blank stays as
it is.

A break that a phrase asks for is the mark `⏎`: what follows it stands on a line of its own, deeper
than the line that it is in.
-/

namespace Quod.Cli.Rules

public section

/-- The number of columns of a line. -/
def width : Nat :=
  100

def blanks (count : Nat) : String :=
  "".pushn ' ' count

def indentOf (line : String) : Nat :=
  (line.toList.takeWhile (· = ' ')).length

/-- The last blank of a line from one place on, up to another. -/
def lastBlank (line : List Char) (first last : Nat) : Option Nat :=
  ((line.take (last + 1)).zipIdx.filter fun (letter, place) => letter = ' ' && first ≤ place)
    |>.getLast? |>.map (·.2)

/-- What stays in one line: a tactic and its configuration. -/
def together (line : String) : String :=
  line.replace "by decide +kernel" "by␣decide␣+kernel"

def apart (line : String) : String :=
  line.replace "␣" " "

def isDoc (line : String) : Bool :=
  line.startsWith "/-- "

/-- The name that a declaration declares. -/
def titleOf (lines : List String) : Option String :=
  lines.findSome? fun line =>
    ["theorem ", "def ", "noncomputable def ", "abbrev ", "structure "].findSome? fun kind =>
      if line.startsWith kind then
        some ((line.drop kind.length).takeWhile fun letter =>
          isLetter letter || letter = '.').toString
      else none

/-- Whether a short name stands for one of the names that are `declared`, where a declaration has
this title. Lean looks for it behind each part of the title first. -/
def isHiddenIn (declared : List String) (title name : String) : Bool :=
  let parts := title.splitOn "."
  (List.range (parts.length - 1)).any fun before =>
    declared.contains (".".intercalate (parts.take (before + 1) ++ [name]))

/-- The lines of a declaration without the marks of the printer, in a namespace with this name at
its end that has the names `declared`. A function of the text has the name before its own where its
own stands in the declaration for something else. -/
def plainly (space : String) (declared lines : List String) : List String :=
  let others := (lines.filter (!isDoc ·)).flatMap words
  let isHidden := isHiddenIn declared ((titleOf lines).getD "")
  lines.map fun line => String.join <| (words (unmarked line)).map fun word =>
    if !word.startsWith "⌂" then word else
      let name := (word.drop 1).toString
      if others.contains name || isHidden name then s!"{space}.{name}" else name

/-! ## At the last blank -/

def filledFrom (deeper : String) : Nat → String → List String
  | 0, line => [line]
  | more + 1, line =>
    if line.length ≤ width then [line] else
      match lastBlank line.toList (deeper.length + 1) width with
      | none => [line]
      | some cut =>
        (line.take cut).toString ::
          filledFrom deeper more (deeper ++ (line.drop (cut + 1)).toString)

/-- The words of a paragraph in lines of the width. -/
def paragraph (words : String) : List String :=
  filledFrom "" words.length words

/-- A line in pieces of the width, broken at the last blank that fits. Each piece after the first
stands four columns deeper. -/
def filled (line : String) : List String :=
  let deeper := if isDoc line then "" else blanks (indentOf line + 4)
  (filledFrom deeper line.length (together line)).map apart

/-! ## Where the fewest brackets are open -/

/-- After these no line is broken: a binder stays with its body, and a function of types with its
argument. -/
def joining : List String :=
  ["fun", "∃", "∀", "Option", "key%", ".primitive"]

/-- The last of the blanks with the fewest open brackets before them, of those that fit, are not too
near to the beginning and have none of some words before them. In a comment brackets are no
matter. -/
def breakAt (joining : List String) (indent : Nat) (comment : Bool) (line : List Char) :
    Option Nat :=
  let start : Nat × Int × Option (Int × Nat) := (0, 0, none)
  let (_, _, best) := (line.take (width + 1)).foldl (init := start)
    fun (place, depth, best) letter =>
      let depth := if "([{⟨".contains letter then depth + 1
        else if ")]}⟩".contains letter then depth - 1 else depth
      let before := String.ofList (line.take place)
      let better := match best with
        | none => true
        | some (least, _) => comment || depth ≤ least
      if letter = ' ' && place > indent + 30 && better &&
          !(joining.any fun word => before.endsWith word) then
        (place + 1, depth, some (depth, place))
      else (place + 1, depth, best)
  match best with
  | some (_, place) => some place
  | none => lastBlank line (indent + 1) width

def balancedFrom (joining : List String) (comment : Bool) : Nat → Bool → String → List String
  | 0, _, line => [line]
  | more + 1, first, line =>
    if line.length ≤ width then [line] else
      let indent := indentOf line
      match breakAt joining indent comment line.toList with
      | none => [line]
      | some cut =>
        let deeper := if comment then "" else blanks (indent + if first then 4 else 0)
        (line.take cut).trimAsciiEnd.toString ::
          balancedFrom joining comment more false (deeper ++ (line.drop (cut + 1)).toString)

/-- The words of a comment that is no documentation, each line of them with its mark. -/
def remark (line : String) : List String :=
  let start : List String × String := ([], "")
  let (done, last) := ((line.drop 3).toString.splitOn " ").foldl (init := start)
    fun (done, last) word =>
      if last = "" then (done, word)
      else if last.length + 1 + word.length ≤ width - 3 then (done, s!"{last} {word}")
      else (done ++ [last], word)
  (done ++ [last]).map ("-- " ++ ·)

/-- A line in pieces of the width, broken where the fewest brackets are open. After `types` it is
not broken: they are words for types, which stay with what stands behind them. -/
def balanced (types : List String) (line : String) : List String :=
  let deeper := blanks (indentOf line + 4)
  let pieces := match line.splitOn "⏎" with
    | [] => []
    | first :: rest => first :: rest.map (deeper ++ ·)
  pieces.flatMap fun piece =>
    if piece.length ≤ width then [piece]
    else if piece.startsWith "-- " then remark piece
    else (balancedFrom (joining ++ types) (isDoc piece) piece.length true (together piece)).map
      apart

end

end Quod.Cli.Rules
