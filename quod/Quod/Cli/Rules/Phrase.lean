module

/-!
# Phrases of Lean

What is printed of a text is put together from phrases. A phrase is a term or a type of Lean in one
line, with how strongly it holds together (`Rank`). What takes a phrase as a part says how strong it
has to be, and a weaker one stands in brackets there (`Phrase.at`).

A phrase is text and no tree, so a name is found in it as a word (`uses`). That finds what it has
to, since a name that is given to a value differs from every other word beside it. Where a name is
not found that is there, or a bracket is missing, Lean refuses the module that is printed.
-/

namespace Quod.Cli.Rules

public section

/-! ## How strongly a phrase holds together -/

/-- The ranks of phrases, the weakest first. -/
inductive Rank where
  /-- What goes on as far as it can: a function, a quantifier, an `if`, a `let`. -/
  | free
  | arrow
  /-- Propositions that all hold, or types of which a value has a part each. -/
  | joined
  /-- An equality or an order. -/
  | relation
  | sum
  | product
  /-- A multiple of an element of a group. -/
  | multiple
  | power
  | application
  /-- What stands alone: a name, a number, what is in brackets, and a part of one of these. -/
  | word
  deriving DecidableEq, Inhabited

/-- A term or a type of Lean in one line. -/
structure Phrase where
  text : String
  rank : Rank
  deriving Inhabited

/-- The phrase where one of a rank is asked: in brackets where it is weaker. -/
def Phrase.at (one : Phrase) (rank : Rank) : String :=
  if one.rank.ctorIdx < rank.ctorIdx then s!"({one.text})" else one.text

/-- The phrase as an argument of a function. -/
def Phrase.argument (one : Phrase) : String :=
  one.at .word

/-! ## Terms -/

def word (text : String) : Phrase :=
  ⟨text, .word⟩

def number (value : Nat) : Phrase :=
  word (toString value)

/-- What stands where the printer has no word for something. No module with it is written. -/
def nothing : Phrase :=
  word "‽"

/-- Whether something in a text has no word. -/
def lacks (text : String) : Bool :=
  text.contains '‽'

/-- A term with its type said. -/
def ofType (text type : String) : Phrase :=
  word s!"({text} : {type})"

/-- A function at arguments, and the function alone where there are none. -/
def apply (function : String) (arguments : List Phrase) : Phrase :=
  if arguments.isEmpty then word function
  else ⟨" ".intercalate (function :: arguments.map (·.argument)), .application⟩

/-- A list of terms. -/
def listed (items : List String) : String :=
  s!"[{", ".intercalate items}]"

/-- A tuple of the library: its items in pairs, and the empty tuple after the last. -/
def tuple (items : List String) : Phrase :=
  word (if items.isEmpty then "()" else s!"({", ".intercalate (items ++ ["()"])})")

/-- A function of a name. Where its value is a function again, both names stand at its head. -/
def function (name value : String) : Phrase :=
  ⟨if value.startsWith "fun " then s!"fun {name} {value.drop 4}" else s!"fun {name} => {value}",
    .free⟩

namespace Phrase

def plus (one other : Phrase) : Phrase :=
  ⟨s!"{one.at .sum} + {other.at .product}", .sum⟩

def minus (one other : Phrase) : Phrase :=
  ⟨s!"{one.at .sum} - {other.at .product}", .sum⟩

def times (one other : Phrase) : Phrase :=
  ⟨s!"{one.at .product} * {other.at .power}", .product⟩

def over (one other : Phrase) : Phrase :=
  ⟨s!"{one.at .product} / {other.at .power}", .product⟩

/-- The multiple of the second by the first. -/
def multiple (one other : Phrase) : Phrase :=
  ⟨s!"{one.at .power} • {other.at .multiple}", .multiple⟩

def power (base exponent : Phrase) : Phrase :=
  ⟨s!"{base.at .application} ^ {exponent.at .application}", .power⟩

/-- An item of a tuple of the library, by its position. -/
def part (one : Phrase) (position : Nat) : Phrase :=
  word (one.argument ++ String.join (List.replicate position ".2") ++ ".1")

def equals (one other : Phrase) : Phrase :=
  ⟨s!"{one.at .sum} = {other.at .sum}", .relation⟩

def below (one other : Phrase) : Phrase :=
  ⟨s!"{one.at .sum} < {other.at .sum}", .relation⟩

/-- That a truth value is true. -/
def holds (one : Phrase) : Phrase :=
  ⟨s!"{one.text} = true", .relation⟩

/-- A proof of the first of two propositions, from one of both. -/
def first (one : Phrase) : Phrase :=
  word s!"{one.argument}.1"

/-- A proof of the second of two propositions, from one of both. -/
def second (one : Phrase) : Phrase :=
  word s!"{one.argument}.2"

/-- A term at names. -/
def atNames (one : Phrase) (names : List String) : Phrase :=
  if names.isEmpty then one
  else ⟨" ".intercalate (one.at .application :: names), .application⟩

/-- A term at one more argument, the last. A function needs no brackets there. -/
def atLast (one last : Phrase) : Phrase :=
  if last.rank = .free then ⟨s!"{one.at .application} {last.text}", .free⟩
  else ⟨s!"{one.at .application} {last.argument}", .application⟩

end Phrase

/-- That each of some propositions holds. -/
def conjunction : List Phrase → Phrase
  | [] => word "True"
  | [one] => one
  | all => ⟨" ∧ ".intercalate (all.map (·.at .relation)), .joined⟩

/-! ## Marks

What a word stands for is known where a term is written, and is asked of whole theorems. So a term
has marks in its text, and they are taken away where a module is written (`plainly`).

A theorem with a premise that it has no use of is refused by Lean, so the printer has to know by
which classes a text computes: that the elements are a ring, or that they are a module over one. An
operation has behind it a mark of each class that it is of, and so has the name of a function that
has one in it. A class is known by its position among those of the unit, and its mark is a letter of
the area of Unicode for private use.

The printer has words of its own for variables, and a function of the text may have the name of one.
So the name of a function has the mark `⌂` before it. -/

/-- The mark of the first class. -/
def firstMark : Nat :=
  0xE000

/-- A term that is computed by some classes. -/
def computed (classes : List Nat) (one : Phrase) : Phrase :=
  { one with text := one.text ++ String.ofList (classes.map fun one => .ofNat (firstMark + one)) }

/-- The class of a mark. -/
def classOf? (letter : Char) : Option Nat :=
  if firstMark ≤ letter.toNat && letter.toNat < 0xF900 then some (letter.toNat - firstMark)
  else none

/-- The classes by which something in a text is computed, each once. -/
def computedBy (text : String) : List Nat :=
  (text.toList.filterMap classOf?).eraseDups

/-- A text without the marks of classes. -/
def unmarked (text : String) : String :=
  String.ofList (text.toList.filter fun letter => (classOf? letter).isNone)

/-- The name of a function of the text. -/
def ofText (name : String) : String :=
  "⌂" ++ name

/-! ## Names in a text -/

/-- Whether a letter may stand in a name. A dot stands between two names. -/
def isLetter (letter : Char) : Bool :=
  letter.isAlphanum || letter = '_' || letter = '\'' || letter = '⌂'

/-- The words of a text, made of some letters, and between them each other letter. -/
def wordsOf (isLetter : Char → Bool) (text : String) : List String :=
  let (last, all) := text.toList.foldl (init := (([], []) : List Char × List String))
    fun (word, all) letter =>
      if isLetter letter then (letter :: word, all)
      else ([], String.singleton letter :: String.ofList word.reverse :: all)
  (String.ofList last.reverse :: all).reverse

def words (text : String) : List String :=
  wordsOf isLetter text

/-- Whether a name stands in a text. -/
def uses (text name : String) : Bool :=
  (words text).contains name

/-- Whether a declaration stands in a text, by its name, which may have dots in it. -/
def mentions (text name : String) : Bool :=
  (wordsOf (fun letter => isLetter letter || letter = '.') text).contains name

/-- How often a name stands in a text. -/
def occurrences (text name : String) : Nat :=
  (words text).count name

/-- A text with another in the place of a name. -/
def put (text name value : String) : String :=
  String.join ((words text).map fun one => if one = name then value else one)

/-- A name where a text has a use of it, and else what stands for none. -/
def orBlank (text name : String) : String :=
  if uses text name then name else "_"

/-- A name for a binder that a text has perhaps no use of. -/
def orUnused (text name : String) : String :=
  if uses text name then name else s!"_{name}"

/-- A name with a small letter at its head. -/
def lowered (name : String) : String :=
  match name.toList with
  | first :: rest => String.ofList (first.toLower :: rest)
  | [] => name

/-- A name that is not in use: this one, or it with a number behind it. -/
def unused (used : List String) (name : String) : String :=
  (((List.range (used.length + 1)).map fun before =>
    if before = 0 then name else s!"{name}{before + 1}").find? (!used.contains ·)).getD name

/-- Some names that are not in use, each made from this one. -/
def unusedNames (used : List String) (name : String) (count : Nat) : List String :=
  (List.range count).foldl (init := []) fun names _ => names ++ [unused (names ++ used) name]

/-- Names, each once: with a number behind those that are there more often. -/
def distinct (names : List String) : List String :=
  names.zipIdx.foldl (init := []) fun taken (name, position) =>
    let number := (names.take position).count name + 1
    taken ++ [unused taken (if names.count name = 1 then name else s!"{name}{number}")]

/-- The first of some letters that is not in use, or the last with a number behind it. -/
def letter (letters : List String) (inUse : String → Bool) : String :=
  let last := letters.getLastD nothing.text
  let more := (List.range 20).map fun before => s!"{last}{before + 2}"
  ((letters ++ more).find? (!inUse ·)).getD nothing.text

/-- The letters for a place in a sequence. -/
def placeLetters : List String :=
  ["j", "k", "l", "h"]

/-- A letter for a place in a value, whose text has no use of it. -/
def placeIn (value : String) : String :=
  letter placeLetters (uses value)

/-- Stands for a place that has no name yet. -/
def someplace : Phrase :=
  word "␣"

/-- A letter for a place, from what stands at a place: in that text it is the place alone. -/
def placeOf (at_ : Phrase → String) : String :=
  let count := occurrences (at_ someplace) someplace.text
  letter placeLetters fun name => occurrences (at_ (word name)) name != count

/-- The words that printed statements and proofs take as names of their own. -/
def ownWords : List String :=
  ["after", "answers", "argument", "author", "behind", "below", "budget", "call", "claim", "coin",
    "count", "covered", "current", "each", "ended", "few", "fields", "gave", "gives", "held",
    "holds", "kept", "known", "largest", "last", "later", "less", "long", "loop", "made", "member",
    "message", "outer", "output", "own", "packet", "passes", "prime", "prover",
    "related", "relation", "result", "rounds", "said", "same", "scope", "starts", "state", "step",
    "valid", "value", "values", "weaker", "wire", "within", "witness"]

/-- The words of Lean and the constants of printed terms that a text may have as names. -/
def termWords : List String :=
  ["at", "by", "class", "decide", "do", "else", "encode", "end", "example", "export", "false",
    "for", "from", "fun", "have", "if", "in", "include", "instance", "let", "listed", "local",
    "match", "none", "notation", "nth", "omit", "open", "passAt", "prefix", "private", "public",
    "pure", "return", "rfl", "section", "show", "some", "stateAt", "structure", "then", "true",
    "variable", "where", "with"]

/-- Whether a variable of a printed term may have this name: it is a letter or one of some words,
perhaps with a number behind it. -/
def isOwn (words : List String) (name : String) : Bool :=
  let word := (name.dropEndWhile Char.isDigit).toString
  word.length ≤ 1 || words.contains word

/-- Names of a text as printed terms have them. One that is a word of theirs, or that is in use, has
a number behind it. -/
def renamed (inUse : List String) (names : List String) : List String :=
  names.foldl (init := []) fun others name => others ++ [unused (others ++ inUse) name]

/-- A function of names whose value is a phrase. A name that the phrase has no use of is a blank.
Where the phrase is a function at these names, or at some and then the last of these, it is that
function at what stands before them. -/
def under (names : List String) (one : Phrase) : Phrase :=
  without names.reverse one
where
  without : List String → Phrase → Phrase
    | [], one => one
    | name :: names, one =>
      let before := (one.text.dropEnd (name.length + 1)).toString
      if one.rank = .application && one.text.endsWith (" " ++ name) && !uses before name then
        without names ⟨before, if before.contains ' ' then .application else .word⟩
      else
        let named := (name :: names).reverse.map (orBlank one.text)
        ⟨s!"fun {" ".intercalate named} => {one.text}", .free⟩

/-! ## Proofs -/

/-- A line of a proof that gives a name to a term. -/
structure Line where
  name : String
  value : String
  /-- What stands for the name where the term is taken apart. -/
  pattern : String := name

def Line.text (line : Line) : String :=
  s!"have {line.pattern} := {line.value}"

/-- The lines that a term needs, in turn. -/
def needed (lines : List Line) (term : String) : List Line :=
  (lines.foldr (init := (([], words term) : List Line × List String)) fun line (kept, live) =>
    if live.contains line.name then
      (line :: kept, words line.value ++ live.filter (· != line.name))
    else (kept, live)).1

/-- A function of names whose body is lines and a term, each on a line of its own. A name that they
have no use of is a blank. -/
def functionOf (names : List String) (lines : List Line) (term : String) : String :=
  let lines := (needed lines term).map (·.text)
  let body := " ".intercalate (lines ++ [term])
  let head := if names.isEmpty then "" else s!"fun {" ".intercalate (names.map (orBlank body))} =>"
  if !lines.isEmpty then head ++ String.join ((lines ++ [term]).map ("⏎" ++ ·))
  else if names.isEmpty then term
  else s!"{head} {term}"

/-! ## Binders -/

/-- Names of one type before the statement of a declaration, after a space; nothing for no name. -/
def binder (names : List String) (type : String) : String :=
  if names.isEmpty then "" else s!" ({" ".intercalate names} : {type})"

/-- The same names where Lean finds them. -/
def implicit (names : List String) (type : String) : String :=
  if names.isEmpty then "" else s!" \{{" ".intercalate names} : {type}}"

/-- For all values of some names. -/
def forAll (names : List String) : String :=
  if names.isEmpty then "" else s!"∀ {" ".intercalate names}, "

/-- A comment that documents what follows it. -/
def doc (text : String) : String :=
  s!"/-- {text} -/"

/-- Names as arguments, each after a space. -/
def arguments (names : List String) : String :=
  String.join (names.map (" " ++ ·))

end

end Quod.Cli.Rules
