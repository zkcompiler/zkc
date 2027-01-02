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
  /-- Truth values of which one holds. -/
  | either
  /-- Propositions or truth values that all hold, or types of which a value has a part each. -/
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

/-- What stands where the printer has no word for something, with the reason where it is known.
Nothing with it is printed. -/
def wordless (reason : String) : Phrase :=
  word s!"‽{reason}‽"

def nothing : Phrase :=
  wordless ""

/-- Why something is not printed for which the printer has no word. -/
def unworded : String :=
  "a step of it has no word in this printer"

/-- Why something in some lines has no word, where something has none. -/
def lacking (lines : List String) : Option String :=
  let reasons := lines.flatMap fun line =>
    (line.splitOn "‽").zipIdx.filterMap fun (piece, place) =>
      if place % 2 = 1 then some piece else none
  if reasons.isEmpty then none else some ((reasons.find? (· ≠ "")).getD unworded)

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

/-- Whether one of two truth values holds. -/
def either (one other : Phrase) : Phrase :=
  ⟨s!"{one.at .either} || {other.at .joined}", .either⟩

/-- Whether both of two truth values hold. -/
def both (one other : Phrase) : Phrase :=
  ⟨s!"{one.at .joined} && {other.at .relation}", .joined⟩

/-- Whether a truth value does not hold. An equality behind it would be read as a part of it, so it
holds together as little as one. -/
def negated (one : Phrase) : Phrase :=
  ⟨s!"!{one.at .application}", .relation⟩

/-- That a truth value is true. -/
def holds (one : Phrase) : Phrase :=
  ⟨s!"{one.at .sum} = true", .relation⟩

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
the area of Unicode for private use. An operation has one more, by which it is told from a function
(`operates`).

The printer has words of its own for variables, and a function of the text may have the name of one.
So the name of a function has the mark `⌂` before it. -/

/-- The mark of the first class. -/
def firstMark : Nat :=
  0xE000

/-- The mark of an operation. -/
def operationMark : Char :=
  .ofNat 0xF8FF

/-- A term that is computed by some classes. -/
def computed (classes : List Nat) (one : Phrase) : Phrase :=
  { one with text := one.text ++ String.ofList (classes.map fun one => .ofNat (firstMark + one)) }

/-- An operation that is of some classes. -/
def operated (classes : List Nat) (one : Phrase) : Phrase :=
  let one := computed classes one
  { one with text := one.text.push operationMark }

/-- Whether an operation between values stands in a text. -/
def operates (text : String) : Bool :=
  text.contains operationMark

/-- The class of a mark. -/
def classOf? (letter : Char) : Option Nat :=
  if firstMark ≤ letter.toNat && letter.toNat < operationMark.toNat then
    some (letter.toNat - firstMark)
  else none

/-- The classes by which something in a text is computed, each once. -/
def computedBy (text : String) : List Nat :=
  (text.toList.filterMap classOf?).eraseDups

/-- A text without these marks. -/
def unmarked (text : String) : String :=
  String.ofList (text.toList.filter fun letter =>
    (classOf? letter).isNone && letter != operationMark)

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
  ["At", "after", "answers", "argument", "author", "behind", "below", "budget", "call", "claim",
    "coin", "count", "covered", "current", "each", "ended", "few", "fields", "gave", "gives",
    "held", "holds", "item", "kept", "known", "largest", "last", "later", "less", "long", "loop",
    "made",
    "member", "message", "next", "out", "outer", "output", "own", "packet", "passed", "passes",
    "prime", "prover", "related", "relation", "result", "rounds", "said", "same", "scope", "starts",
    "state", "stated", "step", "together", "valid", "value", "values", "weaker", "wire", "within",
    "witness"]

/-- The words of Lean where printed modules are read, but for those with an underscore. The last
four are words in the type of a definition alone. -/
def leanWords : List String :=
  ["abbrev", "alias", "assertInstancesCommuteLiftImpl", "assumeInstancesCommuteDummy", "at",
    "attribute", "axiom", "bif", "break", "by", "calc", "catch", "class", "coinductive", "continue",
    "def", "deprecate", "deriving", "do", "dsimproc", "elab", "else", "end", "example", "exists",
    "export", "extends", "finally", "for", "forall", "from", "fun", "generalizing", "have", "haveI",
    "hiding", "idbg", "if", "import", "in", "include", "inductive", "inferInstanceAs", "infix",
    "infixl", "infixr", "initialize", "instance", "kerodon", "lemma", "let", "letI", "local",
    "logNamedError", "logNamedErrorAt", "logNamedWarning", "logNamedWarningAt", "macro", "match",
    "matches", "meta", "mut", "mutual", "namespace", "nofun", "nomatch", "noncomputable", "nonrec",
    "notation", "notation3", "omit", "opaque", "open", "partial", "postfix", "prefix", "private",
    "protected", "public", "recall", "renaming", "repeat", "reprove", "return", "says", "scoped",
    "seal", "section", "show", "simproc", "sorry", "stacks", "structure", "sudo", "suffices",
    "syntax", "then", "theorem", "throwError", "throwErrorAt", "throwNamedError",
    "throwNamedErrorAt", "to", "try", "universe", "unless", "unsafe", "unseal", "until", "using",
    "variable", "variables", "whatsnew", "where", "while", "with", "GL", "PiType", "Prop", "Sort",
    "StateRefT", "Type", "ensures", "given", "requires", "throws"]

/-- The constants of Lean and of the libraries that printed terms have, but for those of a unit. -/
def constants : List String :=
  ["Asks", "Author", "Bool", "Budget", "ByteArray", "Callee", "Callees", "Children", "CoinOf",
    "DecidableEq", "Demonstrandum", "ENNReal", "Export", "Exported", "Expr", "Fact", "Fin",
    "Finite", "Function", "Given", "GoalPublished", "HeldAt", "Id", "Interpretation", "Judgement",
    "Known", "Law", "List", "Nat", "NeZero", "NodeOwed", "NodeSound", "NodesOwed", "NodesSound",
    "Option", "OptionT", "OverLine", "Primes", "QueryImpl", "Resolved", "Round", "SampleableType",
    "Scope", "Shape", "Site", "Source", "True", "Ty", "Unit", "Val", "Vocabulary", "Whole",
    "acceptsLinked", "acceptsLinked_congr", "actionMeaning", "around_at", "ask_eq", "beforeAll",
    "benchOf", "bodyAt", "callMeaning", "calledScope", "calledScope_older", "calledScope_output",
    "calledScope_result", "carried_at", "catalogue", "chance_of_count", "checked", "childrenOf",
    "computed_list", "computed_part", "computed_tuple", "congrArg", "count_of_below", "decide",
    "decode", "demand_eq", "encode", "exportHeldAt", "exportHeldAt_le", "exportOfAlways", "false",
    "fixedAnswers", "givesAt", "hears_of_plain", "itemsOf", "itemsOf_length", "judgedBy", "le_rfl",
    "linkedDecision", "listed", "loop_eq", "loosened", "meaningAll", "none", "nth", "of_carried",
    "of_demand", "of_finish", "of_invoke", "of_loop", "of_output", "of_own", "of_perform",
    "of_shared", "opensHeard", "outputOf", "passAt", "provers", "pure", "reads_at", "reads_of",
    "rfl", "siteOf", "sized_tidy", "sizes_tidy", "some", "stateAt", "trivial", "true", "valuesAt",
    "valuesAt_again", "valuesAt_more", "wire_written"]

/-- Why nothing is printed of a function, a protocol or a record with this name: the names of its
theorems begin with it, and Mathlib refuses a name with two underscores in a row. -/
def underscores (name : String) : Option String :=
  if (name.splitOn "__").length = 1 then none else some "its name has two underscores in a row"

/-- What stands behind the name of a protocol or of a record in the names of what is printed of
it. -/
def declaredParts : List String :=
  ["Completeness", "Evidence", "Passes", "Says", "Soundness", "Spoken", "accepted", "bound",
    "called", "callees", "calls", "check", "check_value", "children", "claimType", "complete",
    "complete_goal", "decided", "decision", "exported", "given", "heard", "hears", "inside",
    "judged", "judged_is", "judged_value", "nodes", "nodes_given", "nodes_sound", "outputType",
    "overUnit", "plain", "quiet", "relates", "site", "sound", "sound_few", "sound_goal", "spoken",
    "start", "viewed", "wireType"]

/-- The first parts of names from the libraries that a protocol would hide: the modules open them,
or one of `declaredParts` stands behind them. -/
def openedSpaces : List String :=
  ["Demonstrandum", "Law", "OracleComp", "OracleSpec", "Quod", "QuodLibrary", "QuodSchemes"]

/-- Whether a variable of a printed term may have this name: it is a letter or one of some words,
perhaps with a number behind it. -/
def isOwn (words : List String) (name : String) : Bool :=
  let word := (name.dropEndWhile Char.isDigit).toString
  word.length ≤ 1 || words.contains word

/-- Names of a text as printed terms have them. One that is a word of theirs has a prime behind it,
which no name of a text has. What is there twice has a number behind it. -/
def renamed (isTaken : String → Bool) (names : List String) : List String :=
  names.foldl (init := []) fun others name =>
    others ++ [unused others (if isTaken name then s!"{name}'" else name)]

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
