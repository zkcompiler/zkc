module

public import Quod.Cli.Rules.Line
public import Quod.Cli.Rules.Record

/-!
# The modules that are printed of a text

Twelve modules are printed of a text beside the module of its data (`codeSheets`, `ruleSheets`,
`recordSheets`). Four are of its code. `Functions` has each function and each relation as typed code
and as a function of Lean, and `Decisions` the same of what the protocols check in place and of what
they decide. `Decided` says that a protocol decides what the function of its decision says, and
`Steps` what the steps give that everyone takes. Four are the rules. `Nodes` has them at the nodes
of a protocol, with what they leave to an author, and `Rules` the rule of each protocol for
soundness. `SpokenSteps` and `SpokenRules` have the same of the roles that speak. Four are of the
records of the text, and are printed where it has one: `Stated`, `Records`, `SpokenRecords` and
`Published`.

An author of proofs writes two modules between these, which `Published` reads: `Author.Relations`,
with the relation of each record in a reader's words, and `Author.Given`, with what the records ask.
The namespace of what is printed is that of the data with `Rules` behind it (`Place.rules`), and
that of what is published stands below that of the data (`Place.published`).

This is the one place that says what a printed module imports and opens. The names that stand in
the terms, which are of the laws of the source, are where the terms are made, and those of the unit
that the code is over are in its entry (`Algebra`). The caller of `modulesOf` gives the entry.
-/

namespace Quod.Cli.Rules

open Quod.Datum Quod.Frontend

public section

variable [algebra : Algebra]

/-- A text and where it stands. -/
structure Place where
  /-- The name of the text. -/
  title : String
  /-- The name of its file. -/
  file : String
  /-- The namespace of its data, which is also the name of its folder among the modules. -/
  space : Lean.Name

/-- The namespace of the printed modules, and that of the published statements. The first stands
beside that of the data and not below it: a protocol may have the name of the folder of its text,
and Mathlib refuses a name that has one part twice. -/
def Place.rules (place : Place) : Lean.Name :=
  match place.space with
  | .str root last => .str root s!"{last}Rules"
  | other => other

def Place.published (place : Place) : Lean.Name :=
  .str place.space "Published"

/-- A printed module, but for the text. -/
structure Sheet where
  name : Lean.Name
  /-- What it imports of the libraries, of the modules beside the text, and of these in private. -/
  libraries : List Lean.Name := []
  beside : List Lean.Name := []
  hidden : List Lean.Name := []
  /-- Its heading, from how the text is called. -/
  title : String → String
  paragraphs : List String := []
  /-- A paragraph behind these where a number of a record has its name in `Stated`. -/
  numbered : Option String := none
  space : Place → Lean.Name := Place.rules
  /-- The namespaces that it opens, in lines. -/
  opened : Place → List String
  /-- The lines that say over what it is. -/
  variables : List String := []
  /-- Whether a module that imports it sees the bodies of its definitions. -/
  isExposed : Bool := true
  print : Text → List SchemeDefinition → List Declaration

/-! ## What the modules open and speak of -/

private def codeNames (place : Place) : List String :=
  [s!"Quod.Datum Demonstrandum Demonstrandum.Unsized {algebra.space} {place.space}"]

/-- The names of the laws of code, and those of some more namespaces. -/
private def lawNames (more : String) (place : Place) : List String :=
  ["Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary" ++
      s!"{more} {place.space}",
    s!"{algebra.space} hiding meaning"]

private def ruleNames : Place → List String :=
  lawNames " Quod Demonstrandum.Source.Law OracleSpec OracleComp"

private def recordNames : Place → List String :=
  lawNames " QuodSchemes OracleSpec OracleComp"

/-- The namespace of the primes that have names. -/
private def primes : String :=
  s!"{Algebra.primesSpace}"

/-- Any types with the operations of the unit, and where `decided` is set with their equality. -/
private def anyTypes (decided : Bool) : String :=
  s!"variable{implicit Algebra.letters "Type"} {Elements.letters.assumptions}{
    if decided then Elements.decided Algebra.letters else ""}"

/-- An interpretation that has the unit, given in the open or not. -/
private def meantIn (binder : List String → String → String) : String :=
  s!"variable \{v : Vocabulary} {Assumption.declared.text}{binder ["I"] "Interpretation v"}"

/-- An interpretation at which the functions of the unit are the operations of its types. -/
private def lawfulIn (binder : List String → String → String) : String :=
  s!"{meantIn binder} {Elements.meant.assumptions} {Assumption.lawful.text}"

/-- The same with the answers of its oracles, and with coins that are drawn. -/
private def drawing : List String :=
  [lawfulIn implicit,
    s!"  (answers : QueryImpl (Asks I) Id) {Assumption.drawn.text}"]

/-- In words, what types the relation of an author is over: of more than one, those whose values the
relation has. -/
private def relatedOver : String :=
  if algebra.types.length = 1 then algebra.words.given
  else s!"those whose values it has of {algebra.words.given}"

/-! ## The modules -/

/-- The functions of a text, each as typed code and as a function, and of each other declaration why
it is not printed. -/
def Text.codes (text : Text) : List Declaration :=
  text.functions.flatMap (fun one =>
      [one.typed text.functions, one.function text.functions true]) ++
    text.refused.map fun (name, reason) => [s!"-- `{name}` has no typed code: {reason}."]

/-- The modules of the code of a text. -/
def codeSheets : List Sheet :=
  [{  name := `Functions
      libraries := [`Demonstrandum.Semantics.Unsized.Code, Algebra.module]
      beside := [`Datum]
      title := (s!"The functions of {·}, as typed code and as functions")
      opened := codeNames, variables := [anyTypes false]
      print := fun text _ => text.codes },
    { name := `Decisions
      libraries := [`Demonstrandum.Semantics.Unsized.Decision]
      beside := [`Functions]
      title := (s!"What the protocols of {·} decide, as typed code and as functions")
      opened := codeNames, variables := [anyTypes true]
      print := fun text _ => text.decisions },
    { name := `Decided
      libraries := [`Demonstrandum.Source.Unsized.Round]
      beside := [`Decisions]
      title := (s!"The protocols of {·} decide what their functions say")
      opened := lawNames "", variables := [lawfulIn binder], isExposed := false
      print := fun text _ => text.decisionTheorems },
    { name := `Steps
      libraries := [`Demonstrandum.Source.Unsized.Computed]
      beside := [`Decided]
      title := (s!"The steps that everyone takes in the protocols of {·}, where they run")
      opened := lawNames "", variables := [lawfulIn binder], isExposed := false
      print := fun text _ => text.stepTheorems }]

/-- The modules of the rules of a text. -/
def ruleSheets : List Sheet :=
  [{  name := `Nodes
      libraries := [`Demonstrandum.Source.Law.Owes.Nothing, `Demonstrandum.Source.Law.Sound.Before,
        `Demonstrandum.Source.Unsized.Callees, `Demonstrandum.Source.Unsized.Larger, Algebra.module]
      beside := [`Datum]
      title := (s!"The rules at the nodes of the protocols of {·}")
      paragraphs := ["Each protocol is here as one that is called. Of one that calls others are " ++
        "the rules at its nodes, with what they leave to an author."]
      opened := ruleNames
      variables := [meantIn implicit ++ " (answers : QueryImpl (Asks I) Id)"]
      print := fun text _ => text.nodes },
    { name := `Rules
      libraries := [`Demonstrandum.Source.Unsized.Relations]
      beside := [`Nodes, `Steps]
      title := (s!"The rule of each protocol of {·}")
      paragraphs := ["It gives evidence of the protocol at the relations of an author, from " ++
        "evidence of what the protocol calls."]
      opened := ruleNames, variables := drawing
      print := fun text _ => text.soundness },
    { name := `SpokenSteps
      libraries := [`Demonstrandum.Source.Unsized.Speaking.Typed]
      beside := [`Nodes, `Steps]
      title := (s!"The steps of the roles that speak in the protocols of {·}, where they run")
      paragraphs := ["They say what a role computes of values without their lengths."]
      opened := ruleNames, variables := [lawfulIn implicit], isExposed := false
      print := fun text _ => text.spokenSteps },
    { name := `SpokenRules
      beside := [`SpokenSteps]
      title := (s!"The speaking rule of each protocol of {·}")
      paragraphs := ["The roles that speak pass, from what an author owes at the nodes."]
      opened := ruleNames, variables := drawing
      print := fun text _ => text.spokenRules }]

/-- The modules of the records of a text. -/
def recordSheets : List Sheet :=
  [{  name := `Stated
      libraries := [`Demonstrandum.Statement.Published, algebra.primesModule]
      title := (s!"The records of {·} as a reader has them")
      paragraphs := ["Of each are the types of a claim and of a witness, and the bound of its " ++
        "goal of soundness."]
      numbered := some <| "Of the numbers over which the goals are published those stand here " ++
        "too for which the library has no name."
      opened := fun _ => [s!"Quod.Datum Demonstrandum {primes}"]
      print := fun text schemes => text.records schemes Recorded.stated },
    { name := `Records
      libraries := [`QuodSchemes.Record.OverLine.Soundness]
      beside := [`Rules, `Stated]
      title := (s!"What is asked for the soundness of the records of {·}")
      paragraphs := ["Of each is what its relation says of typed values, and what an author " ++
        "gives for its goal of soundness."]
      opened := recordNames, variables := [lawfulIn binder]
      print := fun text schemes => text.related schemes ++ text.records schemes Recorded.sound },
    { name := `SpokenRecords
      libraries := [`QuodSchemes.Record.OverLine.Completeness]
      beside := [`Records, `SpokenRules]
      title := (s!"What is asked for the completeness of the records of {·}")
      paragraphs := ["Of each is what an author gives for its goal of completeness."]
      opened := recordNames
      print := fun text schemes => text.records schemes Recorded.complete },
    { name := `Published
      libraries := `Demonstrandum.Statement.Published.Goal :: algebra.instances ++
        [`QuodLibrary.Provers, `QuodSchemes.Record.OverLine.Covers]
      beside := [`Author.Relations, `Datum, `Stated], hidden := [`Author.Given, `SpokenRecords]
      title := (s!"What is published of the records of {·}")
      paragraphs := ["The goals of soundness and of completeness that the text states, each of " ++
          "the instance that its record makes at sizes: in a reader's words, and as the goal of " ++
          "the text.",
        s!"An author gives of each record `R` the relation in a reader's words, over {
          relatedOver}, as `Author.R.Related` (the module `Author.Relations`), and with " ++
          "it `Author.R.soundness` and `Author.R.completeness`, of the types `R.Soundness` and " ++
          "`R.Completeness` (the module `Author.Given`)."]
      numbered := some <| "These are at the numbers that the statements have. One for which the " ++
        "library has no name has that of its setting in the text behind `R`, and the module " ++
        "`Stated` has its value."
      space := Place.published
      opened := fun place => [s!"Quod.Datum Demonstrandum QuodLibrary QuodSchemes {place.rules}",
        s!"{primes} hiding meaning"]
      isExposed := false
      print := fun text schemes => text.records schemes Recorded.published }]

/-! ## Their sources -/

/-- A module that is printed of a text, with the sentences in it that say what is not printed. -/
structure Printed where
  name : String
  source : String
  missing : List String

/-- The lines of a module that has these paragraphs and these declarations, where the modules that
are printed of the text declare the names `declared`. -/
def Sheet.lines (sheet : Sheet) (place : Place) (declared paragraphs : List String)
    (declarations : List Declaration) : List String :=
  let importing (word : String) (names : List Lean.Name) := names.map (s!"{word} {·}")
  let written := s!"`just data` writes this module from `{place.file}`, the text beside it, and " ++
    "nothing here is written by hand."
  let space := sheet.space place
  let part (lines : List String) : List String := if lines.isEmpty then [] else lines ++ [""]
  ["module", ""] ++
    part (importing "public import" (sheet.libraries ++ sheet.beside.map (place.space ++ ·)) ++
      importing "import" (sheet.hidden.map (place.space ++ ·))) ++
    ["/-!", s!"# {sheet.title s!"the text `{place.title}`"}"] ++
    (written :: paragraphs).flatMap ("" :: paragraph ·) ++
    ["-/", "", s!"namespace {space}", ""] ++
    part ((sheet.opened place).flatMap fun names => filled s!"open {names}") ++
    [if sheet.isExposed then "@[expose] public section" else "public section", ""] ++
    part (sheet.variables.flatMap (balanced Algebra.joining)) ++
    declarations.flatMap (fun lines =>
      part ((plainly place.rules.getString! declared lines).flatMap
        (balanced Algebra.joining))) ++
    ["end", "", s!"end {space}"]

/-- What a declaration says in the place of one that is not printed. -/
def missingIn : Declaration → Option String
  | [line] => if line.startsWith "-- " then some (line.drop 3).toString else none
  | _ => none

/-- **The modules that are printed of a text.** -/
def modulesOf (made : Frontend.Module) (place : Place) : List Printed :=
  let text := (readText made).lettered.worded.voiced
  let sheets := codeSheets ++ ruleSheets ++ if made.schemes.isEmpty then [] else recordSheets
  let printed := sheets.map fun sheet => (sheet, sheet.print text made.schemes)
  let declared := printed.flatMap (·.2.filterMap titleOf)
  let isNumbered := made.schemes.any fun one => match text.record one with
    | .ok record => !record.unnamed.isEmpty
    | .error _ => false
  printed.map fun (sheet, declarations) =>
    let paragraphs := sheet.paragraphs ++ if isNumbered then sheet.numbered.toList else []
    { name := toString sheet.name
      source := String.join ((sheet.lines place declared paragraphs declarations).map (· ++ "\n"))
      missing := declarations.filterMap missingIn }

end

end Quod.Cli.Rules
