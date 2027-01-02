module

public import Quod.Cli.Rules.Type
public import Quod.Datum.Core
public import Quod.Datum.Def

/-!
# The functions that the code of a text means, to be read

The code of a function is a list of statements, and an author reads it as one function of its
arguments. So what a statement computes is put where it is used: what is known of a value (`Known`)
is a term, or the items of a tuple, or an item for each place of a sequence. Lean unfolds the two to
the same value, so nothing is proved of the difference.

A loop that carries nothing gives a sequence, whose item at a place is what the round there gives.
One that carries a value is `stateAt step start count`: the state before a round, by the round. An
item that the round gives reads the state at its place. The state after a loop has a name where it
is used more than once (`Computed.short`).

A function of the unit that has no word here leaves a mark in the text (`nothing`), and so does any
other expression or statement that the laws of typed code do not have.
-/

namespace Quod.Cli.Rules

open Quod.Datum

public section

variable [algebra : Algebra]

/-! ## What is known of a value -/

inductive Known where
  | term (phrase : Phrase)
  | tuple (items : List Known)
  /-- The item at each place. -/
  | sequence (item : Phrase → Known)
  deriving Inhabited

/-- A sequence as a function of its places, from its item at a place. Where the item is a function
at the place alone, the sequence is that function. -/
def sequenceOf (item : Phrase → Phrase) : Phrase :=
  let probe := item someplace
  let before := (probe.text.dropEnd 2).toString
  if probe.rank = .application && probe.text.endsWith " ␣" && !before.contains '␣' then
    ⟨before, if before.contains ' ' then .application else .word⟩
  else if probe.text.contains '␣' then
    let name := placeOf fun place => (item place).text
    function name (item (word name)).text
  else function "_" probe.text

namespace Known

mutual

def phrase : Known → Phrase
  | .term phrase => phrase
  | .tuple items => Rules.tuple (phrases items)
  | .sequence item => sequenceOf fun place => (item place).phrase
termination_by structural value => value

def phrases : List Known → List String
  | [] => []
  | item :: rest => item.phrase.text :: phrases rest
termination_by structural items => items

end

def none : Known :=
  .term nothing

def part (value : Known) (position : Nat) : Known :=
  match value with
  | .tuple items => items.getD position none
  | value => .term (value.phrase.part position)

def item (value : Known) (place : Phrase) : Known :=
  match value with
  | .sequence item => item place
  | value => .term ⟨s!"{value.phrase.at .application} {place.argument}", .application⟩

end Known

/-! ## What statements compute -/

/-- What makes names, from those that it made before. -/
abbrev Make :=
  StateM (List String)

/-- A name that is not in use here and was not made before: one of these, or the last with a number
behind it. -/
def fresh (here : Here) (names : List String) : Make String :=
  modifyGet fun made =>
    let name := letter names fun name => here.has name || made.contains name
    (name, name :: made)

/-- A value that statements compute, after the values that have names. -/
structure Computed where
  lets : List (String × String)
  value : Known
  deriving Inhabited

namespace Computed

/-- A value whose name is used once stands where it is used, and one that is not used is left
out. -/
def short (computed : Computed) : Computed :=
  let last := computed.value.phrase
  let (lets, value) := computed.lets.foldr (init := ([], last.text))
    fun (name, given) (lets, value) =>
      let used := (lets.map fun (_, text) => occurrences text name).sum + occurrences value name
      if used = 0 then (lets, value)
      else if used = 1 then
        (lets.map fun (one, text) => (one, put text name s!"({given})"),
          if value = name then given else put value name s!"({given})")
      else ((name, given) :: lets, value)
  let rank := if !lets.isEmpty then .free
    else if last.rank = .word then .application else last.rank
  ⟨lets, .term ⟨value, rank⟩⟩

/-- In one line. -/
def text (computed : Computed) : String :=
  let short := computed.short
  String.join (short.lets.map fun (name, given) => s!"let {name} := {given}; ") ++
    short.value.phrase.text

/-- A part of the value. -/
def part (computed : Computed) (position : Nat) : Computed :=
  { computed with value := computed.value.part position }

/-- What is known of the value: a term with its names, where it has some. -/
def known (computed : Computed) : Known :=
  if computed.lets.isEmpty then computed.value else .term ⟨computed.text, .free⟩

end Computed

/-! ## Expressions -/

/-- A term without a type that is said of the whole of it. -/
def withoutType (text type : String) : String :=
  let last := s!" : {type})"
  let inner := ((text.drop 1).dropEnd last.length).toString
  -- The first bracket is closed by the last one where no other closes it before.
  let closed := inner.toList.foldl (init := some 0) fun (depth : Option Nat) letter =>
    if letter = '(' then depth.map (· + 1)
    else if letter = ')' then depth.bind fun depth => if depth = 0 then .none else some (depth - 1)
    else depth
  if text.startsWith "(" && text.endsWith last && closed = some 0 then inner else text

/-- What a function of the unit gives: an operation between two values, or the element that a
natural is. -/
def Operator.term (operator : Operator) (result one other : Phrase) : Phrase :=
  match operator with
  | sum => one.plus other
  | difference => one.minus other
  | product => one.times other
  | multiple => one.multiple other
  | natural => ofType (ofType (withoutType one.text "Nat") "Nat").text result.text

/-- What an operation gives, from its sizes and its arguments. -/
def operation (here : Here) (called : Key) (size : Nat → Phrase) (argument : Nat → Known) : Known :=
  let one := (argument 0).phrase
  let other := (argument 1).phrase
  if called = Core.sequenceGet.key then (argument 0).item (size 0)
  else if called = Core.sequenceAppend.key then
    .sequence fun place =>
      let first := ((argument 0).item place).phrase.text
      let second := ((argument 1).item (place.minus (size 0))).phrase.text
      .term ⟨s!"if {(place.below (size 0)).text} then {first} else {second}", .free⟩
  else if called = Core.sequenceChunks.key then
    .sequence fun row => .sequence fun place =>
      (argument 0).item ((row.times (size 1)).plus place)
  else if called = Core.dataEq.key then .term (apply "decide" [one.equals other])
  else if called = Core.boolOr.key then .term (one.either other)
  else if called = Core.boolAnd.key then .term (one.both other)
  else if called = Core.boolNot.key then .term one.negated
  else match Algebra.find? called with
    | some (_, operator, row) =>
      let classes := Algebra.classesOver (Algebra.lettersOfAll (row.result :: row.parameters))
      let result := functionType here.elements row.result
      .term (operated classes (operator.term result one other))
    | none => .none

/-- What an expression gives, from what is known of the values in scope. -/
def expression (here : Here) (values : List Known) : Expression → Known
  | .function called ⟨sizes, _⟩ arguments =>
    operation here called (fun position => here.size (sizes.getD position (.mk [])))
      fun position => (arguments[position]?.bind (values[·]?)).getD .none
  | .natural (.literal value) => .term (number value)
  | .boolean value => .term (word (toString value))
  | .tuple items => .tuple (items.map (values.getD · .none))
  | .project whole position => (values.getD whole .none).part position
  | .sequence [one] => .sequence fun _ => values.getD one .none
  | .sequence (first :: others) =>
    let text (position : Nat) : Phrase := (values.getD position .none).phrase
    .term (apply "listed" [text first, word (listed (others.map (text · |>.text)))])
  | _ => .none

/-! ## Statements -/

/-- Whether a name that stands behind a text is the first of its term: it is no part of a longer
name, and no argument of what the text ends with. -/
def startsTerm (before : String) : Bool :=
  match before.toList.reverse with
  | [] => true
  | ' ' :: last :: _ =>
    !(isLetter last || last = ')' || last = ']') ||
      ["if ", "then ", "else "].any fun word => before.endsWith word
  | last :: _ => !isLetter last && last != '.'

/-- Whether a text applies a part of a tuple of this name to something. Lean takes that only where
it knows the type of the tuple. -/
def appliesPart (text name : String) : Bool :=
  let pieces := (unmarked text).splitOn (name ++ ".")
  (pieces.zip (pieces.drop 1)).any fun (before, after) =>
    let rest := (after.dropWhile fun letter => letter.isDigit || letter = '.').toString
    let argument := (rest.drop 1).toString
    let first := argument.toList.headD ' '
    rest.startsWith " " && (first = '(' || first.isAlphanum) &&
      !(["then ", "else "].any fun word => argument.startsWith word) && startsTerm before

/-- What statements give. `calls` are the functions in the slots, `values` what is known of the
values in scope, the newest first, and `lets` the states that have names. -/
def statements (calls : List String) (here : Here) (values : List Known)
    (lets : List (String × String)) : List Statement → Nat → Make Computed
  | [], last => return ⟨lets, values.getD last .none⟩
  | .compute _ value :: rest, last =>
    statements calls here (expression here values value :: values) lets rest last
  | .call _ slot sizes arguments :: rest, last =>
    let called := apply (calls.getD slot nothing.text)
      (sizes.map here.size ++ arguments.map fun position => (values.getD position .none).phrase)
    statements calls here (.term called :: values) lets rest last
  | .loop _ bound carried initial over _ (.mk inner given) :: rest, last => do
    let count := here.size bound
    let start := (values.getD initial .none).phrase
    let round (here : Here) (place : Phrase) (state : Known) : Make Computed :=
      let items := over.reverse.map fun position => (values.getD position .none).item place
      statements calls (here.round count place) (state :: items ++ values) [] inner given
    match carried with
    | .tuple [] =>
      let made ← get
      let items := .sequence fun place => (((round here place (.tuple [])).run made).1.part 1).known
      statements calls here (.tuple [.tuple [], items] :: values) lets rest last
    | _ =>
      let index := here.index
      let state := here.state
      let made ← round (here.withValue state) index (.term (word state))
      let name ← fresh here ["x", "y", "z"]
      let step := (made.part 0).text
      let binder := if appliesPart step state then
          (ofType state (functionType here.elements carried).text).text
        else orBlank step state
      let run (rounds : Phrase) : Phrase :=
        apply "stateAt" [word s!"(fun {orBlank step index.text} {binder} => {step})", start, rounds]
      let items := .sequence fun place =>
        (((round here place (.term (run place))).run []).1.part 1).known
      statements calls here (.tuple [.term (word name), items] :: values)
        (lets ++ [(name, (run count).text)]) rest last
  | _ :: _, _ => return ⟨lets, .none⟩

end

end Quod.Cli.Rules
