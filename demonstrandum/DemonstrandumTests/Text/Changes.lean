module

import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Spec.Exits
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Text.Meaning
import QuodTests.Frontend.Schemes
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What a line finds

Where the code means something else than the text says, the line of the definition does not hold. It
is seen at one interpretation, in which the values of the field and of the group are naturals and
the question number `n` is answered by `n`: there the text and the code are run at some arguments.
-/

namespace DemonstrandumTests.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum Demonstrandum.Text
open OracleSpec OracleComp

/-! ## A run with numbers -/

/-- A value in which the elements of each primitive type are naturals. -/
abbrev Numbered := Val fun _ => Nat

mutual

/-- The numbers in a value, in order. -/
def numbers : Numbered → List Nat
  | .bool value => [value.toNat]
  | .nat value | .primitive _ value => [value]
  | .bytes value => value.data.toList.map (·.toNat)
  | .tuple items => numbersOf items
  | .sequence items => numbersIn items
  | .inject place payload => place :: numbers payload
  | .handle _ naturals _ name => name :: naturals
termination_by structural value => value

def numbersIn : Array Numbered → List Nat
  | ⟨items⟩ => numbersOf items
termination_by structural items => items

def numbersOf : List Numbered → List Nat
  | [] => []
  | first :: rest => numbers first ++ numbersOf rest
termination_by structural items => items

end

section Run

variable {vocabulary : Vocabulary} (checked : vocabulary.check = .ok ())
  (functions : FunctionMeanings (fun _ => Nat) vocabulary.functions)

/-- The interpretation with these functions of naturals. -/
abbrev counting : Interpretation vocabulary where
  checked := checked
  carrier := fun _ => Nat
  inhabited := fun _ => ⟨0⟩
  functions := functions
  formats := unwritten _
  readers := ReadersAligned.of_check checked

/-- A function of two naturals that tells its operands apart. -/
def weighted (first second x y : Nat) : Nat := first * x + second * y

/-- The name of an operation, as a number. -/
def nameOf : OperationKey → Nat
  | .declared name | .ofKind name _ => name.code

/-- The question number `n` is answered by `n`, and by `n` and `true` where the answer has two
parts. The state has the numbers of each question. -/
def answers : QueryImpl (operations (counting checked functions))
    (StateT (List (List Nat)) Option) :=
  ⟨fun operation log =>
    let asked := nameOf operation.declaration.key :: operation.naturals ++
      numbersOf (encodeAll _ _ operation.arguments)
    let value : Numbered := .primitive key% "field" (log.length + 1)
    match decode _ operation.reply value <|>
        decode _ operation.reply (.tuple [value, .bool true]) with
    | some answer => some (answer, asked :: log)
    | none => none⟩

/-- What is seen of a run: the numbers in its value, if it ends with one, and the questions. -/
def seen (process : Process (counting checked functions) Numbered) :
    Option (Option (List Nat) × List (List Nat)) :=
  match (simulateQ (withExits (answers checked functions)) process).run [] with
  | some (.ok value, log) => some (some (numbers value), log)
  | some (.error _, log) => some (none, log)
  | none => none

/-- Whether the code in a line and the text differ at these arguments: in the types of the head, or
in what is seen of the two runs. Where a parameter has a type with no value there is nothing to
compare, and a line is not to be so. -/
def differs (records : List UnitRecord) (text : List Nat) (line : Line)
    (arguments : List Numbered) : Bool :=
  match parse text with
  | .error _ => false
  | .ok file =>
    let names : Names (counting checked functions) := Names.ofFile records file
    let parameters := line.code.source.signature.parameters.map (·.eval line.sizes [] [])
    let result := line.code.source.signature.result.eval line.sizes [] []
    if names.head line.name line.sizes = some (parameters, result) ∧
        GroundTy.hasValueAll parameters = true then
      match decodeAll (fun _ => Nat) parameters arguments with
      | none => false
      | some typed =>
        let values := encodeAll (fun _ => Nat) parameters typed
        seen checked functions (names.gives line.name line.sizes values) !=
          seen checked functions (meaning _ line.code line.sizes values)
    else true

/-- **Where the two differ the line does not hold.** -/
theorem not_as_said {records : List UnitRecord} {text : List Nat} {line : Line}
    {arguments : List Numbered}
    (found : differs checked functions records text line arguments = true) :
    ∃ file, parse text = .ok file ∧
      ¬ (Names.ofFile (I := counting checked functions) records file).Says line := by
  unfold differs at found
  split at found
  · exact absurd found Bool.false_ne_true
  · next file parsed =>
    refine ⟨file, parsed, fun ⟨head, has, values⟩ => ?_⟩
    simp only [head, has, true_and, ↓reduceIte] at found
    split at found
    · exact Bool.false_ne_true found
    · next typed _ =>
      exact bne_iff_ne.mp found (congrArg (seen checked functions) (values typed))

/-- So no list that has the line says the code of the text. -/
theorem not_says {records : List UnitRecord} {text : List Nat} {lines : List Line} {line : Line}
    {arguments : List Numbered} (member : line ∈ lines)
    (found : differs checked functions records text line arguments = true) :
    ¬ Says vocabulary records text lines := fun ⟨_, parsed, _, _, held⟩ =>
  let ⟨_, same, fails⟩ := not_as_said checked functions found
  fails (Except.ok.inj (parsed.symm.trans same) ▸ held _ line member)

end Run

/-! ## What the statement asks beside the lines -/

/-- Where the statement holds there is an interpretation, so what it says of every one is not
empty. -/
theorem interpreted {vocabulary : Vocabulary} {records : List UnitRecord} {text : List Nat}
    {lines : List Line} (held : Says vocabulary records text lines) :
    Nonempty (Interpretation vocabulary) :=
  have ⟨_, _, _, checked, _⟩ := held
  have ⟨I, _⟩ := interpretation_exists checked (fun _ => Nat) (fun _ => ⟨0⟩) (unwritten _)
  ⟨I⟩

/-- **Where the vocabulary fails its check the statement does not hold.** Here a type is declared
twice. -/
example (records : List UnitRecord) (text : List Nat) (lines : List Line) :
    ¬ Says ⟨[⟨key% "field", true⟩, ⟨key% "field", true⟩], [], [], []⟩ records text lines :=
  fun ⟨_, _, _, checked, _⟩ => absurd checked (by decide +kernel)

/-- What needs a line: a definition with a body in the text, and a relation. -/
example : valueOf defined (parse (characters% "module partly

use arithmetic 1

type Pair = (field, field)

def elsewhere(pair: Pair) -> field = given

def here(pair: Pair) -> field: pair.0

protocol Bare roles(P, public V)(b: bool @(P, V)):
    guard @V b

relation Shown of Bare: b
")) = some [key% "here", key% "Shown"] := by kernel_rfl

/-- **Where one of them has no line the statement does not hold.** -/
theorem not_says_without {vocabulary : Vocabulary} {records : List UnitRecord} {text : List Nat}
    {lines : List Line} (name : Key)
    (missing : valueOf (fun file => decide (name ∈ defined file ∧ name ∉ lines.map (·.name)))
      (parse text) = some true) :
    ¬ Says vocabulary records text lines := fun ⟨_, parsed, named, _⟩ =>
  have ⟨needs, lacks⟩ := of_decide_eq_true
    (Option.some.inj ((congrArg (valueOf _) parsed).symm.trans missing))
  lacks (named name needs)

namespace Forms

/-! ## The text with each form -/

/-- The functions of the units, no two of them the same, in the order of the vocabulary: the sum,
the product, the power and the difference of the field, and the product of the group with a number
of the field on the right and on the left. -/
def functions : FunctionMeanings (fun _ => Nat) Printed.forms.vocabulary.functions :=
  (.total fun _ values => weighted 1 2 values.1 values.2.1,
    .total fun _ values => weighted 3 5 values.1 values.2.1,
    .total fun _ values => weighted 7 11 values.1 values.2.1,
    .total fun _ values => weighted 13 17 values.1 values.2.1,
    .total fun _ values => weighted 19 23 values.1 values.2.1,
    .total fun _ values => weighted 29 31 values.1 values.2.1, ())

theorem checked : Printed.forms.vocabulary.check = .ok () := by kernel_rfl

/-- A passage of the text and what is changed in it. -/
structure Passage where
  /-- The definition or the relation whose line is to find it. -/
  name : Key
  text : List Nat
  /-- Arguments of the two runs. -/
  trials : List (List Numbered)
  /-- A piece of the passage, and what stands in its place. -/
  changes : List (List Nat × List Nat)

def field (value : Nat) : Numbered := .primitive key% "field" value
def group (value : Nat) : Numbered := .primitive key% "group" value
def fields (values : List Nat) : Numbered := .sequence (values.map field).toArray

/-- The product of a number of the field and an element of the group. -/
def scaledBy (x g : Nat) : Numbered := group (weighted 29 31 x g)

local macro "change% " old:str new:str : term => `((characters% $old, characters% $new))

/-- Another form, or another order, in the place of what a passage has. -/
def passages : List Passage := [
  { name := key% "constants"
    text := constants
    trials := [[field 2]]
    changes := [
      change% "(3, true, false" "(4, true, false",
      change% "true, false, \"a" "true, true, \"a",
      change% "\"a\\x00\"" "\"a\\x01\"",
      change% "[x, (x)]" "[x]"] },
  { name := key% "sizes"
    text := sizes
    trials := [[
      .sequence (.replicate 8 (.bool true)), .nat 5, .sequence (.replicate 4 (.nat 5)),
      .tuple [fields [2, 3, 4], .sequence (.replicate 5 (.bool false))],
      .sequence #[.nat 0, .nat 1, .nat 2], .handle key% "row" [5] [] 8,
      .handle key% "codeword" [3] [.tuple [.primitive key% "field", .nat]] 9, .bytes ⟨#[1]⟩,
      .nat 2]]
    changes := [
      change% "2 * (n + 1)]" "2 + (n + 1)]",
      change% "2 * (n + 1)]" "2 * (n * 1)]",
      change% "2 * (n + 1)]" "2 * n + 1]",
      change% "index<2 ^ k>, c" "index<2 * k>, c",
      change% "index<2 ^ k>, c" "index<k ^ 2>, c",
      change% "n + 3 - 2]" "n + 3 + 2]",
      change% "d: Row<n, k>" "d: Row<k, n>",
      change% "[index<i + 1> for i" "[index<n + 1> for i",
      change% "Oracle<row<k>>,
"
        "Oracle<row<n>>,
",
      change% "codeword<n, (field, nat)>" "codeword<n, (nat, field)>",
      change% "j: index<n>" "j: index<k>",
      change% "(nat, nat): (n, k)" "(nat, nat): (k, n)",
      -- The value is the same number, of another type than the head has.
      change% "(nat, nat): (n, k)" "(nat, nat): (n, b)"] },
  { name := key% "parts"
    text := parts
    trials := [[.tuple [field 2, .tuple [.bool true, field 3], .nat 4]]]
    changes := [
      change% "(x, r, n) = p" "(n, r, x) = p",
      change% "(_, y) = r" "(y, _) = r",
      change% "p.1.0" "p.1.1"] },
  { name := key% "items"
    text := items
    trials := [[fields [2, 3, 4], .sequence #[fields [5], fields [6, 7], fields [8, 9, 10]]]]
    changes := [
      change% "(xs[2], ys" "(xs[1], ys",
      change% "ys[3 - 2]" "ys[3 - 1]"] },
  { name := key% "choices"
    text := choices
    trials := [[.bool true, field 2, field 3], [.bool false, field 2, field 3]]
    changes := [
      change% "a and x * y" "a or x * y",
      change% "a or x + y" "a and x + y",
      change% "not a," "a,",
      change% "then x * y else y * x" "then y * x else x * y"] },
  { name := key% "signs"
    text := signs
    trials := [[field 2, field 3, group 4]]
    changes := [
      change% "(x + y * x, x" "(x * y + x, x",
      change% "(x + y * x, x" "((x + y) * x, x",
      change% "x - y" "y - x",
      change% "x - y" "x + y",
      change% "x ^ y" "x * y",
      change% "(x + y) * g" "(x * y) * g",
      change% "g * x)" "x * g)"] },
  { name := key% "longer"
    text := calls
    trials := [[fields [2, 3], field 4]]
    changes := [
      change% "append<n, 1, field>(xs, [x]), k" "append<1, n, field>([x], xs), k"] },
  { name := key% "twice"
    text := calls
    trials := [[fields [2, 3], field 4, field 5]]
    changes := [
      change% "longer<2, 5>(xs, x)" "longer<2, 5>(xs, y)",
      change% "longer<3, 7>" "longer<3, 8>"] },
  { name := key% "orders"
    text := orders
    trials := [[field 2, field 1, field 3], [field 2, field 5, field 3]]
    changes := [
      change% "second(x: field, y: field)" "second(y: field, x: field)",
      change% "asked(x) * asked(y)" "asked(y) * asked(x)",
      change% "[asked(y), asked(z)]" "[asked(z), asked(y)]",
      change% "second(asked(z), asked(x))" "second(asked(x), asked(z))",
      change% "then asked(y) else asked(z)" "then asked(z) else asked(y)"] },
  { name := key% "skips"
    text := orders ++ skips
    trials := [[field 2, field 1], [field 2, field 5]]
    changes := [
      change% "asked(x) == y and asked(y) == x" "asked(y) == x and asked(x) == y",
      change% "asked(x) == y and asked(y) == x" "asked(x) == y or asked(y) == x",
      change% "asked(y) == x or asked(x) == y" "asked(x) == y or asked(y) == x",
      change% "asked(y) == x or asked(x) == y" "asked(y) == x and asked(x) == y"] },
  { name := key% "updates"
    text := updates
    trials := [[field 2, field 3]]
    changes := [
      change% "z := z * w
    w := z * w"
        "w := z * w
    z := z * w",
      change% "z := z * w
"
        "mut v = z * w
"] },
  { name := key% "questions"
    text := questions
    trials := [[group 2, .handle key% "row" [2] [] 3,
      .handle key% "codeword" [3] [.primitive key% "field"] 4, .nat 1, .nat 2]]
    changes := [
      change% "a <- ask group::hash(g)
    b <- ask row::query<2>(w, at)"
        "b <- ask row::query<2>(w, at)
    a <- ask group::hash(g)",
      change% "((b, c))" "((c, b))",
      change% "(_, e) <- ask" "(e, _) <- ask",
      change% "row::query<2>(w, at)" "row::query<3>(w, at)"] },
  { name := key% "rounds"
    text := rounds
    trials := [[fields [2, 3], field 4]]
    changes := [
      change% "b := i" "b := b",
      change% "a * xs[i]" "a * xs[0]",
      change% "a := c" "a := a",
      change% "for i in 0..2:
        b"
        "for i in 0..1:
        b"] },
  { name := key% "grows"
    text := grows
    trials := [[field 2, field 3]]
    changes := [
      change% "for i in 0..2 carry" "for i in 0..1 carry",
      change% "append<i + 1, 1, field>(xs, [y])" "append<i + 1, 1, field>(xs, [x])"] },
  { name := key% "collects"
    text := collects
    trials := [[fields [2, 3]]]
    changes := [
      change% "one = (i, j," "one = (j, i,",
      change% "asked(xs[j])" "asked(xs[i])"] },
  { name := key% "keeps"
    text := keeps
    trials := [[fields [2, 3], field 4]]
    changes := [
      change% "before = a
        a := asked(xs[i])"
        "a := asked(xs[i])
        before = a"] },
  { name := key% "Scaled"
    text := scaled
    trials := [
      [.tuple [group 2, scaledBy 2 2, .bool true], .tuple [field 2, .sequence #[.nat 1, .nat 2]]],
      [.tuple [group 2, scaledBy 3 2, .bool true], .tuple [field 2, .sequence #[.nat 1, .nat 2]]],
      [.tuple [group 2, scaledBy 3 2, .bool false], .tuple [field 2, .sequence #[.nat 1, .nat 1]]]]
    changes := [
      change% "n == 3 and (if b" "n == 3 or (if b",
      change% "x: field @P, h: group @(P, V)" "x: field @(P, V), h: group @P",
      change% "b: bool @all" "b: bool @P",
      change% "k: [index<n + 1>; 2] @P, b" "k: [index<n + 2>; 2] @P, b",
      change% "h == x * g else k[0] == k[1]" "k[0] == k[1] else h == x * g",
      change% "n == 3 and" "n == 4 and"] },
  { name := key% "Tripled"
    text := tripled
    -- The sum of the number 2 of the field three times is 10 with these functions.
    trials := [[.tuple [group 2, scaledBy 10 2], field 2]]
    changes := [
      change% "(g, h) = claim" "(h, g) = claim"] },
  { name := key% "Shown"
    text := shown
    trials := [[.bool true, .tuple []]]
    changes := [
      change% "Shown of Bare: not b" "Shown of Bare: b"] }]

/-- A text with another piece in the place of the first one that is the same as this. -/
def changed (old new : List Nat) : List Nat → List Nat
  | [] => []
  | first :: rest =>
    if old.isPrefixOf (first :: rest) then new ++ (first :: rest).drop old.length
    else first :: changed old new rest

/-- Whether this code of the definition and a text differ in one of the trials. -/
def Passage.fails (passage : Passage) (text : List Nat) (line : Line) : Bool :=
  passage.trials.any (differs checked functions records text line)

/-- Whether they differ at each change, and do not without a change. -/
def Passage.isHeld (passage : Passage) : Bool :=
  let text := shared ++ passage.text
  (lines.find? (·.name = passage.name)).any fun line => !passage.fails text line &&
    passage.changes.all fun (old, new) => passage.fails (changed old new text) line

/-- The line of each passage holds in its trials, and at each change it does not in one of them. -/
theorem isHeld : passages.all (·.isHeld) = true := by kernel_rfl

/-- **Each change is found.** Where one form stands in the place of another the line of the
definition does not hold. So the code is wrong for the changed text. And if the meaning took the one
form for the other, the line of the text as it is would not hold. -/
theorem changes_are_found {passage : Passage} (one : passage ∈ passages) {old new : List Nat}
    (change : (old, new) ∈ passage.changes) :
    ∃ line ∈ lines, line.name = passage.name ∧
      ∃ file, parse (changed old new (shared ++ passage.text)) = .ok file ∧
        ¬ (Names.ofFile (I := counting checked functions) records file).Says line := by
  have held := List.all_eq_true.mp isHeld passage one
  obtain ⟨line, found, held⟩ := (Option.any_eq_true _ _).mp held
  obtain ⟨_, _, differ⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp held).2 (old, new) change)
  exact ⟨line, List.mem_of_find?_eq_some found, by simpa using List.find?_some found,
    not_as_said checked functions differ⟩

/-- A line with a number for each static natural and one more does not hold. -/
example : ∃ file, parse (shared ++ calls) = .ok file ∧
    ¬ (Names.ofFile (I := counting checked functions) records file).Says
      ⟨key% "longer", Printed.longer.linked, [2, 5, 7]⟩ :=
  not_as_said checked functions (arguments := []) (by kernel_rfl)

/-- A line at a size at which a parameter has a type with no value does not hold, since any code
with this head would fit it. -/
example : ∃ file, parse (shared ++ sizes) = .ok file ∧
    ¬ (Names.ofFile (I := counting checked functions) records file).Says
      ⟨key% "sizes", Printed.sizes.linked, [0, 5]⟩ :=
  not_as_said checked functions (arguments := []) (by kernel_rfl)

/-! ## What `text_says` refuses

A statement with a premise, or with other code than the data has at the name, says less than that
the code of the text means what the text says. Where a line fails, the first line of the message
names the definition or the relation. -/

/-- error: `never` is no natural -/
#guard_msgs (substring := true) in
example (never : False) : Says Printed.forms.vocabulary records shared
    [⟨key% "asked", Printed.asked.linked, []⟩, ⟨key% "second", Printed.second.linked, []⟩] := by
  text_says

/-- error: at `second`: the code is Printed.asked.linked -/
#guard_msgs (substring := true) in
example : Says Printed.forms.vocabulary records shared
    [⟨key% "asked", Printed.asked.linked, []⟩, ⟨key% "second", Printed.asked.linked, []⟩] := by
  text_says

/-- error: this is not the vocabulary in the data of a text -/
#guard_msgs (substring := true) in
example : Says asking records shared
    [⟨key% "asked", Printed.asked.linked, []⟩, ⟨key% "second", Printed.second.linked, []⟩] := by
  text_says

/-- error: at `choices`: the two sides are -/
#guard_msgs (substring := true) in
example : Says Printed.forms.vocabulary records
    (changed (characters% "a and x") (characters% "a or x") (shared ++ choices))
    [⟨key% "asked", Printed.asked.linked, []⟩, ⟨key% "second", Printed.second.linked, []⟩,
      ⟨key% "choices", Printed.choices.linked, []⟩] := by
  text_says

/-- error: at `sizes`: a parameter has a type with no value -/
#guard_msgs (substring := true) in
example : Says Printed.forms.vocabulary records (shared ++ sizes)
    [⟨key% "asked", Printed.asked.linked, []⟩, ⟨key% "second", Printed.second.linked, []⟩,
      ⟨key% "sizes", Printed.sizes.linked, [0, 5]⟩] := by
  text_says

/-- error: at `second`: no line has this name -/
#guard_msgs (substring := true) in
example : Says Printed.forms.vocabulary records shared
    [⟨key% "asked", Printed.asked.linked, []⟩] := by
  text_says

/-! ## A mistake of the reader -/

/-- The code that the reader gives for a definition of a text. -/
def read (name : Key) (text : List Nat) : Option Resolved :=
  match elaborateWith units text records with
  | .ok made => (made.definitions.find? (·.name = name)).bind (·.linked)
  | .error _ => none

/-- Whether the code of a changed text and the text as it is differ in one of the trials. A reader
that takes the one form for the other gives this code for the text. -/
def Passage.isMisread (passage : Passage) (change : List Nat × List Nat) : Bool :=
  let text := shared ++ passage.text
  (read passage.name (changed change.1 change.2 text)).any fun code =>
    passage.fails text ⟨passage.name, code, []⟩

/-- **A reader that takes one of these forms for the other is found.** It gives code for the text
whose line does not hold: `and` for `or`, the branches of a choice or two operands exchanged. -/
example : (passages.filter fun passage => passage.name ∈ [key% "choices", key% "orders"]).all
    (fun passage => passage.changes.all passage.isMisread) = true := by kernel_rfl

end Forms

/-! ## A text with a file -/

namespace Linear

open QuodTests.Cli.Linear (linear.vocabulary check.linked)

def functions : FunctionMeanings (fun _ => Nat) linear.vocabulary.functions :=
  (.total fun _ values => weighted 1 2 values.1 values.2.1,
    .total fun _ values => weighted 3 5 values.1 values.2.1, ())

/-- The code of `linear.quod` is not that of the text with a product the other way round. -/
example : ¬ Says linear.vocabulary (Units.records ++ Schemes.records)
    (changed_characters% "../../../quod/QuodTests/Cli/Linear/linear.quod"
      "sent + c * claim.1" "sent + claim.1 * c") lines :=
  not_says (by kernel_rfl) functions (line := ⟨key% "check", check.linked, []⟩)
    (arguments := [.tuple [.primitive key% "field" 1, .primitive key% "field" 1],
      .primitive key% "field" 1, .primitive key% "field" 0, .primitive key% "field" 2])
    (.head _) (by kernel_rfl)

/-- The definition `check` needs its line, and so does the relation `Known`. -/
example : ¬ Says linear.vocabulary (Units.records ++ Schemes.records)
    (file_characters% "../../../quod/QuodTests/Cli/Linear/linear.quod") (lines.drop 1) :=
  not_says_without key% "check" (by kernel_rfl)

example : ¬ Says linear.vocabulary (Units.records ++ Schemes.records)
    (file_characters% "../../../quod/QuodTests/Cli/Linear/linear.quod") (lines.take 2) :=
  not_says_without key% "Known" (by kernel_rfl)

end Linear

end DemonstrandumTests.Text
