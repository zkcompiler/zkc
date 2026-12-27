module

import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Signature
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Text.Meaning
import QuodTests.Frontend.Schemes
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines

/-!
# What the statement of a text asks, and what it does not say

`Says` is of a vocabulary, records of units, the characters of a text and lines. Here is what it
asks beside the runs that a line compares, with statements that do not hold for want of it; what the
tactic `text_says` refuses; and limits of what it says, each with a text that says something else
than the one that the code was made of, and of which the statement holds all the same.
-/

namespace DemonstrandumTests.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum Demonstrandum.Text

/-- The types of the parameters of the code in a line, at its numbers. -/
abbrev typesOf (line : Line) : List GroundTy :=
  line.code.signature.parameters.map (·.eval line.sizes [] [])

/-! ## What the statement asks -/

section Asked

variable {vocabulary : Vocabulary} {records : List UnitRecord} {text : List Nat} {lines : List Line}

/-- Where the statement holds there is an interpretation, so what it says of every one is not
empty. -/
theorem interpreted (held : Says vocabulary records text lines) :
    Nonempty (Interpretation vocabulary) :=
  have ⟨_, _, _, checked, _⟩ := held
  have ⟨I, _⟩ := interpretation_exists checked (fun _ => Nat) (fun _ => ⟨0⟩) (unwritten _)
  ⟨I⟩

/-- **Where the vocabulary fails its check the statement does not hold.** Here a type is declared
twice. -/
example : ¬ Says ⟨[⟨key% "field", true⟩, ⟨key% "field", true⟩], [], [], []⟩ records text lines :=
  fun ⟨_, _, _, checked, _⟩ => absurd checked (by decide +kernel)

/-- **Where the code in a line fails its check the statement does not hold.** -/
theorem not_says_unchecked {line : Line} (member : line ∈ lines)
    (fails : line.code.checked vocabulary = false) : ¬ Says vocabulary records text lines :=
  fun held =>
    have ⟨I⟩ := interpreted held
    have ⟨_, _, _, _, holds⟩ := held
    Bool.false_ne_true (fails.symm.trans (holds I line member).1)

/-- **No line holds because both sides fail.** Where a line holds, what the text says ends with no
fault at values of the types of the parameters. It asks operations of the interface of the code
alone, and gives a value of the type in the head. -/
theorem safe_of_says {I : Interpretation vocabulary} {names : Names I} {line : Line}
    (held : names.Says line) (arguments : ElAll I.carrier (typesOf line)) :
    Safe I (keyed I line.code.signature.interface.keys)
      (Reads I (line.code.signature.result.eval line.sizes [] []))
      (names.gives line.name line.sizes (encodeAll I.carrier _ arguments)) := by
  obtain ⟨checked, many, _, _, same⟩ := held
  rw [same arguments]
  exact meaning_safe I false line.code checked line.sizes _ many (readsAll_encodeAll I _ arguments)

/-- **Where a parameter has a type with no value the statement does not hold.** There is nothing to
compare, and all code with such a head would do. -/
theorem not_says_empty {line : Line} (member : line ∈ lines)
    (empty : GroundTy.hasValueAll (typesOf line) = false) :
    ¬ Says vocabulary records text lines :=
  fun held =>
    have ⟨I⟩ := interpreted held
    have ⟨_, _, _, _, holds⟩ := held
    Bool.false_ne_true (empty.symm.trans (holds I line member).2.2.2.1)

/-- **Where a definition or a relation has no line the statement does not hold.** -/
theorem not_says_without (name : Key)
    (missing : valueOf (fun file => decide (name ∈ defined file ∧ name ∉ lines.map (·.name)))
      (parse text) = some true) :
    ¬ Says vocabulary records text lines := fun ⟨_, parsed, named, _⟩ =>
  have ⟨needs, lacks⟩ := of_decide_eq_true
    (Option.some.inj ((congrArg (valueOf _) parsed).symm.trans missing))
  lacks (named name needs)

end Asked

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

namespace Linear

open QuodTests.Cli.Linear

/-- The definition `check` needs its line, and so does the relation `Known`. -/
example : ¬ Says linear.vocabulary (Units.records ++ Schemes.records)
    (file_characters% "../../../quod/QuodTests/Cli/Linear/linear.quod") (lines.drop 1) :=
  not_says_without key% "check" (by kernel_rfl)

example : ¬ Says linear.vocabulary (Units.records ++ Schemes.records)
    (file_characters% "../../../quod/QuodTests/Cli/Linear/linear.quod") (lines.take 2) :=
  not_says_without key% "Known" (by kernel_rfl)

end Linear

namespace Forms

/-! ## Two sides that fail

Without the check of the code the statement would hold of any code where both sides end with a
fault. -/

/-- The statement of a text with one line, without the check of the code in the line. -/
def SaysUnchecked (vocabulary : Vocabulary) (text : List Nat) (line : Line) : Prop :=
  ∃ file, parse text = .ok file ∧ (∀ name ∈ defined file, name ∈ [line.name]) ∧
    vocabulary.check = .ok () ∧ ∀ I : Interpretation vocabulary,
      line.sizes.length = line.code.signature.naturals ∧
      (Names.ofFile (I := I) records file).head line.name line.sizes =
        some (typesOf line, line.code.signature.result.eval line.sizes [] []) ∧
      GroundTy.hasValueAll (typesOf line) = true ∧
      ∀ arguments : ElAll I.carrier (typesOf line),
        (Names.ofFile (I := I) records file).gives line.name line.sizes
            (encodeAll I.carrier _ arguments) =
          meaning I line.code line.sizes (encodeAll I.carrier _ arguments)

/-- The check of the code is all that it leaves out. -/
theorem says_iff {vocabulary : Vocabulary} {text : List Nat} {line : Line} :
    Says vocabulary records text [line] ↔
      SaysUnchecked vocabulary text line ∧ line.code.checked vocabulary = true := by
  constructor
  · intro held
    have ⟨I⟩ := interpreted held
    obtain ⟨file, parsed, named, checked, holds⟩ := held
    exact ⟨⟨file, parsed, named, checked, fun I => (holds I line (.head _)).2⟩,
      (holds I line (.head _)).1⟩
  · rintro ⟨⟨file, parsed, named, checked, holds⟩, passes⟩
    refine ⟨file, parsed, named, checked, fun I other member => ?_⟩
    obtain rfl := List.mem_singleton.mp member
    exact ⟨passes, holds I⟩

/-- A vocabulary that passes its check and has no function. -/
def bare : Vocabulary := ⟨[⟨key% "field", true⟩], [], [], []⟩

/-- A text that says a sum. -/
def sum : List Nat := characters% "module forms

use arithmetic 1

def updates(x: field, y: field) -> (field, field): (x + y, x)
"

/-- The code of two products, where the text says a sum. -/
def products : Line := ⟨key% "updates", Printed.updates.linked, []⟩

/-- **The vocabulary is to have what the code calls.** Without the functions the sum and the
products both fail, and the check of the code refuses it. -/
example : SaysUnchecked bare sum products ∧ ¬ Says bare records sum [products] := by
  refine ⟨?_, not_says_unchecked (.head _) (by kernel_rfl)⟩
  text_tree
  exact ⟨by kernel_decides, by kernel_rfl, fun _ => ⟨by kernel_rfl, by kernel_cases,
    by kernel_rfl, fun _ => by kernel_cases⟩⟩

/-- A text in which a definition calls one whose body is elsewhere. -/
def called : List Nat := characters% "module forms

use arithmetic 1

def elsewhere(x: field) -> field = given

def second(x: field, y: field) -> field: elsewhere(y)
"

/-- Code of two parameters whose value is at a place where nothing is. -/
def broken : Line where
  name := key% "second"
  code := .mk
    { vocabulary := bare
      families := []
      interfaces := []
      slots := []
      packages := []
      signature := ⟨0, [.primitive key% "field", .primitive key% "field"], .primitive key% "field",
        ⟨[], []⟩⟩
      body := .mk [] 7 } 0 [] [] [] []

/-- What the text says of `second` fails, and so does this code. -/
example : SaysUnchecked Printed.forms.vocabulary called broken := by
  text_tree
  exact ⟨by kernel_decides, by kernel_rfl, fun _ => ⟨by kernel_rfl, by kernel_cases,
    by kernel_rfl, fun _ => by kernel_cases⟩⟩

/-- **Where a run comes to a definition whose body is elsewhere the statement does not hold**,
whatever the lines are. Each run of `second` does. The reader accepts this text. What it says of the
caller fails, and code that passes its check does not. -/
theorem not_says_called (vocabulary : Vocabulary) (lines : List Line) :
    ¬ Says vocabulary records called lines := by
  intro held
  obtain ⟨I⟩ := interpreted held
  obtain ⟨file, parsed, named, _, holds⟩ := held
  obtain ⟨tree, read, defines, fails⟩ : ∃ tree, parse called = .ok tree ∧
      key% "second" ∈ defined tree ∧ ∀ sizes values,
        (Names.ofFile (I := I) records tree).gives key% "second" sizes values = exit .fault := by
    text_tree
    refine ⟨by kernel_decides, fun sizes values => ?_⟩
    rcases sizes with _ | _
    · rcases values with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> kernel_cases
    · kernel_cases
  obtain rfl := Except.ok.inj (parsed.symm.trans read)
  obtain ⟨line, member, name⟩ := List.mem_map.mp (named _ defines)
  have holds := holds I line member
  obtain ⟨arguments⟩ := nonemptyAtAll I.inhabited _ holds.2.2.2.1
  have safe := safe_of_says holds arguments
  rw [name, fails] at safe
  exact safe rfl

example : valueOf (fun _ => ()) (elaborateWith units called records) = some () := by kernel_rfl

/-! ## A type with no value -/

/-- At zero a position of `sizes` has a type with no value. -/
example (text : List Nat) (lines : List Line)
    (member : ⟨key% "sizes", Printed.sizes.linked, [0, 5]⟩ ∈ lines) :
    ¬ Says Printed.forms.vocabulary records text lines :=
  not_says_empty member (by kernel_rfl)

/-! ## What `text_says` refuses

A statement with a premise, or with other code than the data has at the name, says less than that
the code of the text means what the text says. Where a line fails, the message begins with the name
of the definition or the relation. -/

/-- error: the goal is not that the code of a text means what the text says -/
#guard_msgs in
example : Says Printed.forms.vocabulary records shared [] ∨ True := by
  text_says

/-- error: `never` is no natural, and the statement is to assume nothing -/
#guard_msgs in
example (never : False) : Says Printed.forms.vocabulary records shared
    [⟨key% "asked", Printed.asked.linked, []⟩, ⟨key% "second", Printed.second.linked, []⟩] := by
  text_says

/-- error: at `second`: the code is Printed.asked.linked -/
#guard_msgs (substring := true) in
example : Says Printed.forms.vocabulary records shared
    [⟨key% "asked", Printed.asked.linked, []⟩, ⟨key% "second", Printed.asked.linked, []⟩] := by
  text_says

/-- error: this is not the vocabulary in the data of a text: asking -/
#guard_msgs in
example : Says asking records shared
    [⟨key% "asked", Printed.asked.linked, []⟩, ⟨key% "second", Printed.second.linked, []⟩] := by
  text_says

/-- error: at `second`: no line has this name -/
#guard_msgs in
example : Says Printed.forms.vocabulary records shared
    [⟨key% "asked", Printed.asked.linked, []⟩] := by
  text_says

/-! These stand for the data of a text whose vocabulary lacks the operation that `asked` asks. -/

def Lacking.forms.vocabulary : Vocabulary := bare
def Lacking.asked.linked : Resolved := Printed.asked.linked
def Lacking.second.linked : Resolved := Printed.second.linked

/-- error: at `asked`: the code fails its check in the vocabulary -/
#guard_msgs in
example : Says Lacking.forms.vocabulary records shared
    [⟨key% "asked", Lacking.asked.linked, []⟩, ⟨key% "second", Lacking.second.linked, []⟩] := by
  text_says

/-- error: at `asked`: the line has not one number for each static natural -/
#guard_msgs in
example : Says Printed.forms.vocabulary records shared
    [⟨key% "asked", Printed.asked.linked, [2]⟩, ⟨key% "second", Printed.second.linked, []⟩] := by
  text_says

/-- error: at `sizes`: a parameter has a type with no value -/
#guard_msgs in
example : Says Printed.forms.vocabulary records (shared ++ sizes)
    [⟨key% "asked", Printed.asked.linked, []⟩, ⟨key% "second", Printed.second.linked, []⟩,
      ⟨key% "sizes", Printed.sizes.linked, [0, 5]⟩] := by
  text_says

/-- error: at `updates`: the two sides are -/
#guard_msgs (substring := true) in
example : Says Printed.forms.vocabulary records sum
    [⟨key% "updates", Printed.updates.linked, []⟩] := by
  text_says

/-! ## What the statement does not say

Each text here says something else than the text with each form, where no line compares it. The
statement holds of it with the code of that text. -/

/-- **It does not say that the reader accepts the text**, nor does it compare the list after `asks`
or the word `mut`. The reader refuses this text: `asked` asks `hash` and not `toss`, and `z` is no
name that can be updated. -/
def loose : List Nat := characters% "module forms

use asking 1

def asked(x: field) -> field asks (toss):
    z = x
    z := x
    y <- ask hash<field>(z)
    return y
"

example : valueOf (fun _ => ()) (elaborateWith units loose records) = none ∧
    Says Printed.forms.vocabulary records loose [⟨key% "asked", Printed.asked.linked, []⟩] :=
  ⟨by kernel_rfl, by lines_hold⟩

/-- **A line says nothing of other numbers than its own.** Where the first of these is zero no round
of the loop runs. So nothing is compared of its body, which here calls a definition whose body is
elsewhere. -/
example : Says Printed.forms.vocabulary records (characters% "module forms

use arithmetic 1

def elsewhere(x: field) -> field = given

def table<n: nat, m: nat>(rows: [[field; m]; n], x: field) -> (field, field):
    mut a = x
    for i in 0..n:
        a := elsewhere(a)
    return (a, x)
") [⟨key% "table", Printed.table.linked, [0, 3]⟩] := by lines_hold

/-- **It says nothing of a protocol.** Here the check that the protocol writes is another one, and
the relation is the same. -/
example : Says Printed.forms.vocabulary records (characters% "module forms

protocol Bare roles(P, public V)(b: bool @(P, V)):
    guard @V b or not b

relation Shown of Bare: not b
") [⟨key% "Shown", Printed.Shown.linked, []⟩] := by lines_hold

end Forms

end DemonstrandumTests.Text
