module

public import QuodTests.Support.PrintedText
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Types.Size
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Text.Meaning
import DemonstrandumTests.Text.Protocols.Meaning
import QuodTests.Frontend.Schemes
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText
import QuodTests.Support.TextLines
meta import DemonstrandumTests.Text.Forms

/-!
# What the statement of a text asks, and what it does not say

`Says` is of a vocabulary, records of units, the characters of a text and lines. Here is what it
asks beside the runs that a line compares, with statements that do not hold for want of it; what the
tactic `text_says` refuses, and how it takes lines from another theorem; and limits of what it says,
each with a text that says something else than the one that the code was made of, and of which the
statement holds all the same.
-/

namespace DemonstrandumTests.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum Demonstrandum.Text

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

/-- **Where a line has no code, or code that fails its check, the statement does not hold.** -/
theorem not_says_unchecked {line : Line} (member : line ∈ lines)
    (fails : line.code.all (!·.checked vocabulary) = true) :
    ¬ Says vocabulary records text lines := fun held => by
  obtain ⟨I⟩ := interpreted held
  obtain ⟨_, _, _, _, holds⟩ := held
  obtain ⟨code, is, checked, _⟩ := holds I line member
  simp [is, checked] at fails

/-- **No line holds because both sides fail.** Where a line holds, what the text says ends with no
fault at values of the types of the parameters. It asks operations of the interface of the code
alone, and gives a value of the type of the result. -/
theorem safe_of_says {I : Interpretation vocabulary} {names : Names I} {line : Line}
    (held : names.Says line) {code : Resolved} (is : line.code = some code) {naturals : List Nat}
    (many : naturals.length = code.signature.naturals)
    (arguments : ElAll I.carrier (parametersAt code naturals)) :
    ∃ said, names.subject line.subject naturals = some said ∧
      Safe I (keyed I code.signature.interface.keys)
        (Reads I (code.signature.result.eval naturals [] []))
        (said.gives (encodeAll I.carrier _ arguments)) := by
  obtain ⟨_, is', checked, holds⟩ := held
  obtain rfl := Option.some.inj (is.symm.trans is')
  obtain ⟨said, there, _, _, same⟩ := holds naturals many
  refine ⟨said, there, ?_⟩
  rw [same arguments]
  exact meaning_safe I false _ checked naturals _ many (readsAll_encodeAll I _ arguments)

/-- **Where no line is without arguments each one compares a run**, at every interpretation. -/
theorem compared (held : Says vocabulary records text lines) {number : Nat}
    (none : held.withoutArguments number = []) (I : Interpretation vocabulary) {line : Line}
    (member : line ∈ lines) :
    ∃ code naturals, line.code = some code ∧ naturals.length = code.signature.naturals ∧
      Nonempty (ElAll I.carrier (parametersAt code naturals)) := by
  have found := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp none) line member
  obtain ⟨code, is, valued⟩ := (Option.any_eq_true ..).mp (by simpa using found)
  exact ⟨code, _, is, List.length_replicate .., nonemptyAtAll I.inhabited _ valued⟩

/-- **Where the text gives code to something that has no line the statement does not hold.** -/
theorem not_says_without
    (missing : valueOf (fun file => (subjects file).any fun each =>
      each.all (decide <| · ∉ lines.map (·.subject))) (parse text) = some true) :
    ¬ Says vocabulary records text lines := fun ⟨_, parsed, named, _⟩ => by
  have found := Option.some.inj ((congrArg (valueOf _) parsed).symm.trans missing)
  obtain ⟨each, one, none⟩ := List.any_eq_true.mp found
  obtain ⟨line, member, here⟩ := named each one
  exact of_decide_eq_true (List.all_eq_true.mp none _ here) (List.mem_map_of_mem member)

/-- **Where a text says nothing of something that it gives code to the statement does not hold**,
whatever the lines are. -/
theorem not_says_nothing (vocabulary : Vocabulary) (lines : List Line) {subject : Subject}
    (nothing : ∃ file, parse text = .ok file ∧ [subject] ∈ subjects file ∧
      ∀ (I : Interpretation vocabulary) naturals,
        (Names.ofFile (I := I) records file).subject subject naturals = none) :
    ¬ Says vocabulary records text lines := fun held => by
  obtain ⟨I⟩ := interpreted held
  obtain ⟨_, parsed, named, _, holds⟩ := held
  obtain ⟨_, parsed', needs, none⟩ := nothing
  obtain rfl := Except.ok.inj (parsed.symm.trans parsed')
  obtain ⟨line, member, here⟩ := named _ needs
  obtain ⟨code, _, _, all⟩ := holds I line member
  obtain ⟨_, said, _⟩ := all (.replicate code.signature.naturals 0) (List.length_replicate ..)
  rw [List.mem_singleton.mp here, none I] at said
  cases said

end Asked

/-- What needs a line: a definition with a body in the text, a relation, and of a protocol what the
roles beside the public verifiers do together, what all roles do together, the decision, and either
what the public verifiers hear or what they do. -/
example : valueOf subjects (parse (characters% "module partly

use arithmetic 1

type Pair = (field, field)

def elsewhere(pair: Pair) -> field = given

def here(pair: Pair) -> field: pair.0

protocol Bare roles(P, Q, public V)(b: bool @all):
    guard @V b

relation Shown of Bare: b
")) = some [[.definition key% "here"], [.live key% "Bare" [key% "P", key% "Q"]],
    [.live key% "Bare" [key% "P", key% "Q", key% "V"]], [.decision key% "Bare"],
    [.heard key% "Bare", .live key% "Bare" [key% "V"]],
    [.definition key% "Shown"]] := by kernel_rfl

namespace Linear

open QuodTests.Cli.Linear

/-- Each line of this text is needed: the definitions, the four programs of the protocol and the
relation. -/
example : ∀ place ∈ List.range lines.length,
    ¬ Says linear.vocabulary (Units.records ++ Schemes.records)
      (file_characters% "../../../quod/QuodTests/Cli/Linear/linear.quod")
      (lines.eraseIdx place) := by
  each_member exact not_says_without (by kernel_rfl)

end Linear

namespace Forms

/-! ## Two sides that fail

Without the check of the code the statement would hold of any code where both sides end with a
fault. -/

/-- That code means what a text says of a subject, without the check of the code. -/
def SaysUnchecked (vocabulary : Vocabulary) (text : List Nat) (subject : Subject)
    (code : Resolved) : Prop :=
  ∃ file, parse text = .ok file ∧ (∀ each ∈ subjects file, subject ∈ each) ∧
    vocabulary.check = .ok () ∧ ∀ I : Interpretation vocabulary,
      ∀ naturals, naturals.length = code.signature.naturals →
        ∃ said, (Names.ofFile (I := I) records file).subject subject naturals = some said ∧
          said.parameters = parametersAt code naturals ∧
          said.result = code.signature.result.eval naturals [] [] ∧
          ∀ arguments : ElAll I.carrier (parametersAt code naturals),
            said.gives (encodeAll I.carrier _ arguments) =
              meaning I code naturals (encodeAll I.carrier _ arguments)

/-- The check of the code is all that it leaves out. -/
theorem says_iff {vocabulary : Vocabulary} {text : List Nat} {subject : Subject}
    {code : Resolved} :
    Says vocabulary records text [⟨subject, some code⟩] ↔
      SaysUnchecked vocabulary text subject code ∧ code.checked vocabulary = true := by
  constructor
  · intro held
    have ⟨I⟩ := interpreted held
    obtain ⟨file, parsed, named, checked, holds⟩ := held
    refine ⟨⟨file, parsed, fun each one => ?_, checked, fun I => ?_⟩, ?_⟩
    · obtain ⟨_, member, here⟩ := named each one
      obtain rfl := List.mem_singleton.mp member
      exact here
    · obtain ⟨_, is, _, rest⟩ := holds I _ (.head _)
      cases is
      exact rest
    · obtain ⟨_, is, passes, _⟩ := holds I _ (.head _)
      cases is
      exact passes
  · rintro ⟨⟨file, parsed, named, checked, holds⟩, passes⟩
    refine ⟨file, parsed, fun each one => ⟨_, .head _, named each one⟩, checked,
      fun I other member => ?_⟩
    obtain rfl := List.mem_singleton.mp member
    exact ⟨code, rfl, passes, holds I⟩

/-- A text in which a function of one parameter is applied to two values. -/
def misapplied : List Nat := characters% "module forms

use inverse 1

def second(x: field, y: field) -> field: field::inv(x, y)
"

/-- Code of two parameters whose value is at a place where nothing is. -/
def broken : Resolved := .mk
  { vocabulary := ⟨[⟨key% "field", true⟩], [], [], []⟩
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨0, [.primitive key% "field", .primitive key% "field"], .primitive key% "field",
      ⟨[], []⟩⟩
    body := .mk [] 7 } 0 [] [] [] []

/-- **The check of the code is needed.** What this text says of `second` fails at all arguments, and
so does this code. -/
example : SaysUnchecked Printed.forms.vocabulary misapplied (.definition key% "second") broken ∧
    ¬ Says Printed.forms.vocabulary records misapplied
      [⟨.definition key% "second", some broken⟩] := by
  refine ⟨?_, not_says_unchecked (.head _) (by kernel_rfl)⟩
  text_tree
  refine ⟨by kernel_decides, by kernel_rfl, fun _ => ?_⟩
  at_all_naturals
  said_of_the_subject
  exact ⟨by kernel_cases, by kernel_cases, fun _ => by kernel_cases⟩

/-- **Where what a text says ends with a fault the statement does not hold**, whatever the lines
are. The code in a line passes its check, so it ends with none. -/
example (lines : List Line) : ¬ Says Printed.forms.vocabulary records misapplied lines := by
  intro held
  obtain ⟨I⟩ := interpreted held
  obtain ⟨_, parsed, named, _, holds⟩ := held
  obtain ⟨tree, read, needs, fails, nothing⟩ : ∃ tree, parse misapplied = .ok tree ∧
      [Subject.definition key% "second"] ∈ subjects tree ∧
      (∀ values, ∃ said, (Names.ofFile (I := I) records tree).subject
          (.definition key% "second") [] = some said ∧
          said.parameters = [.primitive key% "field", .primitive key% "field"] ∧
          said.gives values = exit .fault) ∧
      ∀ first rest, (Names.ofFile (I := I) records tree).subject
        (.definition key% "second") (first :: rest) = none := by
    text_tree
    refine ⟨by kernel_decides, fun values => ?_, fun _ _ => by kernel_rfl⟩
    said_of_the_subject
    refine ⟨by kernel_rfl, ?_⟩
    rcases values with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> kernel_cases
  obtain rfl := Except.ok.inj (parsed.symm.trans read)
  obtain ⟨line, member, here⟩ := named _ needs
  have here := List.mem_singleton.mp here
  have holds := holds I line member
  obtain ⟨code, is, _, all⟩ := id holds
  obtain ⟨said, there, types, _⟩ := all (.replicate code.signature.naturals 0)
    (List.length_replicate ..)
  rw [here] at there
  cases many : code.signature.naturals with
  | zero =>
    rw [many] at there types
    obtain ⟨_, there', two, _⟩ := fails []
    obtain rfl := Option.some.inj (there.symm.trans there')
    obtain ⟨arguments⟩ := nonemptyAtAll I.inhabited _
      (show GroundTy.hasValueAll (parametersAt code []) = true from types ▸ two ▸ rfl)
    obtain ⟨_, there, safe⟩ := safe_of_says holds is (naturals := []) many.symm arguments
    obtain ⟨_, there', _, fault⟩ := fails (encodeAll I.carrier _ arguments)
    rw [here] at there
    obtain rfl := Option.some.inj (there.symm.trans there')
    rw [fault] at safe
    exact safe rfl
  | succ _ =>
    rw [many, List.replicate_succ, nothing] at there
    cases there

/-! ## A definition whose body is elsewhere

The text says nothing of it, and so nothing of what uses it. The reader accepts these texts. -/

/-- A definition that calls one whose body is elsewhere, and a protocol whose check does. -/
def called : List Nat := characters% "module forms

use arithmetic 1

def elsewhere(x: field) -> bool = given

def second(x: field, y: field) -> bool: elsewhere(y)

protocol Asks roles(P, public V)(x: field @all):
    guard @V elsewhere(x)
"

example : valueOf (fun _ => ()) (elaborateWith units called records) = some () := by kernel_rfl

/-- **Where a definition uses one whose body is elsewhere the statement does not hold.** -/
example (vocabulary : Vocabulary) (lines : List Line) :
    ¬ Says vocabulary records called lines :=
  not_says_nothing vocabulary lines (subject := .definition key% "second") <| by
    text_tree
    exact ⟨by kernel_decides, fun _ naturals => by cases naturals <;> kernel_rfl⟩

/-- **Where a protocol uses one the statement does not hold.** -/
example (vocabulary : Vocabulary) (lines : List Line) :
    ¬ Says vocabulary records called lines :=
  not_says_nothing vocabulary lines (subject := .decision key% "Asks") <| by
    text_tree
    exact ⟨by kernel_decides, fun _ naturals => by cases naturals <;> kernel_rfl⟩

/-! ## A type with no value

Where a parameter has a type with no value there are no arguments. The line says then that the code
passes its check and has the types of the text, and nothing of what it gives. `text_says` proves it
all the same, and `Says.withoutArguments` finds it at the number that it is asked at. -/

/-- A definition of a position in a sequence of no item. The reader accepts it. -/
def never : List Nat := characters% "module never

def never(at: index<0>) -> nat: 1
"

/-- A protocol whose claim has a sequence for each position below its natural, with so many items of
the type `index<0>`. The first has no item, so where the natural is one there is such a claim. Where
it is two there is none. The reader accepts it. -/
def hollow : List Nat := characters% "module hollow

use arithmetic 1

protocol Hollow<n: nat> roles(P, public V)(
        h: field @all, rows: [[index<0>; i] for i in 0..n] @all, x: field @P):
    a <- send x * h to V
    guard @V a == h
"

end Forms

namespace Never

printed_text (elaborateWith Forms.units Forms.never Forms.records)

theorem code_as_said : Says Printed.never.vocabulary Forms.records Forms.never
    [⟨.definition key% "never", Printed.never.linked⟩] := by
  text_says

example (number : Nat) : code_as_said.withoutArguments number = [.definition key% "never"] := by
  kernel_rfl

/-- **The statement holds of a text that says another number.** -/
example : Says Printed.never.vocabulary Forms.records (characters% "module never

def never(at: index<0>) -> nat: 2
") [⟨.definition key% "never", Printed.never.linked⟩] := by
  text_tree
  refine ⟨by kernel_decides, by kernel_rfl, fun _ => ?_⟩
  each_member (
    code_of_the_line
    refine ⟨by kernel_decides, ?_⟩
    at_all_naturals
    said_of_the_subject
    exact ⟨by kernel_cases, by kernel_cases, fun arguments => Fin.elim0 arguments.1⟩)

end Never

namespace Hollow

printed_text (elaborateWith Forms.units Forms.hollow Forms.records)

theorem code_as_said : Says Printed.hollow.vocabulary Forms.records Forms.hollow [
    ⟨.live key% "Hollow" [key% "P"],
      Printed.Hollow.linked.roleProgram? Printed.hollow.vocabulary (.live [0])⟩,
    ⟨.live key% "Hollow" [key% "P", key% "V"],
      Printed.Hollow.linked.roleProgram? Printed.hollow.vocabulary (.live [0, 1])⟩,
    ⟨.heard key% "Hollow", Printed.Hollow.linked.hearer? Printed.hollow.vocabulary⟩,
    ⟨.decision key% "Hollow",
      Printed.Hollow.linked.roleProgram? Printed.hollow.vocabulary .decide⟩] := by
  text_says

/-- **That each line has arguments at the naturals one does not say that it has at others.** Here no
line has at the naturals two. -/
example : code_as_said.withoutArguments 1 = [] ∧ code_as_said.withoutArguments 2 = [
    .live key% "Hollow" [key% "P"], .live key% "Hollow" [key% "P", key% "V"],
    .heard key% "Hollow", .decision key% "Hollow"] := by
  constructor <;> kernel_rfl

end Hollow

namespace Forms

/-! ## What `text_says` refuses

A statement with a premise, or with other code than the data has for the subject, says less than
that the code of the text means what the text says. Where a line fails, the message begins with the
subject. -/

/-- error: the goal is not that the code of a text means what the text says -/
#guard_msgs in
example : Says Printed.forms.vocabulary records shared [] ∨ True := by
  text_says

/-- error: `never` is given, and the statement is to assume nothing -/
#guard_msgs in
example (never : False) : Says Printed.forms.vocabulary records shared
    [⟨.definition key% "asked", Printed.asked.linked⟩,
      ⟨.definition key% "second", Printed.second.linked⟩] := by
  text_says

/-- error: at `second`: the code is some Printed.asked.linked, and in the data it is -/
#guard_msgs (substring := true) in
example : Says Printed.forms.vocabulary records shared
    [⟨.definition key% "asked", Printed.asked.linked⟩,
      ⟨.definition key% "second", Printed.asked.linked⟩] := by
  text_says

/-- error: this is not the vocabulary in the data of a text: asking -/
#guard_msgs in
example : Says asking records shared
    [⟨.definition key% "asked", Printed.asked.linked⟩,
      ⟨.definition key% "second", Printed.second.linked⟩] := by
  text_says

/-- error: at `second`: no line is of this -/
#guard_msgs in
example : Says Printed.forms.vocabulary records shared
    [⟨.definition key% "asked", Printed.asked.linked⟩] := by
  text_says

/-! These stand for the data of a text whose vocabulary lacks the operation that `asked` asks. -/

def Lacking.forms.vocabulary : Vocabulary := ⟨[⟨key% "field", true⟩], [], [], []⟩
def Lacking.asked.linked : Resolved := Printed.asked.linked
def Lacking.second.linked : Resolved := Printed.second.linked

/-- error: at `asked`: the code fails its check in the vocabulary -/
#guard_msgs in
example : Says Lacking.forms.vocabulary records shared
    [⟨.definition key% "asked", Lacking.asked.linked⟩,
      ⟨.definition key% "second", Lacking.second.linked⟩] := by
  text_says

/-- A text that says a sum where the text with each form says a product. -/
def sum : List Nat := characters% "module forms

use arithmetic 1

def updates(x: field, y: field) -> (field, field): (x + y, x)
"

/-- error: at `updates`: the two sides are -/
#guard_msgs (substring := true) in
example : Says Printed.forms.vocabulary records sum
    [⟨.definition key% "updates", Printed.updates.linked⟩] := by
  text_says

/-- error: at `second`: the text says nothing of this -/
#guard_msgs in
example : Says Printed.forms.vocabulary records (characters% "module forms

def elsewhere(x: field) -> field = given

def second(x: field, y: field) -> field: elsewhere(y)
") [⟨.definition key% "second", Printed.second.linked⟩] := by
  text_says

/-- Public verifiers that only hear have the line of that, which the goals of a scheme are of. -/
def bare : List Nat := characters% "module forms

protocol Bare roles(P, public V)(b: bool @(P, V)):
    guard @V b
"

/-- error: at what `V` does in `Bare`: these roles only hear, and the line is to be of that -/
#guard_msgs in
example : Says Printed.forms.vocabulary records bare [
    ⟨.live key% "Bare" [key% "P"],
      Printed.Bare.linked.roleProgram? Printed.forms.vocabulary (.live [0])⟩,
    ⟨.live key% "Bare" [key% "P", key% "V"],
      Printed.Bare.linked.roleProgram? Printed.forms.vocabulary (.live [0, 1])⟩,
    ⟨.decision key% "Bare",
      Printed.Bare.linked.roleProgram? Printed.forms.vocabulary .decide⟩,
    ⟨.live key% "Bare" [key% "V"],
      Printed.Bare.linked.roleProgram? Printed.forms.vocabulary (.live [1])⟩] := by
  text_says

/-! ## Lines of another theorem

After `using` stand theorems of some of the lines, each at any interpretation and over the tree of
the text. The tactic takes these lines from there. -/

/-- One line of the text. -/
theorem second_as_said (I : Interpretation Printed.forms.vocabulary) :
    ∀ line ∈ [⟨.definition key% "second", Printed.second.linked⟩],
      (Names.ofFile (I := I) records (tree_of% shared)).Says line := by
  each_member line_holds

example : Says Printed.forms.vocabulary records shared
    [⟨.definition key% "asked", Printed.asked.linked⟩,
      ⟨.definition key% "second", Printed.second.linked⟩] := by
  text_says using second_as_said

/-- Such a line is not proved again: here it is one that is not so. -/
example (I : Interpretation Printed.forms.vocabulary)
    (known : ∀ line ∈ [⟨.definition key% "second", Printed.asked.linked⟩],
      (Names.ofFile (I := I) records (tree_of% shared)).Says line) :
    ∀ line ∈ [⟨.definition key% "asked", Printed.asked.linked⟩,
        ⟨.definition key% "second", Printed.asked.linked⟩],
      (Names.ofFile (I := I) records (tree_of% shared)).Says line := by
  each_member line_holds using known

/-- error: `second` is proved, and it is no member of this list -/
#guard_msgs in
example : Says Printed.forms.vocabulary records shared
    [⟨.definition key% "asked", Printed.asked.linked⟩,
      ⟨.definition key% "second", (some Printed.second.linked).map id⟩] := by
  text_says using second_as_said

/-- error: second_as_said _ says something else of its members than is to be proved here -/
#guard_msgs in
example : Says Printed.forms.vocabulary records (characters% "module forms

def second(x: field, y: field) -> field: y
") [⟨.definition key% "second", Printed.second.linked⟩] := by
  text_says using second_as_said

end Forms

namespace Protocols

/-- error: at what is heard in `Answers`: there is no code -/
#guard_msgs in
example : Says Printed.protocols.vocabulary Forms.records (shared ++ answers) [
    ⟨.definition key% "near", Printed.near.linked⟩,
    ⟨.heard key% "Answers", Printed.Answers.linked.hearer? Printed.protocols.vocabulary⟩,
    ⟨.live key% "Answers" [key% "P"],
      Printed.Answers.linked.roleProgram? Printed.protocols.vocabulary (.live [0])⟩,
    ⟨.live key% "Answers" [key% "P", key% "V"],
      Printed.Answers.linked.roleProgram? Printed.protocols.vocabulary (.live [0, 1])⟩,
    ⟨.decision key% "Answers",
      Printed.Answers.linked.roleProgram? Printed.protocols.vocabulary .decide⟩] := by
  text_says

end Protocols

/-! ## What the statement does not say -/

namespace Forms

/-- **It does not say that the reader accepts the text**, nor does it compare the list after `asks`,
the word `mut`, or which role makes a check. The reader refuses this text: `asked` asks `hash` and
not `toss`, `z` is no name that can be updated, and `P` makes no decision. -/
def loose : List Nat := characters% "module forms

use asking 1

def asked(x: field) -> field asks (toss):
    z = x
    z := x
    y <- ask hash<field>(z)
    return y

protocol Bare roles(P, public V)(b: bool @(P, V)):
    guard @P b
"

example : valueOf (fun _ => ()) (elaborateWith units loose records) = none ∧
    Says Printed.forms.vocabulary records loose [
      ⟨.definition key% "asked", Printed.asked.linked⟩,
      ⟨.live key% "Bare" [key% "P"],
        Printed.Bare.linked.roleProgram? Printed.forms.vocabulary (.live [0])⟩,
      ⟨.live key% "Bare" [key% "P", key% "V"],
        Printed.Bare.linked.roleProgram? Printed.forms.vocabulary (.live [0, 1])⟩,
      ⟨.heard key% "Bare", Printed.Bare.linked.hearer? Printed.forms.vocabulary⟩,
      ⟨.decision key% "Bare",
        Printed.Bare.linked.roleProgram? Printed.forms.vocabulary .decide⟩] :=
  ⟨by kernel_rfl, by lines_hold⟩

end Forms

end DemonstrandumTests.Text
