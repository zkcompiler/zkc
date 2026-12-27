module

public import QuodTests.Frontend.Schemes
public import QuodTests.Frontend.Units
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of the kinds of oracle message that a text declares

What a line with `kind` gives is compared with a declaration that is written by hand, and the
vocabulary of the text with what its units declare. The kinds of the tests of schemes, which their
vocabulary gives there, are declared here by the text itself, and the scheme is the same. Then each
rule on the lines has a text that breaks it. At the end stands what holds of every kind of an
accepted text, beside a kind of which it does not hold.
-/

namespace QuodTests.Frontend.Kinds

open Quod.Datum Quod.Frontend Units

/-- The reading of a text that uses the field and the group, with these lines after. -/
def after (lines : List Nat) : Except Refusal Module :=
  reading ((characters% "module m
use arithmetic 1
use group 2
") ++ lines)

/-! ## What a line gives -/

/-- Four naturals, read one by one. -/
def entries : KindDecl :=
  ⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
    Core.sequenceItem.key, ⟨[.literal 4], [.nat]⟩⟩

/-- As many rows of the field as a power of two, read row by row. -/
def rows : KindDecl :=
  let row := .sequence field (.parameter 1)
  let many := Size.two (.parameter 0)
  ⟨key% "rows", ⟨2, []⟩, .sequence row many, .bounded many, row, Core.sequenceItem.key,
    ⟨[many], [row]⟩⟩

/-- A number of the field, which is asked at an element of the group and answers the multiple. A
function of a unit reads it. -/
def scaled : KindDecl :=
  ⟨key% "scaled", ⟨0, []⟩, field, group, group, key% "group.scale", ⟨[], []⟩⟩

/-- A line for each. -/
abbrev lines : List Nat := characters% "
kind scaled = group::scale
kind entries = sequence::item<4, nat>
kind rows<k: nat, width: nat> = sequence::item<2 ^ k, [field; width]>
"

-- The kinds of a text stand in its order.
example : valueOf (·.kinds) (after lines) = some [scaled, entries, rows] := by kernel_rfl

-- In the vocabulary they stand in the order of their keys, beside what the units declare.
example : valueOf (·.vocabulary) (after lines) =
    some { whole with kinds := [rows, scaled, entries] } := by kernel_rfl

/-- A unit that declares a kind. -/
def tables : UnitData :=
  let declared : Vocabulary := ⟨[], [], [], [Schemes.kind key% "table"]⟩
  ⟨⟨key% "tables", 1⟩, declared, declared⟩

-- A kind of a unit is none of the text's.
example : valueOf (fun made => (made.kinds, made.vocabulary.kinds)) (elaborateWith [tables]
    (characters% "module m
use tables 1
kind roots = sequence::item<4, nat>
")) = some ([Schemes.kind key% "roots"],
      [Schemes.kind key% "roots", Schemes.kind key% "table"]) := by kernel_rfl

/-- The kinds of the tests of schemes, declared by the text. -/
example : valueOf (fun made => (made.kinds, made.vocabulary))
    (elaborateWith [] ((characters% "module m") ++ Schemes.declaredKinds)) =
      some (Schemes.vocabulary.kinds, Schemes.vocabulary) := by kernel_rfl

-- With them a scheme is what it is where a unit declares them.
example : valueOf (·.schemes.map fun made => (made.stages.map (·.source), made.choices))
      (elaborateWith [] ((characters% "module m") ++ Schemes.declaredKinds ++ Schemes.head ++
        Schemes.full) Schemes.records) =
    valueOf (·.schemes.map fun made => (made.stages.map (·.source), made.choices))
      (elaborate Schemes.vocabulary ((characters% "module m\n") ++ Schemes.head ++ Schemes.full)
        Schemes.records) := by kernel_rfl

/-- A protocol and a definition with the kinds, at static arguments. -/
abbrev used : List Nat := characters% "
def same<k: nat>(first: Oracle<rows<k, 2>>, second: Oracle<rows<k, 2>>) -> bool: true

protocol Rows<k: nat> roles(P, public V)(claim: [field; 2] @(P, V), x: [[field; 2]; 2 ^ k] @P):
    sent <- send x to V as oracle rows<k, 2>
    at <- draw index<2 ^ k> from V to P
    guard @V same<k>(sent, sent)
    guard @V:
        read <- ask rows::query<k, 2>(sent, at)
        return read == claim
"

-- A declaration has the kinds that it mentions, as it has the declarations of the units.
example : valueOf (fun made => (made.definitions.map fun one => one.code.map (·.vocabulary.kinds),
      made.protocols.map (·.code.vocabulary.kinds))) (after (lines ++ used)) =
    some ([some [rows]], [[rows]]) := by kernel_rfl

/-! ## Lines that are refused -/

/-- Whether a text that uses the field and the group is refused with these lines where the mark
stands. -/
def refused (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refusedIn reading stage rule ((characters% "use arithmetic 1
use group 2
") ++ marked)

-- A name stands for one thing: no kind has the name of another one, of the text or of a unit, and
-- no declaration and no static natural after it has the name of a kind.
example : refused .name .used (characters% "kind entries = sequence::item<4, nat>
kind ¶entries = sequence::item<4, nat>") := by kernel_rfl

example : refusedIn (elaborateWith [tables]) .name .used (characters% "use tables 1
kind ¶table = sequence::item<4, nat>") := by kernel_rfl

example : refused .name .used (characters% "kind ¶field = sequence::item<4, nat>") := by kernel_rfl

example : refused .name .used (characters% "kind entries = sequence::item<4, nat>
type ¶entries = bool") := by kernel_rfl

example : refused .name .used (characters% "kind entries = sequence::item<4, nat>
def f<¶entries: nat>() -> bool: true") := by kernel_rfl

example : refused .name .used
    (characters% "kind rows<¶rows: nat> = sequence::item<rows, nat>") := by kernel_rfl

example : refused .tree .newName
    (characters% "kind ¶a::b = sequence::item<4, nat>") := by kernel_rfl

example : refused .tree .twice
    (characters% "kind rows<k: nat, ¶k: nat> = sequence::item<k, nat>") := by kernel_rfl

-- The reader is a function of the language or of a unit in use, and no other name.
example : refused .name (.unknown .function) (characters% "kind entries = ¶read") := by kernel_rfl

example : refusedIn (elaborateWith units) .name (.unknown .function)
    (characters% "kind scaled = ¶group::scale") := by kernel_rfl

example : refused .type .reader (characters% "kind entries = ¶4") := by kernel_rfl

example : refused .type .reader (characters% "kind entries = ¶group::scale(1, 2)") := by kernel_rfl

-- It takes two values: a message, and what it is asked at.
example : refused .type .reader (characters% "kind entries = ¶bool::not") := by kernel_rfl

example : refused .type .reader (characters% "kind entries = ¶sequence::update<4, nat>") := by
  kernel_rfl

-- Its static arguments are written, and each static natural of the kind makes a difference to them.
example : refused .type (.statics 2) (characters% "kind entries = ¶sequence::item<4>") := by
  kernel_rfl

example : refused .type (.statics 0) (characters% "kind entries = ¶group::scale<4>") := by
  kernel_rfl

example : refused .name (.unknown .natural)
    (characters% "kind entries = sequence::item<¶k, nat>") := by kernel_rfl

example : refused .type .constant
    (characters% "kind rows<k: nat, ¶n: nat> = sequence::item<k + 0 * n, nat>") := by kernel_rfl

/-- A unit with a function whose static natural stands in none of its types. -/
def powers : UnitData :=
  single key% "powers" ⟨key% "nat.power", ⟨1, []⟩, [.nat, .nat], .nat, false, false⟩

-- So the types of a kind need not have its static natural, where the reader is given it.
example : valueOf (·.kinds.map fun kind => (kind.payload, kind.index, kind.answer, kind.readArgs))
    (elaborateWith [powers] (characters% "module m
use powers 1
kind raised<k: nat> = nat::power<k>
")) = some [(.nat, .nat, .nat, ⟨[.parameter 0], []⟩)] := by kernel_rfl

example : refusedIn (elaborateWith [powers]) .type .constant (characters% "use powers 1
kind raised<¶k: nat> = nat::power<4>") := by kernel_rfl

-- The types that the text names stand after the kinds, so a line does not have them.
example : refused .name (.unknown .type) (characters% "kind rows = sequence::item<4, ¶Row>
type Row = [field; 2]") := by kernel_rfl

-- The type of an answer has a value whatever the static naturals are.
example : refused .code (.check (.type "answer"))
    (characters% "kind rows<n: nat> = ¶sequence::item<4, index<n>>") := by kernel_rfl

-- A message holds no oracle message, and its reader has a value at each question.
example : refused .code (.check (.type "kind")) (characters% "kind entries = sequence::item<4, nat>
kind deep = ¶sequence::item<4, Oracle<entries>>") := by kernel_rfl

example : refused .code (.check (.type "read")) (characters% "use guarded 1
kind less = ¶field::less") := by kernel_rfl

/-- A unit with a function that nothing implements. -/
def stated : UnitData :=
  single key% "stated" ⟨key% "field.sum", ⟨0, []⟩, [field, field], field, false, true⟩

example : refusedIn (elaborateWith [stated]) .code (.check (.type "read"))
    (characters% "use stated 1
kind sums = ¶field::sum") := by kernel_rfl

-- The lines stand after those with `use` and before every declaration, and a kind has no `pub`.
example : refused .tree .declaration (characters% "type T = bool
¶kind entries = sequence::item<4, nat>") := by kernel_rfl

example : refused .tree .declaration (characters% "kind entries = sequence::item<4, nat>
¶use guarded 1") := by kernel_rfl

example : refused .tree .declaration
    (characters% "pub ¶kind entries = sequence::item<4, nat>") := by kernel_rfl

example : refused .tree (.expected (.symbol key% "=")) (characters% "kind entries¶:") := by
  kernel_rfl

example : refused .tree (.expected .newline)
    (characters% "kind entries = sequence::item<4, nat> ¶of") := by kernel_rfl

-- `kind` has its meaning at the start of these lines, and is a name elsewhere.
example : valueOf (·.kinds.map (·.key))
    (after (characters% "kind kind = sequence::item<4, nat>
def f(x: Oracle<kind>) -> bool: true")) = some [key% "kind"] := by kernel_rfl

/-! ## What holds of the kinds of every accepted text -/

/-- `kinds_of_elaborateWith` and `vocabulary_of_elaborateWith` read at one kind of a text: a line
says it, and its reader is a function in scope that takes and gives what the kind says. -/
theorem read_of_accepted {units : List UnitData} {text : List Nat} {records : List UnitRecord}
    {made : Module} (accepted : elaborateWith units text records = .ok made) {kind : KindDecl}
    (member : kind ∈ made.kinds) :
    ∃ file, parse text = .ok file ∧ (∃ line ∈ file.kinds, line.Says kind) ∧
      made.vocabulary.reads kind = true := by
  obtain ⟨file, tree, -, each⟩ := kinds_of_elaborateWith accepted
  obtain ⟨said, found⟩ := each kind member
  exact ⟨file, tree, said, Vocabulary.reads_of_check (vocabulary_of_elaborateWith accepted) found⟩

/-- At the kinds of the lines: each is one of the text, so the vocabulary reads it. -/
example : ∃ vocabulary : Vocabulary, ∀ kind ∈ [scaled, entries, rows],
    vocabulary.reads kind = true := by
  obtain ⟨made, accepted, kinds⟩ := exists_of_valueOf (result := after lines) (read := (·.kinds))
    (value := [scaled, entries, rows]) (by kernel_rfl)
  exact ⟨made.vocabulary, fun kind member =>
    (read_of_accepted accepted (kinds ▸ member)).choose_spec.2.2⟩

/-- A kind with another answer than its reader gives, or read by a function of another message, is
none of an accepted text, whatever the text declares. -/
example : whole.reads entries = true ∧ whole.reads { entries with answer := .bool } = false ∧
    whole.reads { entries with read := key% "group.scale" } = false := by decide +kernel

/-- The function that a line names as the reader. -/
def readerOf (line : KindItem) : Option Key :=
  match line.reader with
  | .use name _ _ => some name.key
  | _ => none

/-- The kinds are those of the lines: a text with one line has one kind, which has the name of the
line and is read by the function that the line names. -/
example {made : Module}
    (accepted : after (characters% "kind entries = sequence::item<4, nat>") = .ok made) :
    made.kinds.map (fun kind => (kind.key, kind.read)) =
      [(key% "entries", Core.sequenceItem.key)] := by
  obtain ⟨file, tree, names, each⟩ := kinds_of_elaborateWith accepted
  obtain ⟨read, there, lines⟩ := exists_of_valueOf
    (result := parse ((characters% "module m
use arithmetic 1
use group 2
") ++ characters% "kind entries = sequence::item<4, nat>"))
    (read := (·.kinds.map fun line => (line.name.key, readerOf line)))
    (value := [(key% "entries", some Core.sequenceItem.key)]) (by kernel_rfl)
  cases there.symm.trans tree
  obtain ⟨line, only, reads⟩ := List.map_eq_singleton_iff.mp lines
  rw [only] at names each
  obtain ⟨kind, alone, -⟩ := List.map_eq_singleton_iff.mp names
  obtain ⟨⟨_, member, says⟩, -⟩ := each kind (alone ▸ List.mem_singleton_self kind)
  cases List.mem_singleton.mp member
  obtain ⟨name, statics, reader, same⟩ := says.read
  rw [readerOf, reader] at reads
  obtain ⟨key, function⟩ := Prod.mk.inj reads
  rw [alone, List.map_singleton, says.key, same, key, Option.some.inj function]

/-- `vocabulary_of_elaborate` read at one function: the kinds that a text declares change nothing of
what the given vocabulary has under its key. -/
example {vocabulary : Vocabulary} {text : List Nat} {made : Module}
    (accepted : elaborate vocabulary text = .ok made) (key : Key) :
    made.vocabulary.function? key = vocabulary.function? key := by
  obtain ⟨kinds, -, same⟩ := vocabulary_of_elaborate accepted
  rw [same]
  rfl

/-- At a text of one kind, which the given vocabulary does not have. -/
example : valueOf (·.vocabulary) (elaborate whole (characters% "module m
kind entries = sequence::item<4, nat>")) = some { whole with kinds := [entries] } := by kernel_rfl

end QuodTests.Frontend.Kinds
