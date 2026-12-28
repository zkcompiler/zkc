module

public import Demonstrandum.Semantics.Function
public import Demonstrandum.Semantics.Spec.Exits
public import Demonstrandum.Text.Meaning
public import DemonstrandumTests.Support.Unwritten
public import QuodTests.Support.SourceText

/-!
# Passages of a text, and what is changed in them

Where the code means something else than the text says, the line of the code does not hold. It is
seen at one interpretation, in which the values of the field and of the group are naturals and the
question number `n` is answered with `n`: there the text and the code are run at some arguments
(`compared`, `not_as_said`).

A passage is a part of a text with trials and with changes. The text as it is and the code do not
differ in a trial (`Passage.isHeld`), and at each change they differ in one (`Passage.IsFound`). So
the code is wrong for the changed text. And if the meaning took the one form for the other, the line
of the text as it is would not hold. A change shows this of the form that it changes only where the
changed text says something. So none counts as found in a trial where that text says nothing of the
subject, or where its run ends with a fault (`tells`).

What a decision returns is seen where it accepts. So the decision of each protocol accepts in a
trial (`isTried`).
-/

namespace DemonstrandumTests.Text

open Quod.Datum Quod.Frontend Demonstrandum Demonstrandum.Text
open OracleSpec OracleComp

@[expose] public section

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

/-- The numbers in the items of an array. -/
def numbersIn : Array Numbered → List Nat
  | ⟨items⟩ => numbersOf items
termination_by structural items => items

/-- The numbers in values, one after the other. -/
def numbersOf : List Numbered → List Nat
  | [] => []
  | first :: rest => numbers first ++ numbersOf rest
termination_by structural items => items

end

mutual

/-- A value of a type that is made of this number. -/
def valued (number : Nat) : GroundTy → Numbered
  | .bool => .bool (number % 2 = 1)
  | .nat => .nat number
  | .bounded bound => .nat (number % bound)
  | .bytes => .bytes ⟨#[.ofNat number]⟩
  | .primitive key => .primitive key number
  | .sequence _ types => .sequence (.ofFn fun place => valued (number + place.val) (types place))
  | .tuple items => .tuple (valuedAll number items)
  | .variant cases => .inject 0 ((valuedAll number cases).headD (.tuple []))
  | .handle kind naturals types => .handle kind naturals types number
termination_by structural type => type

/-- A value of each of these types, made of this number. -/
def valuedAll (number : Nat) : List GroundTy → List Numbered
  | [] => []
  | first :: rest => valued number first :: valuedAll number rest
termination_by structural types => types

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

/-- What an operation is of, as numbers. -/
def namesOf : OperationKey → List Nat
  | .declared name => [name.code]
  | .ofKind kind use =>
    [kind.code, match use with | .send => 0 | .receive => 1 | .query => 2]

/-- The question number `n` is answered with `n`. The state has the numbers of each question. -/
def answers : QueryImpl (operations (counting checked functions))
    (StateT (List (List Nat)) Option) :=
  ⟨fun operation log =>
    let asked := namesOf operation.declaration.key ++ operation.naturals ++
      numbersOf (encodeAll _ _ operation.arguments)
    (decode _ operation.reply (valued (log.length + 1) operation.reply)).map (·, asked :: log)⟩

/-- What is seen of a run: the numbers in its value or how it ends without one, and the
questions. -/
def seen (process : Process (counting checked functions) Numbered) :
    Option ((Ending ⊕ List Nat) × List (List Nat)) :=
  match (simulateQ (withExits (answers checked functions)) process).run [] with
  | some (.ok value, log) => some (.inr (numbers value), log)
  | some (.error ending, log) => some (.inl ending, log)
  | none => none

/-- What is seen of the code at these naturals and arguments, where the code takes so many naturals
and there are values of the types of its parameters that are these. -/
def seenOf (code : Resolved) (naturals : List Nat) (arguments : List Numbered) :
    Option ((Ending ⊕ List Nat) × List (List Nat)) := do
  guard (naturals.length = code.signature.naturals)
  let typed ← decodeAll (fun _ => Nat) (parametersAt code naturals) arguments
  seen checked functions (meaning (counting checked functions) code naturals
    (encodeAll (fun _ => Nat) _ typed))

/-- What is found where a text and the code of a subject are compared at naturals and arguments. -/
inductive Compared where
  /-- The text says nothing of the subject. -/
  | nothing
  /-- The types that it says are others than those of the code. -/
  | types
  /-- What is seen of the run that the text says and of the run of the code. -/
  | runs (said made : Option ((Ending ⊕ List Nat) × List (List Nat)))

/-- The two compared, where the code takes so many naturals and there are values of the types of its
parameters that are these. -/
def compared (records : List UnitRecord) (text : List Nat) (line : Line) (naturals : List Nat)
    (arguments : List Numbered) : Option Compared :=
  match parse text, line.code with
  | .ok file, some made =>
    if naturals.length = made.signature.naturals then
      match (Names.ofFile (I := counting checked functions) records file).subject line.subject
          naturals with
      | none => some .nothing
      | some said =>
        if said.parameters = parametersAt made naturals ∧
            said.result = made.signature.result.eval naturals [] [] then
          (decodeAll (fun _ => Nat) (parametersAt made naturals) arguments).map fun typed =>
            let values := encodeAll (fun _ => Nat) _ typed
            .runs (seen checked functions (said.gives values))
              (seen checked functions (meaning _ made naturals values))
        else some .types
    else none
  | _, _ => none

/-- Whether the code and the text differ: the text says nothing of the subject, its types are
others, or something else is seen of its run. -/
def Compared.differ : Compared → Bool
  | .nothing | .types => true
  | .runs said made => said != made

/-- Whether the text says something of the subject: other types, or a run that is seen and does not
end with a fault. -/
def Compared.tells : Compared → Bool
  | .nothing | .runs none _ | .runs (some (.inl .fault, _)) _ => false
  | .types | .runs _ _ => true

/-- **Where the two differ the line does not hold.** -/
theorem not_as_said {records : List UnitRecord} {text : List Nat} {line : Line}
    {naturals : List Nat} {arguments : List Numbered}
    (found : (compared checked functions records text line naturals arguments).any
      Compared.differ = true) :
    ∃ file, parse text = .ok file ∧
      ¬ (Names.ofFile (I := counting checked functions) records file).Says line := by
  unfold compared at found
  split at found
  case h_2 => exact absurd found Bool.false_ne_true
  next file made parsed is =>
  refine ⟨file, parsed, fun ⟨_, is', _, holds⟩ => ?_⟩
  obtain rfl := Option.some.inj (is.symm.trans is')
  split at found
  case isFalse => exact absurd found Bool.false_ne_true
  next many =>
  obtain ⟨said, there, parameters, result, same⟩ := holds naturals many
  simp only [there, parameters, result, and_self, ↓reduceIte] at found
  obtain ⟨_, is, found⟩ := (Option.any_eq_true _ _).mp found
  obtain ⟨typed, _, rfl⟩ := Option.map_eq_some_iff.mp is
  exact bne_iff_ne.mp found (congrArg (seen checked functions) (same typed))

/-- Where a text tells something in a comparison, it says something of the subject. -/
theorem said_of_tells {records : List UnitRecord} {text : List Nat} {line : Line}
    {naturals : List Nat} {arguments : List Numbered}
    (found : (compared checked functions records text line naturals arguments).any
      Compared.tells = true) :
    ∃ file, parse text = .ok file ∧ ((Names.ofFile (I := counting checked functions) records
      file).subject line.subject naturals).isSome := by
  unfold compared at found
  split at found
  case h_2 => exact absurd found Bool.false_ne_true
  next file made parsed is =>
  refine ⟨file, parsed, ?_⟩
  split at found
  case isFalse => exact absurd found Bool.false_ne_true
  split at found
  case h_1 => exact absurd found Bool.false_ne_true
  next said there => exact there ▸ rfl

/-- So no list that has the line says the code of the text. -/
theorem not_says {records : List UnitRecord} {text : List Nat} {lines : List Line} {line : Line}
    {naturals : List Nat} {arguments : List Numbered} (member : line ∈ lines)
    (found : (compared checked functions records text line naturals arguments).any
      Compared.differ = true) :
    ¬ Says vocabulary records text lines := fun ⟨_, parsed, _, _, held⟩ =>
  let ⟨_, same, fails⟩ := not_as_said checked functions found
  fails (Except.ok.inj (parsed.symm.trans same) ▸ held _ line member)

end Run

/-! ## Passages -/

/-- Naturals and arguments at which the code of a subject and what a text says of it are run. -/
structure Trial where
  subject : Subject
  naturals : List Nat := []
  arguments : List Numbered

/-- A passage of a text, with those that it uses, and what is changed in it. -/
structure Passage where
  text : List Nat
  trials : List Trial
  /-- A piece of the text, and what stands in its place. -/
  changes : List (List Nat × List Nat)

/-- What stands in the place of a piece of a text. -/
macro "change% " old:str new:str : term => `((characters% $old, characters% $new))

/-- A text with another piece in the place of the first one that is the same as this. -/
def changed (old new : List Nat) : List Nat → List Nat
  | [] => []
  | first :: rest =>
    if old.isPrefixOf (first :: rest) then new ++ (first :: rest).drop old.length
    else first :: changed old new rest

/-- The text of a passage with a change. -/
def Passage.at (passage : Passage) (change : List Nat × List Nat) : List Nat :=
  changed change.1 change.2 passage.text

section Held

variable {vocabulary : Vocabulary} (checked : vocabulary.check = .ok ())
  (functions : FunctionMeanings (fun _ => Nat) vocabulary.functions)
  (records : List UnitRecord) (lines : List Line)

/-- What is found in a trial where a text is compared with the line of the subject. -/
def Trial.compared (trial : Trial) (text : List Nat) : Option Compared := do
  let line ← lines.find? (·.subject = trial.subject)
  Text.compared checked functions records text line trial.naturals trial.arguments

/-- Whether the run of the code is seen in a trial, and the run of the text is the same. -/
def Trial.isHeld (trial : Trial) (text : List Nat) : Bool :=
  match trial.compared checked functions records lines text with
  | some (.runs said (some made)) => said == some made
  | _ => false

/-- Whether a trial finds that a text says something else than the code. -/
def Trial.finds (trial : Trial) (text : List Nat) : Bool :=
  (trial.compared checked functions records lines text).any fun found =>
    found.tells && found.differ

/-- Whether the run that a text says ends with a value in a trial. -/
def Trial.hasValue (trial : Trial) (text : List Nat) : Bool :=
  match trial.compared checked functions records lines text with
  | some (.runs (some (.inr _, _)) _) => true
  | _ => false

/-- Whether the subject of a line has a value in a trial of one of the passages. -/
def isTried (passages : List Passage) (line : Line) : Bool :=
  passages.any fun passage => passage.trials.any fun trial =>
    trial.subject = line.subject && trial.hasValue checked functions records lines passage.text

/-- Whether the text of a passage and the code are the same in each of its trials. -/
def Passage.isHeld (passage : Passage) : Bool :=
  passage.trials.all (·.isHeld checked functions records lines passage.text)

/-- Whether a trial finds that the text with a change says something else. -/
def Passage.finds (passage : Passage) (change : List Nat × List Nat) : Bool :=
  passage.trials.any (·.finds checked functions records lines (passage.at change))

/-- **A change is found**: at one interpretation the changed text says something of the subject of a
trial, and the line of the subject does not hold of it. -/
def Passage.IsFound (passage : Passage) (change : List Nat × List Nat) : Prop :=
  ∃ trial ∈ passage.trials, ∃ line ∈ lines, line.subject = trial.subject ∧
    ∃ file, parse (passage.at change) = .ok file ∧
      let names := Names.ofFile (I := counting checked functions) records file
      (names.subject line.subject trial.naturals).isSome ∧ ¬ names.Says line

/-- It is where a trial finds it. -/
theorem Passage.isFound {passage : Passage} {change : List Nat × List Nat}
    (found : passage.finds checked functions records lines change = true) :
    passage.IsFound checked functions records lines change := by
  obtain ⟨trial, one, found⟩ := List.any_eq_true.mp found
  obtain ⟨found', is, both⟩ := (Option.any_eq_true _ _).mp found
  obtain ⟨line, there, is⟩ := Option.bind_eq_some_iff.mp is
  obtain ⟨tells, differ⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨file, parsed, said⟩ :=
    said_of_tells checked functions ((Option.any_eq_true _ _).mpr ⟨found', is, tells⟩)
  obtain ⟨file', parsed', fails⟩ :=
    not_as_said checked functions ((Option.any_eq_true _ _).mpr ⟨found', is, differ⟩)
  obtain rfl := Except.ok.inj (parsed.symm.trans parsed')
  exact ⟨trial, one, line, List.mem_of_find?_eq_some there, by simpa using List.find?_some there,
    file, parsed, said, fails⟩

end Held

end

end DemonstrandumTests.Text
