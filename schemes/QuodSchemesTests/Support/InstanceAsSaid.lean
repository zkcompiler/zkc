module

public import Demonstrandum.Semantics.Over
public import Demonstrandum.Text.Meaning
public import QuodSchemes.Record
import Demonstrandum.Semantics.Over.Meaning

/-!
# The instance of a record, and what the text of the record says

A record makes its instance and its prover at a catalogue (`Quod.Datum.Scheme.made`). Where the code
of the text means what the text says (`Demonstrandum.Text.Says`), the two are made of programs that
do so (`MadeAsSaid.of_says`). It is one theorem for every text and every record, and at whatever a
catalogue means by the choices. So a scheme that is published from its record is tied to its text by
the theorem of the text, with nothing else said of its programs.

A text does not say which function an operator stands for: the record of a unit does. The records
here are those that the catalogue has of the units of the instance. So a text that writes an
operator of a unit says nothing of an instance with another version of that unit.

That is said of the programs and of the relation of the record. Of its choices, the numbers in its
bounds and its goals it is not said here that they are those of the text: the test of the data of
the text compares them. What a deployment makes of the programs stands in no text. A record with a
setup makes no instance over the line, and of the keys that a setup gives nothing is said either.
-/

namespace QuodSchemesTests.Support.InstanceAsSaid

open Demonstrandum hiding parametersAt
open Demonstrandum.Text Quod.Datum Quod.Frontend

@[expose] public section

/-- **What a text says of code at an interpretation of a larger vocabulary.** The text is read at
its own vocabulary, whose functions have the meanings that the interpretation gives them. The code
in each line means what the text says of its subject, where each operation that the text asks is the
same one of the larger vocabulary (`Demonstrandum.Process.widen`). -/
def SaysAt {wide : Vocabulary} (I : Interpretation wide) (small : Vocabulary)
    (records : List UnitRecord) (characters : List Nat) (lines : List Line) : Prop :=
  ∃ file, parse characters = .ok file ∧ ∃ (held : wide.holds small = true)
    (checked : small.check = .ok ()) (functions : FunctionMeanings I.carrier small.functions),
      I.Has small.functions functions ∧
        ∀ line ∈ lines, ∃ code, line.code = some code ∧ code.checked small = true ∧
          ∀ naturals, naturals.length = code.signature.naturals →
            ∃ said, (Names.ofFile (I := I.over small checked functions) records file).subject
                line.subject naturals = some said ∧
              said.parameters = parametersAt code naturals ∧
              said.result = code.signature.result.eval naturals [] [] ∧
              ∀ arguments : ElAll I.carrier (parametersAt code naturals),
                Process.widen held (said.gives (encodeAll I.carrier _ arguments)) =
                  meaning I code naturals (encodeAll I.carrier _ arguments)

/-- The code that lines give a subject; none where no line is of it. -/
def codeOf (lines : List Line) (subject : Subject) : Option (Option Resolved) :=
  (lines.find? (·.subject = subject)).map (·.code)

/-- What a text names where it declares a scheme. -/
structure SchemeNames where
  protocol : Key
  /-- The roles of the protocol beside its public verifiers. -/
  speakers : List Key
  relation : Key

/-- What a text names in the scheme that it declares under this name: nothing where it declares no
such scheme, or one of a protocol that it does not declare. Nor is there anything where two
declarations of the text have one name, which the reader refuses. So the protocol and the relation
that are named here are those that the text says something of. -/
def schemeNames? (file : File) (scheme : Key) : Option SchemeNames := do
  guard (file.items.map (·.name.key)).Nodup
  let stated ← file.items.findSome? fun
    | .scheme found => if found.name.key = scheme then some found else none
    | _ => none
  let played ← file.items.findSome? fun
    | .protocol found => if found.name.key = stated.protocol.key then some found else none
    | _ => none
  return ⟨played.name.key, (played.roles.filter (!·.isPublic)).map (·.name.key),
    stated.relation.key⟩

/-- The records that a catalogue has of the units that are chosen. -/
def recordsOf (catalogue : Catalogue) (choices : DeploymentChoices) : List UnitRecord :=
  catalogue.records.filter fun record => choices.all.any (·.unit = record.name)

/-- **An instance and its prover are made of programs that mean what a text says of a scheme.** The
record makes the two at the naturals of the instance: the verifier of what the public verifiers hear
and of the decision, and the prover of the decision and of what the other roles do together
(`Quod.Datum.Scheme.programs_of_made`). The text declares a scheme of this name. At what the
catalogue means by the choices of the instance, each of the three programs means what the text says
of the protocol of that scheme, and the relation of the record what the text says of the relation of
that scheme. The operators of the text are those of the units of the instance. -/
def MadeAsSaid (small : Vocabulary) (characters : List Nat) (scheme : Key) (text : Scheme)
    (catalogue : Catalogue) (provers : Provers) (whole : Instance) (prover : Resolved) : Prop :=
  text.made whole.naturals catalogue provers = some (whole, prover) ∧
    ∃ (names : SchemeNames) (v : Vocabulary) (a : Assembly v),
      (parse characters).toOption.bind (schemeNames? · scheme) = some names ∧
        catalogue.assembly whole.deployment.choices whole.deployment.capacity = some ⟨v, a⟩ ∧
          SaysAt a.model.interpretation small
            (recordsOf catalogue whole.deployment.choices) characters [
              ⟨.heard names.protocol, text.hearer⟩, ⟨.decision names.protocol, text.decision⟩,
              ⟨.live names.protocol names.speakers, text.speaker⟩,
              ⟨.definition names.relation, text.relation⟩]

/-- The operators that the units of a text give it where these are the records. -/
def operators? (records : List UnitRecord) (characters : List Nat) :
    Option (List (Operator × Key)) :=
  (parse characters).toOption.map fun file => file.uses.flatMap (operatorsOf records)

end

public section

variable {small : Vocabulary} {records : List UnitRecord} {characters : List Nat}
  {lines : List Line}

/-- The code that lines give a subject stands in a line. -/
theorem mem_of_codeOf {subject : Subject} {code : Option Resolved}
    (listed : codeOf lines subject = some code) : ⟨subject, code⟩ ∈ lines := by
  obtain ⟨line, found, rfl⟩ := Option.map_eq_some_iff.mp listed
  obtain rfl : line.subject = subject := by simpa using List.find?_some found
  exact List.mem_of_find?_eq_some found

/-- **Of the records of units a text takes the operators of the units that it uses**, and nothing
else: beside records that give the same ones it says the same. -/
theorem says_of_operators (meant : Says small records characters lines) {others : List UnitRecord}
    (same : operators? records characters = operators? others characters) :
    Says small others characters lines := by
  obtain ⟨file, parsed, all, checked, holds⟩ := meant
  rw [operators?, operators?, parsed] at same
  have names (I : Interpretation small) :
      Names.ofFile (I := I) records file = Names.ofFile others file := by
    rw [Names.ofFile, Names.ofFile, show file.uses.flatMap (operatorsOf records) =
      file.uses.flatMap (operatorsOf others) from Option.some.inj same]
  exact ⟨file, parsed, all, checked, fun I line member => names I ▸ holds I line member⟩

/-- **What a text says of its code holds at every interpretation of a larger vocabulary.** -/
theorem SaysAt.of_says (meant : Says small records characters lines) {wide : Vocabulary}
    (I : Interpretation wide) (held : wide.holds small = true) :
    SaysAt I small records characters lines := by
  obtain ⟨file, parsed, -, checked, holds⟩ := meant
  obtain ⟨functions, has⟩ := I.exists_has held
  refine ⟨file, parsed, held, checked, functions, has, fun line member => ?_⟩
  obtain ⟨code, is, passes, each⟩ := holds (I.over small checked functions) line member
  refine ⟨code, is, passes, fun naturals many => ?_⟩
  obtain ⟨said, there, parameters, result, same⟩ := each naturals many
  exact ⟨said, there, parameters, result, fun arguments =>
    (congrArg (Process.widen held) (same arguments)).trans
      (meaning_over held has code passes naturals _).symm⟩

/-- **A text says one thing of a subject**: two programs that mean it at an interpretation take
arguments of the same types and are one process at each, at static naturals that both take. -/
theorem SaysAt.unique {wide : Vocabulary} {I : Interpretation wide} {others : List Line}
    (first : SaysAt I small records characters lines)
    (second : SaysAt I small records characters others) {subject : Subject} {one other : Resolved}
    (listed : ⟨subject, one⟩ ∈ lines) (listed' : ⟨subject, other⟩ ∈ others) {naturals : List Nat}
    (many : naturals.length = one.signature.naturals)
    (many' : naturals.length = other.signature.naturals) :
    parametersAt one naturals = parametersAt other naturals ∧
      ∀ arguments : ElAll I.carrier (parametersAt one naturals),
        meaning I one naturals (encodeAll I.carrier _ arguments) =
          meaning I other naturals (encodeAll I.carrier _ arguments) := by
  obtain ⟨file, parsed, held, checked, functions, has, each⟩ := first
  obtain ⟨_, parsed', _, _, _, has', each'⟩ := second
  obtain rfl := Except.ok.inj (parsed.symm.trans parsed')
  obtain rfl := has.unique has'
  obtain ⟨_, is, -, all⟩ := each _ listed
  obtain ⟨_, is', -, all'⟩ := each' _ listed'
  cases is
  cases is'
  obtain ⟨said, there, parameters, -, gives⟩ := all naturals many
  obtain ⟨_, there', parameters', -, gives'⟩ := all' naturals many'
  obtain rfl := Option.some.inj (there.symm.trans there')
  have same := parameters.symm.trans parameters'
  have encoded : ∀ {left right : List GroundTy} (same : left = right)
      (values : ElAll I.carrier left),
      encodeAll I.carrier right (same ▸ values) = encodeAll I.carrier left values := by
    rintro _ _ rfl _
    rfl
  refine ⟨same, fun arguments => ?_⟩
  rw [← gives arguments, ← encoded same, ← gives' (same ▸ arguments)]

/-- Two vocabularies at which a protocol has a hearer give the same. -/
private theorem hearer_unique {v w : Vocabulary} {stage : ResolvedDescription}
    {one other : Resolved} (here : stage.hearer? v = some one)
    (there : stage.hearer? w = some other) : one = other := by
  obtain ⟨-, _, first, over, -⟩ := ResolvedDescription.hearer_spec here
  obtain ⟨-, _, second, over', -⟩ := ResolvedDescription.hearer_spec there
  obtain rfl := Option.some.inj
    ((Scheme.emitted_of_roleProgram first).symm.trans (Scheme.emitted_of_roleProgram second))
  exact Option.some.inj (over.symm.trans over')

/-- **The instance and the prover that a record makes are made of programs that mean what the text
says**, at whatever the catalogue means by the choices, where that has the declarations of the text.
The records of the chosen units give the text the operators that the records of its theorem give.
The text declares a scheme of this name. In the theorem of the text the lines of its protocol have
the code of the last protocol of the record, and the line of its relation that of the record's. -/
theorem MadeAsSaid.of_says (meant : Says small records characters lines) {text : Scheme}
    {naturals : List Nat} {catalogue : Catalogue} {provers : Provers} {whole : Instance}
    {prover : Resolved} (made : text.made naturals catalogue provers = some (whole, prover))
    (held : (catalogue.assembly text.choices (text.capacity naturals)).all (·.1.holds small) = true)
    (operators : operators? records characters =
      operators? (recordsOf catalogue text.choices) characters)
    {scheme : Key} {names : SchemeNames} {stage : ResolvedDescription}
    (declared : (parse characters).toOption.bind (schemeNames? · scheme) = some names)
    (last : text.stages.getLast? = some stage)
    (hears : codeOf lines (.heard names.protocol) = some (stage.hearer? small))
    (decides : codeOf lines (.decision names.protocol) = some (stage.roleProgram? small .decide))
    (speaks : codeOf lines (.live names.protocol names.speakers) =
      some (stage.roleProgram? small (.live (CheckedScheme.speakers stage.source.signature))))
    (relates : codeOf lines (.definition names.relation) = some (some text.relation)) :
    MadeAsSaid small characters scheme text catalogue provers whole prover := by
  obtain ⟨-, choices, capacity, at', v, a, means, -⟩ := Scheme.of_made made
  obtain ⟨_, here, heard, decided, spoke⟩ := Scheme.programs_of_made made means
  obtain rfl := Option.some.inj (last.symm.trans here)
  have same {request : Request} {one other : Resolved}
      (wide : stage.roleProgram? v request = some one)
      (own : stage.roleProgram? small request = some other) : one = other :=
    Option.some.inj
      ((Scheme.emitted_of_roleProgram wide).symm.trans (Scheme.emitted_of_roleProgram own))
  rw [means] at held
  obtain ⟨file, parsed, held, checked, functions, has, each⟩ :=
    SaysAt.of_says (says_of_operators meant operators) a.model.interpretation held
  refine ⟨at' ▸ made, names, v, a, declared, by rw [choices, capacity, means],
    choices ▸ ⟨file, parsed, held, checked, functions, has, fun line member => ?_⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · obtain ⟨code, is, said⟩ := each _ (mem_of_codeOf hears)
    exact ⟨code, congrArg some (hearer_unique heard is), said⟩
  · obtain ⟨code, is, said⟩ := each _ (mem_of_codeOf decides)
    exact ⟨code, congrArg some (same decided is), said⟩
  · obtain ⟨code, is, said⟩ := each _ (mem_of_codeOf speaks)
    exact ⟨code, congrArg some (same spoke is), said⟩
  · exact each _ (mem_of_codeOf relates)

end

end QuodSchemesTests.Support.InstanceAsSaid
