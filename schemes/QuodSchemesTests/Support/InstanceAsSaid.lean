module

public import Demonstrandum.Semantics.Over
public import Demonstrandum.Text.Meaning
public import QuodSchemes.Record
import Demonstrandum.Semantics.Over.Meaning

/-!
# The programs of an instance, and the text of its record

A record makes its instance and its prover at a catalogue (`Quod.Datum.Scheme.made`). Where the code
of the text means what the text says (`Demonstrandum.Text.Says`), the two are made of programs that
do so (`Demonstrandum.Text.Says.of_made`). It is one theorem for every text and every record, and at
whatever a catalogue means by the choices. So a scheme that is published from its record is tied to
its text by the theorem of the text, with nothing else said of its programs.

What a deployment makes of the programs stands in no text, and nothing is said of it here. A record
with a setup makes no instance over the line, and of the keys that a setup gives nothing is said
either.
-/

namespace Demonstrandum.Text

open Quod.Datum Quod.Frontend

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

/-- **An instance and its prover are made of programs that mean what a text says.** The catalogue
means an assembly by the instance's choices. The deployment that it makes of them gives the
verifier of the instance, of what the public verifiers hear and of the decision, and the prover, of
the decision and of what the other roles do together. There each of the three programs means what
the text says of the protocol, and the relation of the record what the text says of the relation. -/
def MadeAsSaid (small : Vocabulary) (records : List UnitRecord) (characters : List Nat)
    (protocol : Key) (speakers : List Key) (related : Key) (text : Scheme) (catalogue : Catalogue)
    (provers : Provers) (whole : Instance) (prover : Resolved) : Prop :=
  ∃ (v : Vocabulary) (a : Assembly v) (stage : ResolvedDescription),
    catalogue.assembly whole.deployment.choices whole.deployment.capacity = some ⟨v, a⟩ ∧
    text.stages.getLast? = some stage ∧
    (catalogue.deployment provers whole.deployment.choices whole.deployment.capacity).verifier
      (text.checkedAt whole.naturals).context
      (.ofStage stage.source.signature text.hearer text.decision) = some whole.verifier ∧
    (catalogue.deployment provers whole.deployment.choices whole.deployment.capacity).prover
      (text.checkedAt whole.naturals).context
      stage.source.signature text.decision text.speaker = some prover ∧
    SaysAt a.model.interpretation small records characters [
      ⟨.heard protocol, text.hearer⟩, ⟨.decision protocol, text.decision⟩,
      ⟨.live protocol speakers, text.speaker⟩, ⟨.definition related, text.relation⟩]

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

/-- **What a text says of its code holds at every interpretation of a larger vocabulary.** -/
theorem Says.over (meant : Says small records characters lines) {wide : Vocabulary}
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
arguments of the same types and are one process at each. So no line is of a program that does
something else. -/
theorem SaysAt.unique {wide : Vocabulary} {I : Interpretation wide} {others : List Line}
    (first : SaysAt I small records characters lines)
    (second : SaysAt I small records characters others) {subject : Subject} {one other : Resolved}
    (listed : ⟨subject, one⟩ ∈ lines) (listed' : ⟨subject, other⟩ ∈ others) {naturals : List Nat}
    (many : naturals.length = one.signature.naturals)
    (many' : naturals.length = other.signature.naturals) :
    ∃ same : parametersAt one naturals = parametersAt other naturals,
      ∀ arguments : ElAll I.carrier (parametersAt one naturals),
        meaning I one naturals (encodeAll I.carrier _ arguments) =
          meaning I other naturals (encodeAll I.carrier _ (same ▸ arguments)) := by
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
  rw [← gives arguments, ← gives' (same ▸ arguments), encoded same]

/-- **The instance and the prover that a record makes are made of programs that mean what the text
says**, at whatever the catalogue means by the choices, where that has the declarations of the text.
In the theorem of the text the lines of the last protocol of the record and of its relation have the
code of the record. -/
theorem Says.of_made (meant : Says small records characters lines) {text : Scheme}
    {naturals : List Nat} {catalogue : Catalogue} {provers : Provers} {whole : Instance}
    {prover : Resolved} (made : text.made naturals catalogue provers = some (whole, prover))
    (held : (catalogue.assembly text.choices (text.capacity naturals)).all (·.1.holds small) = true)
    {protocol related : Key} {speakers : List Key} {stage : ResolvedDescription}
    (last : text.stages.getLast? = some stage)
    (hears : codeOf lines (.heard protocol) = some (stage.hearer? small))
    (decides : codeOf lines (.decision protocol) = some (stage.roleProgram? small .decide))
    (speaks : codeOf lines (.live protocol speakers) =
      some (stage.roleProgram? small (.live (CheckedScheme.speakers stage.source.signature))))
    (relates : codeOf lines (.definition related) = some (some text.relation)) :
    MadeAsSaid small records characters protocol speakers related text catalogue provers whole
      prover := by
  obtain ⟨-, choices, capacity, at', v, a, means, verifies, proves, -⟩ := Scheme.of_made made
  obtain ⟨_, here, heard, decided, spoke⟩ := Scheme.programs_of_made made means
  obtain rfl := Option.some.inj (last.symm.trans here)
  have claim : (text.checkedAt naturals).claimStage = some stage := last
  simp only [CheckedScheme.verifier, CheckedScheme.prover, CheckedScheme.hearer,
    CheckedScheme.decision, CheckedScheme.speaker, claim, heard, decided, spoke,
    Option.bind_eq_bind, Option.bind_some] at verifies proves
  rw [means] at held
  obtain ⟨file, parsed, held, checked, functions, has, each⟩ :=
    meant.over a.model.interpretation held
  rw [MadeAsSaid, choices, capacity, at']
  refine ⟨v, a, stage, means, last, verifies, proves, file, parsed, held, checked, functions, has,
    fun line member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · obtain ⟨code, is, said⟩ := each _ (mem_of_codeOf hears)
    exact ⟨code, by rw [ResolvedDescription.hearer_unique heard is], said⟩
  · obtain ⟨code, is, said⟩ := each _ (mem_of_codeOf decides)
    exact ⟨code, by rw [ResolvedDescription.roleProgram_unique decided is], said⟩
  · obtain ⟨code, is, said⟩ := each _ (mem_of_codeOf speaks)
    exact ⟨code, by rw [ResolvedDescription.roleProgram_unique spoke is], said⟩
  · exact each _ (mem_of_codeOf relates)

end

end Demonstrandum.Text
