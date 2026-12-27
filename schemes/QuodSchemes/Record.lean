module

public import Demonstrandum.Statement.Published.Scheme
public import Demonstrandum.Source.Supported
public import Quod.Description.Scheme

/-!
# The instance of a record

A text says a scheme as one record (`Quod.Datum.Scheme`): its protocols, its relation, what is
chosen of its deployment and its goals, over static naturals. At naturals it is a scheme as the
statement layer reads one (`Quod.Datum.Scheme.checkedAt`), and at a catalogue, with what makes
provers beside it, it has an instance and a prover (`Quod.Datum.Scheme.made`), with nothing else
given.

The deployment that a statement of a game reads in a scheme is not said by a record. An instance is
made of the choices alone (`CheckedScheme.deployed`), so the field stands at the transcript here.
-/

namespace Quod.Datum.Scheme

open Demonstrandum

@[expose] public section

/-- **The scheme of a record at static naturals.** -/
def checkedAt (text : Scheme) (naturals : List Nat) : CheckedScheme :=
  ⟨text.stages, text.relation, .direct, naturals, text.goals⟩

/-- **The instance of a record and its prover**, at static naturals, a catalogue and what makes
provers beside it: what the two make of the record's scheme at the record's choices. -/
def made (text : Scheme) (naturals : List Nat) (catalogue : Catalogue) (provers : Provers) :
    Option (Instance × Resolved) :=
  (text.checkedAt naturals).deployed catalogue provers text.choices

/-- The most coins of a block that the hearer of a record draws at static naturals, the capacity of
its instance; zero where the hearer does not stand at them. -/
def capacity (text : Scheme) (naturals : List Nat) : Nat :=
  ((text.checkedAt naturals).needs.map (·.1)).getD 0

/-- The program of a group of roles or the decision of a protocol as projection writes it, with no
check: what `Quod.Datum.ResolvedDescription.roleProgram?` gives at each vocabulary where it gives
one (`emitted_of_roleProgram`). A protocol does not name the vocabulary at which the code that it
calls is checked: its own holds what its lines mention, and a definition that it calls can mention
more. -/
def emitted (stage : ResolvedDescription) (request : Request) : Option Resolved :=
  (stage.emit request).toOption.map Resolved.restrict

/-- The hearer of the last protocol of a record, over the program that projection writes for its
public verifiers; the relation where there is none, so that it is a program in every case. -/
@[irreducible] def hearer (text : Scheme) : Resolved :=
  (text.stages.getLast?.bind fun stage =>
    (emitted stage (.live stage.source.signature.verifiers)).bind
      (hearerOver stage.source.signature.roles.length)).getD text.relation

/-- The decision of the last protocol of a record, in the same way. -/
@[irreducible] def decision (text : Scheme) : Resolved :=
  (text.stages.getLast?.bind fun stage => emitted stage .decide).getD text.relation

/-- The program of the roles that speak in the last protocol of a record, in the same way. -/
@[irreducible] def speaker (text : Scheme) : Resolved :=
  (text.stages.getLast?.bind fun stage =>
    emitted stage (.live (CheckedScheme.speakers stage.source.signature))).getD text.relation

/-- The number of roles of the last protocol of a record. -/
def roles (text : Scheme) : Nat :=
  (text.stages.getLast?.map (·.source.signature.roles.length)).getD 0

end

public section

variable {text : Scheme} {naturals : List Nat} {catalogue : Catalogue} {provers : Provers}
  {whole : Instance} {prover : Resolved}

/-- The program of a role at a vocabulary, where projection gives one, is the one that it writes:
the vocabulary decides whether there is a program, and nothing of it. -/
theorem emitted_of_roleProgram {v : Vocabulary} {request : Request} {stage : ResolvedDescription}
    {program : Resolved} (given : stage.roleProgram? v request = some program) :
    emitted stage request = some program := by
  obtain ⟨full, projected, rfl⟩ := ResolvedDescription.roleProgram_spec.mp given
  rw [emitted, (ResolvedDescription.program_spec.mp projected).1]
  rfl

/-- **What the instance of a record is made of.** A statement can be about it; its choices and its
naturals are the record's, and its capacity is the most coins of a block. The choices mean an
assembly, and at the registry of the catalogue the record's scheme over the choices is admitted and
generates the verifier of the instance and the prover. -/
theorem of_made (made : text.made naturals catalogue provers = some (whole, prover)) :
    whole.wellFormed catalogue = true ∧ whole.deployment.choices = text.choices ∧
      whole.deployment.capacity = text.capacity naturals ∧ whole.naturals = naturals ∧
      ∃ (v : Vocabulary) (a : Assembly v),
        catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩ ∧
          let registry := catalogue.registry provers text.choices (text.capacity naturals)
            a.library.interpretation.ranks.sizes
          let scheme := (text.checkedAt naturals).over text.choices (text.capacity naturals)
          scheme.verifier v registry = some whole.verifier ∧
            scheme.prover v registry = some prover ∧ scheme.admitted v registry = true := by
  have parts := made
  unfold Scheme.made CheckedScheme.deployed at parts
  split at parts
  · cases parts
  next widest _ needed =>
  have wide : text.capacity naturals = widest := by simp [capacity, needed]
  split at parts
  case h_2 => cases parts
  next deployment _ a closes means =>
  obtain ⟨_, -, rfl⟩ := DeploymentChoices.found_of_close closes
  simp only [CheckedScheme.deployedAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq] at parts
  obtain ⟨_, verifies, _, proves, ⟨admitted, formed⟩, rfl, rfl⟩ := parts
  rw [wide]
  exact ⟨formed, rfl, rfl, rfl, _, a, means, verifies, proves, admitted⟩

/-- **Every protocol of a record that makes an instance is in the class** that the theorems of a
round and of a hearing ask (`Demonstrandum.Source.Supported`), at the vocabulary that the catalogue
means by the choices: its author proves of no protocol that it is typed jointly or that its
verifiers only hear. -/
theorem supported_of_made (made : text.made naturals catalogue provers = some (whole, prover))
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    {stage : ResolvedDescription} (member : stage ∈ text.stages) : Source.Supported v stage := by
  obtain ⟨-, -, -, -, v', a', means', -, -, admitted⟩ := of_made made
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  simp only [CheckedScheme.admitted, Bool.and_eq_true, List.all_eq_true] at admitted
  have one := admitted.1.1.1.1.1.1.1.2 stage member
  simp only [CheckedScheme.stageAdmitted, Bool.and_eq_true] at one
  exact .of_checked one.1.1 one.1.2

/-- **The programs of a record that makes an instance are what projection gives** at the vocabulary
that the catalogue means by the choices. The generated verifier is made of the hearer and the
decision of the last protocol there, and the generated prover of the decision and the program of
the roles that speak. So each of the three is there, and it is the record's: nothing is decided of
them beside making the instance. -/
theorem programs_of_made (made : text.made naturals catalogue provers = some (whole, prover))
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩) :
    ∃ stage, text.stages.getLast? = some stage ∧ stage.hearer? v = some text.hearer ∧
      stage.roleProgram? v .decide = some text.decision ∧
      stage.roleProgram? v (.live (CheckedScheme.speakers stage.source.signature)) =
        some text.speaker := by
  obtain ⟨-, -, -, -, v', a', means', verifies, proves, -⟩ := of_made made
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  simp only [CheckedScheme.verifier, CheckedScheme.prover, CheckedScheme.hearer,
    CheckedScheme.decision, CheckedScheme.speaker, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at verifies proves
  obtain ⟨stage, last, _, ⟨_, same, heard⟩, _, ⟨_, same', decided⟩, -⟩ := verifies
  obtain ⟨_, -, _, -, _, ⟨_, same'', spoke⟩, -⟩ := proves
  obtain rfl := Option.some.inj (last.symm.trans same)
  obtain rfl := Option.some.inj (last.symm.trans same')
  obtain rfl := Option.some.inj (last.symm.trans same'')
  have here : text.stages.getLast? = some stage := last
  refine ⟨stage, here, ?_, ?_, ?_⟩
  · rw [heard]
    unfold ResolvedDescription.hearer? at heard
    split at heard
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
        Option.some.injEq] at heard
      obtain ⟨live, projected, code, over, -, rfl⟩ := heard
      rw [Scheme.hearer, here, Option.bind_some, emitted_of_roleProgram projected,
        Option.bind_some, over, Option.getD_some]
    · cases heard
  · rw [decided, Scheme.decision, here, Option.bind_some, emitted_of_roleProgram decided,
      Option.getD_some]
  · rw [spoke, Scheme.speaker, here, Option.bind_some, emitted_of_roleProgram spoke,
      Option.getD_some]

end

end Quod.Datum.Scheme
