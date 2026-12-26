module

public import Quod.Datum.Equality
public import Demonstrandum.Statement.Catalogue
public import Demonstrandum.Statement.Deployment

/-!
# The verifier and the prover that a deployment makes

A scheme says programs, and a deployment says what they are run over. Over a line its transport
makes one verifier of the program that hears and draws and of the decision
(`Catalogue.verifier`), and one prover of the decision and of the program that speaks
(`Catalogue.prover`). It makes them at the vocabulary that the uses declare together, at the
purpose and the format of the deployment, and at its commitments (`Catalogue.uses`): each use of a
commitment gives the kind under its key, with the code that its unit gives for the kind. So nothing
of them is said beside the uses.

**Which verifier a deployment carries** (`Catalogue.carries`) is one that it makes of some programs,
and no other (`Catalogue.carries_iff`). The programs are read out of the verifier (`Wraps.inside`),
so this is decided of code in hand. A verifier made at another purpose or in another format, or with
the check of another commitment, is not carried, though it may run at the same assembly: two
deployments over one transport that carry one verifier have these in common
(`Catalogue.carries_told`). Which programs they are is not asked: that is what the statement about
the verifier is about.

The statement of a goal reads a deployment through a registry (`Demonstrandum.Deployments`), and
`Catalogue.registry` is that of a deployment at a catalogue.
-/

namespace Demonstrandum.Catalogue

open Quod.Datum

@[expose] public section

/-- What a use of a commitment gives: the kind under its key, with the code that its unit gives for
the kind; none where there is no such kind or the unit does not serve it. A unit is given the types
and the functions that the kind mentions, and no other of the vocabulary. -/
def useOf (catalogue : Catalogue) (whole : Vocabulary) (format capacity : Nat)
    (chosen : UnitUse) : Option Use :=
  (whole.kind? chosen.key).bind fun kind =>
    let needed := whole.mentioned [.kind kind.key]
    (catalogue.place capacity chosen).bind fun unit =>
      (unit.commits format needed.types needed.functions kind).bind fun code =>
        if code.serves whole kind then some ⟨kind, code⟩ else none

/-- **The commitments of a deployment**, in its order, each at the kind that it serves. That each
kind has a commitment is asked by closing (`Quod.Datum.DeploymentChoices.serves`). -/
def uses (catalogue : Catalogue) (whole : Vocabulary) (choices : DeploymentChoices)
    (capacity : Nat) : Option (List Use) :=
  choices.commitments.mapM (catalogue.useOf whole choices.format capacity)

/-- **The verifier that a deployment makes of the programs of a scheme**: over a line, what its
transport makes of them. The verifiers of a transcript and of a channel drop the tag of a run, and a
deployment over one of these makes none here. -/
def verifier (catalogue : Catalogue) (choices : DeploymentChoices) (capacity : Nat)
    (programs : Programs) : Option Resolved :=
  match choices.carrier with
  | .line purpose transport =>
    (choices.all.mapM (catalogue.place capacity)).bind fun placed =>
      let whole := PlacedUnit.vocabulary placed
      (catalogue.uses whole choices capacity).bind fun uses =>
        ((catalogue.place capacity transport).bind (·.wraps)).bind fun wraps =>
          wraps.verifier whole uses purpose choices.format programs
  | .transcript | .channel => none

/-- **The prover that a deployment makes** of the decision and of the program that speaks, in the
place of its verifier. -/
def prover (catalogue : Catalogue) (choices : DeploymentChoices) (capacity : Nat)
    (signature : DescriptionSignature) (decision speaker : Resolved) : Option Resolved :=
  match choices.carrier with
  | .line purpose transport =>
    (choices.all.mapM (catalogue.place capacity)).bind fun placed =>
      let whole := PlacedUnit.vocabulary placed
      (catalogue.uses whole choices capacity).bind fun uses =>
        ((catalogue.place capacity transport).bind (·.wraps)).bind fun wraps =>
          wraps.prover whole uses purpose choices.format signature decision speaker
  | .transcript | .channel => none

/-- Whether a deployment draws a coin of a type, given the number of values of each primitive
type. -/
def decodes (catalogue : Catalogue) (choices : DeploymentChoices) (capacity : Nat)
    (sizes : Key → Option Nat) (type : GroundTy) : Bool :=
  match choices.carrier with
  | .line _ transport =>
    ((catalogue.place capacity transport).bind (·.wraps)).any (·.decodes sizes type)
  | .transcript | .channel => false

/-- **The registry of a deployment at a catalogue**: one reader, which gives what the deployment
makes of the programs of a scheme, and reads nothing of the deployment that a scheme says. It makes
no program of a stage that a setup comes before: no transport takes the output of a setup. -/
def registry (catalogue : Catalogue) (choices : DeploymentChoices) (capacity : Nat)
    (sizes : Key → Option Nat) : Deployments where
  readers := [{
    reads := fun _ => true
    verifier := fun _ _ context signature hearer decision =>
      if context.isEmpty then
        catalogue.verifier choices capacity (.ofStage signature hearer decision) else none
    prover := fun _ _ context signature decision speaker =>
      if context.isEmpty then catalogue.prover choices capacity signature decision speaker else none
    decodes := fun _ sizes type => catalogue.decodes choices capacity sizes type
    serves := fun _ _ => true }]
  sizes

/-- The programs in a verifier, as the transport of a deployment finds them. -/
def inside (catalogue : Catalogue) (choices : DeploymentChoices) (capacity : Nat)
    (verifier : Resolved) : Option Programs :=
  match choices.carrier with
  | .line _ transport =>
    ((catalogue.place capacity transport).bind (·.wraps)).bind (·.inside verifier)
  | .transcript | .channel => none

/-- **Whether a deployment carries a verifier**: it makes the verifier of the programs in it. -/
def carries (catalogue : Catalogue) (choices : DeploymentChoices) (capacity : Nat)
    (verifier : Resolved) : Bool :=
  (catalogue.inside choices capacity verifier).any fun programs =>
    decide (catalogue.verifier choices capacity programs = some verifier)

variable {catalogue : Catalogue} {choices : DeploymentChoices} {capacity : Nat}

/-- **A deployment carries what it makes of some programs**, and nothing else. -/
theorem carries_iff {made : Resolved} : catalogue.carries choices capacity made = true ↔
    ∃ programs, catalogue.verifier choices capacity programs = some made := by
  constructor
  · intro carried
    obtain ⟨programs, -, is⟩ := (Option.any_eq_true _ _).mp carried
    exact ⟨programs, of_decide_eq_true is⟩
  · rintro ⟨programs, is⟩
    refine (Option.any_eq_true _ _).mpr ⟨programs, ?_, decide_eq_true is⟩
    unfold verifier at is
    unfold inside
    split at is
    · obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp is
      obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
      obtain ⟨wraps, transports, makes⟩ := Option.bind_eq_some_iff.mp makes
      obtain ⟨_, places, gives⟩ := Option.bind_eq_some_iff.mp transports
      obtain ⟨_, -, lawful⟩ := lawful_of_place places
      rw [transports]
      exact lawful.kept wraps gives _ _ _ _ _ _ makes
    · cases is
    · cases is

/-- **A verifier that two deployments over one transport carry tells what they have in common**: the
purpose, the format, and the programs that check their commitments, in order. -/
theorem carries_told {other : DeploymentChoices} {purpose purpose' : List UInt8}
    {transport : UnitUse} (over : choices.carrier = .line purpose transport)
    (over' : other.carrier = .line purpose' transport) {made : Resolved}
    (carried : catalogue.carries choices capacity made = true)
    (carried' : catalogue.carries other capacity made = true) :
    purpose = purpose' ∧ choices.format = other.format ∧ ∃ whole uses whole' uses',
      catalogue.uses whole choices capacity = some uses ∧
        catalogue.uses whole' other capacity = some uses' ∧
          uses.map (·.code.check) = uses'.map (·.code.check) := by
  obtain ⟨_, makes⟩ := carries_iff.mp carried
  obtain ⟨_, again⟩ := carries_iff.mp carried'
  simp only [verifier, over] at makes
  simp only [verifier, over'] at again
  obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
  obtain ⟨_, -, again⟩ := Option.bind_eq_some_iff.mp again
  obtain ⟨uses, commits, makes⟩ := Option.bind_eq_some_iff.mp makes
  obtain ⟨uses', commits', again⟩ := Option.bind_eq_some_iff.mp again
  obtain ⟨wraps, transports, makes⟩ := Option.bind_eq_some_iff.mp makes
  obtain ⟨_, same, again⟩ := Option.bind_eq_some_iff.mp again
  cases Option.some.inj (transports.symm.trans same)
  obtain ⟨_, places, gives⟩ := Option.bind_eq_some_iff.mp transports
  obtain ⟨_, -, lawful⟩ := lawful_of_place places
  obtain ⟨purposes, formats, checks⟩ := lawful.told wraps gives _ _ _ _ _ _ _ _ _ _ _ makes again
  exact ⟨purposes, formats, _, _, _, _, commits, commits', checks⟩

/-- What a deployment over a line makes of the programs of a scheme is what its transport makes of
them, at the vocabulary and the commitments of the units placed. -/
theorem verifier_of_placed {purpose : List UInt8} {transport : UnitUse}
    (over : choices.carrier = .line purpose transport) {placed : List PlacedUnit}
    (here : choices.all.mapM (catalogue.place capacity) = some placed) {uses : List Use}
    (commits : catalogue.uses (PlacedUnit.vocabulary placed) choices capacity = some uses)
    {unit : PlacedUnit} (places : catalogue.place capacity transport = some unit) {wraps : Wraps}
    (transports : unit.wraps = some wraps) (programs : Programs) :
    catalogue.verifier choices capacity programs =
      wraps.verifier (PlacedUnit.vocabulary placed) uses purpose choices.format programs := by
  simp [verifier, over, here, commits, places, transports]

end

end Demonstrandum.Catalogue
