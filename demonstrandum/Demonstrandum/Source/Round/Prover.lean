module

public import Demonstrandum.Source.Round.Programs
public import Demonstrandum.Source.Round.Plain
public import Demonstrandum.Source.Round.Means
public import Demonstrandum.Source.Round.Speaks
public import Demonstrandum.Source.Speaks
public import Demonstrandum.Source.Program.Tree
public import Demonstrandum.Source.Compose
public import Demonstrandum.Bridge.Program.Samples

/-!
# The prover of a plain round

The roles of a description outside its public verifiers speak (`Round.speakers`), each with a
witness of its own, and what they do is read off their view of the description
(`Round.speakingView`). In a round of the class (`Round.isSpoken`) they say values that they hold,
are given the challenges, compute, and sample. A told check is no step of theirs: the decision
runs it.

**The statement** is one, on the run of that group (`Round.Passes`): at a tape of samples and at
the addresses that a caller gives, the run passes the hearing of the round that is read off the
description. It returns the entries of the wire, the output claim that the round gives and the
result of each speaking role by its value, and a relation that the author chooses holds of the
output claim and the results.

**The author's part** is that the round completes (`Round.Completes`): at every value of each
sample and of each challenge, each call gives a value, each told check holds, and the relation
holds of the output claim and the results. It is a statement on the steps of the description. The
values of the computations are computed where they stand, so the author writes the mathematics of
the checks and nothing of a program, a node, a view, an environment or a tape.

**That the speaking roles are the prover of the round** (`Round.Prover`) is what turns the
author's part into the statement: at every tape, at every list of addresses as long as the roles
and whatever answers an operation of the group's own. It says as well that a group which asks no
sample is itself at every tape. It holds of every plain round whose speaking roles are of the
class, at every size (`Round.Prover.of_spoken`, in `Demonstrandum.Source.Round.Spoken`).

Both places that use a prover's side follow from the statement, with no word of the run:

- over the line, the bound on the program that projection gives, which the completeness of a
  scheme deployed over the line asks (`Round.Passes.accepts`, `Round.Prover.accepts`);
- in a loop, the bound on the run of a round that the loop calls, which the rule of a call takes
  (`Round.Passes.called`, `Round.Prover.called`).

**A round that samples is outside the second**: `Round.Prover.called` is of speaking roles that ask
no sample. The rules of a call and of a loop (`Demonstrandum.Source.speaks_call`,
`Demonstrandum.Source.speaks_loop`) are of a run with no tape, and a loop at a tape reads each
round's samples from what the rounds before it left, which no rule here says.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary}

/-! ## The speaking group and its class -/

/-- **The roles that speak**: the roles of a description outside its public verifiers, in
order. -/
def speakers (root : ResolvedDescription) : List Nat :=
  (List.range root.source.signature.roles.length).filter fun role =>
    !((root.source.signature.roles[role]?.map (·.publicVerifier)).getD false)

/-- What the speaking roles see of a description: the view of their group. The empty one where
it has none, which is outside the class. -/
def speakingView (root : ResolvedDescription) : View :=
  match root.source.view (speakers root) with
  | .ok view => view
  | .error _ => ⟨[], .mk [] []⟩

/-- A sample: an operation of the role's own at the key of a sample. -/
def isSample : Local → Bool
  | .perform _ key _ _ => key == Core.sample.key
  | _ => false

/-- **A step of the speaking roles of a plain round**: a value said, a challenge given, a
computation of everyone or of a role, a told check, or a sample. A call of a role's own is of a
slot that performs nothing. Every other operation of a role's own is outside, and so is a value
heard, a message committed, a private send, a branch, a loop and a call of a protocol. -/
def isSpokenStep (slots : List Signature) : Local → Bool
  | .say _ _ | .given _ | .shared _ | .check _ _ _ | .own (.compute _ _) => true
  | .own (.call _ slot _ _) =>
    (slots[slot]?.map fun declared =>
      declared.interface.keys.isEmpty && declared.interface.parameters.isEmpty).getD false
  | step => isSample step

/-- **The speaking roles of a description say, are given, compute and sample, and do nothing
else.** With `Round.isPlain` this is the class of the prover of a plain round. -/
def isSpoken (root : ResolvedDescription) : Bool :=
  match root.source.view (speakers root) with
  | .ok view => view.body.steps.all (isSpokenStep root.source.slots)
  | .error _ => false

/-- Whether the speaking roles of a description ask a sample. -/
def samples (root : ResolvedDescription) : Bool :=
  (speakingView root).body.steps.any isSample

/-! ## The types of the witnesses and of the results -/

/-- The roles of a description that speak, with what the description says of each. -/
def speakingRoles (root : ResolvedDescription) : List Role :=
  root.source.signature.roles.filter (!·.publicVerifier)

/-- The types of the witnesses of the speaking roles at sizes, in the order of the roles. -/
def witnessTypes (root : ResolvedDescription) (sizes : List Nat) : List GroundTy :=
  (speakingRoles root).map fun role => (scaleOf root sizes).type [] role.witness

/-- The types of the results of the speaking roles at sizes, in the order of the roles. -/
def resultTypes (root : ResolvedDescription) (sizes : List Nat) : List GroundTy :=
  (speakingRoles root).map fun role => (scaleOf root sizes).type [] role.result

/-! ## The statement -/

/-- **The one statement of the prover of a round.** At a tape of samples and at the addresses
that a caller gives, the run of the speaking roles from a claim of its type and a witness of each
role, written, passes the hearing of the round that is read off the description, whatever answers
an operation of the group's own. It returns the entries of the wire, the output claim that the
round gives and the result of each speaking role, a value of its type, and `holds` relates the
output claim and the results. -/
def Passes (I : Interpretation v) [∀ type, SampleableType (CoinOf I type)]
    (exported : Exported v) (sizes addresses : List Nat)
    (answer : QueryImpl (signature I) (OptionT ProbComp)) (tape : Tape I)
    (claim : El I.carrier (claimType exported.description sizes))
    (witnesses : ElAll I.carrier (witnessTypes exported.description sizes))
    (holds : El I.carrier (outputType exported.description sizes) →
      ElAll I.carrier (resultTypes exported.description sizes) → Prop) : Prop :=
  FailsAtMost answer uniformly
    (hears (Reading.names (decode I.carrier)) byName (benchOf I exported.description sizes)
      (scaleOf exported.description sizes) (publicView exported.description).body.steps []
      [encode I.carrier _ claim])
    (simulateQ (classify I) (resolved I tape (exported.description.run I
      (speakers exported.description) (sizes ++ addresses)
      (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses))))
    (fun values mine => ∃ output results,
      mine = .tuple [.tuple (fields byName _ [] values), encode I.carrier _ output,
        .tuple (encodeAll I.carrier _ results)] ∧
      gives (.names (nothingKnown I)) exported.description sizes claim values = some output ∧
      holds output results) 0

/-! ## The author's part -/

/-- **What the steps of the speaking roles owe**, from the values that the roles hold, the latest
first, to what `ends` says of the values that they hold at the end.

- A value said is one that the roles hold, and they hold it again.
- A challenge and a sample are any value of the type of the step.
- A computation of a value is computed where it stands, and owes that it gives a value.
- A call owes the value that the meaning which fills its slot gives.
- A told check owes that the meaning which fills its slot gives true.

Of every other step it is false. -/
def completesFrom (I : Interpretation v) (bench : Bench I) (scale : Scale) :
    List Local → List (Val I.carrier) → (List (Val I.carrier) → Prop) → Prop
  | [], held, ends => ends held
  | .say _ position :: rest, held, ends =>
    match held[position]? with
    | some said => completesFrom I bench scale rest (said :: held) ends
    | none => False
  | .given type :: rest, held, ends
  | .perform type _ _ _ :: rest, held, ends =>
    ∀ value : El I.carrier (scale.type [] type),
      completesFrom I bench scale rest (encode I.carrier _ value :: held) ends
  | .shared (.compute _ value) :: rest, held, ends
  | .own (.compute _ value) :: rest, held, ends =>
    match evalExpression I bench.environment bench.naturals [] held value with
    | .ok computed => completesFrom I bench scale rest (computed :: held) ends
    | .error _ => False
  | .shared (.call _ slot naturals arguments) :: rest, held, ends
  | .own (.call _ slot naturals arguments) :: rest, held, ends =>
    ∃ value, valueOf I (nothingKnown I)
        (called bench.environment bench.naturals held slot naturals arguments) = some value ∧
      completesFrom I bench scale rest (value :: held) ends
  | .check slot naturals arguments :: rest, held, ends =>
    valueOf I (nothingKnown I)
        (called bench.environment bench.naturals held slot naturals arguments) =
          some (.bool true) ∧
      completesFrom I bench scale rest held ends
  | _, _, _ => False

/-- **The author's part: the round completes** at a claim of its type and a witness of each
speaking role. At every value of each sample and of each challenge, each call of the speaking
roles gives a value, each told check holds, and at the end the roles hold an output claim and a
result of each, values of their types, of which `holds` holds.

It is a structure and not the statement of its one field: what the steps owe is a computation on
the description, and Lean would run it wherever it looks at the form of what is to be proved. -/
structure Completes (I : Interpretation v) (exported : Exported v) (sizes : List Nat)
    (claim : El I.carrier (claimType exported.description sizes))
    (witnesses : ElAll I.carrier (witnessTypes exported.description sizes))
    (holds : El I.carrier (outputType exported.description sizes) →
      ElAll I.carrier (resultTypes exported.description sizes) → Prop) : Prop where
  /-- What the steps of the speaking roles owe, from the claim and the witnesses. -/
  owed : completesFrom I (benchOf I exported.description sizes)
    (scaleOf exported.description sizes) (speakingView exported.description).body.steps
    (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses).reverse
    fun held => ∃ output results,
      (speakingView exported.description).body.results.head?.bind (held[·]?) =
        some (encode I.carrier _ output) ∧
      valuesAt held (speakingView exported.description).body.results.tail =
        some (encodeAll I.carrier _ results) ∧
      holds output results

/-! ## The speaking roles as the prover -/

/-- **The speaking roles of an export at sizes are the prover of its round.**

- `passes`: where the round completes at a claim and witnesses, the run of the speaking roles
  passes the round there (`Round.Passes`), at every list of addresses as long as the roles, at
  every tape and whatever answers an operation of the group's own.
- `untaken`: where the speaking roles ask no sample, their run is itself at every tape. -/
structure Prover (I : Interpretation v) [∀ type, SampleableType (CoinOf I type)]
    (exported : Exported v) (sizes : List Nat) : Prop where
  passes : ∀ {claim : El I.carrier (claimType exported.description sizes)}
    {witnesses : ElAll I.carrier (witnessTypes exported.description sizes)}
    {holds : El I.carrier (outputType exported.description sizes) →
      ElAll I.carrier (resultTypes exported.description sizes) → Prop},
    Completes I exported sizes claim witnesses holds →
    ∀ (addresses : List Nat),
      addresses.length = exported.description.source.signature.roles.length →
    ∀ (answer : QueryImpl (signature I) (OptionT ProbComp)) (tape : Tape I),
      Passes I exported sizes addresses answer tape claim witnesses holds
  untaken : samples exported.description = false →
    ∀ (addresses : List Nat) (values : List (Val I.carrier)) (tape : Tape I),
      resolved I tape (exported.description.run I (speakers exported.description)
          (sizes ++ addresses) values) =
        exported.description.run I (speakers exported.description) (sizes ++ addresses) values

end

public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **A told check holds where the meaning that fills its slot is a Boolean that is true.** -/
theorem valueOf_of_holds {known : Known I} {process : Process I (Val I.carrier)} {passes : Bool}
    (means : process = pure (.bool passes)) (holds : passes = true) :
    valueOf I known process = some (.bool true) :=
  holds ▸ valueOf_of_pure means

/-- **The decision that projection gives of a plain round performs nothing.** -/
theorem decision_only {root : ResolvedDescription} (plain : isPlain root = true)
    {decision : Resolved} (decides : root.roleProgram? v .decide = some decision)
    (sizes : List Nat) (values : List (Val I.carrier)) :
    Effects.Only [] (meaning I decision sizes values) := by
  have only := ResolvedDescription.roleProgram_only I decides sizes values
  have keys : decision.signature.interface.keys = [] := by
    obtain ⟨full, found, rfl⟩ := ResolvedDescription.roleProgram_spec.mp decides
    have none := silent_of_isPlain plain
    cases root with
    | mk source own families bindings slots packages protocols =>
      rw [Resolved.signature_restrict, ResolvedDescription.program_signature found]
      change (source.signature.decisionInterface.at bindings).keys = []
      rw [show source.signature.decisionInterface = ⟨[], []⟩ from none]
      rfl
  rwa [keys] at only

/-- **The author's part, at the steps of the speaking roles as they are computed.** The view of
the speaking roles is a computation on the description, and `viewed` is closed by computing it
(`by cbv`), so the author writes none of its steps. What is left is what those steps owe. -/
theorem Completes.of_steps {exported : Exported v} {sizes : List Nat}
    {claim : El I.carrier (claimType exported.description sizes)}
    {witnesses : ElAll I.carrier (witnessTypes exported.description sizes)}
    {holds : El I.carrier (outputType exported.description sizes) →
      ElAll I.carrier (resultTypes exported.description sizes) → Prop} {view : View}
    (viewed : speakingView exported.description = view)
    (owed : completesFrom I (benchOf I exported.description sizes)
      (scaleOf exported.description sizes) view.body.steps
      (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses).reverse
      fun held => ∃ output results,
        view.body.results.head?.bind (held[·]?) = some (encode I.carrier _ output) ∧
        valuesAt held view.body.results.tail = some (encodeAll I.carrier _ results) ∧
        holds output results) :
    Completes I exported sizes claim witnesses holds := by
  subst viewed
  exact ⟨owed⟩

variable [∀ type, SampleableType (CoinOf I type)]
  {exported : Exported v} {sizes addresses : List Nat}
  {answer : QueryImpl (signature I) (OptionT ProbComp)} {tape : Tape I}
  {claim : El I.carrier (claimType exported.description sizes)}
  {witnesses : ElAll I.carrier (witnessTypes exported.description sizes)}
  {holds : El I.carrier (outputType exported.description sizes) →
    ElAll I.carrier (resultTypes exported.description sizes) → Prop}

/-! ## The two uses of the statement -/

/-- **Over the line**: the program that projection gives of the speaking roles, at a tape, passes
the hearing of the hearer and the decision that projection gives, which is what the completeness
of a scheme deployed over the line asks of its prover. -/
theorem Passes.accepts (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true) {hearing decision speaker : Resolved}
    (heard : exported.description.hearer? v = some hearing)
    (decides : exported.description.roleProgram? v .decide = some decision)
    (spoke : exported.description.roleProgram? v (.live (speakers exported.description)) =
      some speaker)
    (answers : QueryImpl (Asks I) Id)
    (core : Passes I exported sizes addresses answer tape claim witnesses holds) :
    FailsAtMost answer uniformly
      ((valueInteraction I hearing decision sizes
        (claimType exported.description sizes)).hearing claim)
      (simulateQ (classify I) (resolved I tape (meaning I speaker (sizes ++ addresses)
        (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses))))
      (fun transcript _ => (valueInteraction I hearing decision sizes
        (claimType exported.description sizes)).accepts claim transcript ()) 0 := by
  rw [ResolvedDescription.roleProgram_run spoke]
  refine (FailsAtMost.inStep ((Code.of_plain exported sized plain).hearer_inStep heard sized
    (decode I.carrier) (encode I.carrier _ claim)).swap core).mono ?_ le_rfl
  rintro path transcript mine reached ⟨values, rfl, output, results, rfl, gave, -⟩
  refine ⟨encode I.carrier _ output, returns_of_answeredBy
    (answers := answers) (decision_only plain decides _ _) ?_⟩
  unfold answeredBy
  rw [roleDecision_code decides]
  exact (congrArg (answeredBy I _)
    (decision_of_gives exported sized plain _ claim values gave)).trans (answeredBy_pure _)

/-- **In a loop**: the run of the speaking roles of a round that a loop calls, at a tape, passes
the hearing of the export of the round and returns what the rule of a call
(`Demonstrandum.Source.speaks_call`) takes: the wire of the packet, the output claim that the
packet holds and the decision accepts, and the results. -/
theorem Passes.called (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true) (answers : QueryImpl (Asks I) Id)
    (core : Passes I exported sizes addresses answer tape claim witnesses holds) :
    FailsAtMost answer uniformly
      ((exported.detailed I (decode I.carrier) answers sizes).hearing (encode I.carrier _ claim))
      (simulateQ (classify I) (resolved I tape (exported.description.run I
        (speakers exported.description) (sizes ++ addresses)
        (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses))))
      (fun packet mine => ∃ output results,
        mine = .tuple [Source.wireOf packet, encode I.carrier _ output,
          .tuple (encodeAll I.carrier _ results)] ∧
        holds output results ∧ outputOf packet = encode I.carrier _ output ∧
        (exported.detailed I (decode I.carrier) answers sizes).accepts (encode I.carrier _ claim)
          packet (encode I.carrier _ output)) 0 := by
  have code := Code.of_plain (I := I) exported sized plain
  refine (FailsAtMost.inStep (code.runs (decode I.carrier) (encode I.carrier _ claim)).swap
    core).mono ?_ le_rfl
  rintro path packet mine reached ⟨values, ⟨said, others, rfl, -, same⟩, output, results, rfl,
    gave, held⟩
  obtain rfl := same _ _ (outputAt_of_gives (.names (nothingKnown I)) gave)
  refine ⟨output, results, rfl, held, rfl, ?_⟩
  show answeredBy I answers (linkedDecision I exported.description sizes _ _) = _
  exact (congrArg (answeredBy I answers)
    (decision_of_gives exported sized plain _ claim values gave)).trans (answeredBy_pure _)

/-! ## From the author's part -/

/-- There is a tape of samples: every coin type has a value. -/
theorem tape_nonempty (I : Interpretation v) [∀ type, SampleableType (CoinOf I type)] :
    Nonempty (Tape I) :=
  ⟨fun _ type => Classical.choice (SampleableType.nonempty (CoinOf I type))⟩

/-- **The prover of a scheme deployed over the line, from the author's part.** Where the round
completes at a claim and a witness of each speaking role, the program that projection gives of
the speaking roles, each at the address of its position, passes the hearing of the claim and the
decision at every tape. -/
theorem Prover.accepts (prover : Prover I exported sizes)
    (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true) {hearing decision speaker : Resolved}
    (heard : exported.description.hearer? v = some hearing)
    (decides : exported.description.roleProgram? v .decide = some decision)
    (spoke : exported.description.roleProgram? v (.live (speakers exported.description)) =
      some speaker)
    (answers : QueryImpl (Asks I) Id)
    (completes : Completes I exported sizes claim witnesses holds)
    (answer : QueryImpl (signature I) (OptionT ProbComp)) (tape : Tape I) :
    FailsAtMost answer uniformly
      ((valueInteraction I hearing decision sizes
        (claimType exported.description sizes)).hearing claim)
      (simulateQ (classify I) (resolved I tape (meaning I speaker
        (sizes ++ List.range exported.description.source.signature.roles.length)
        (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses))))
      (fun transcript _ => (valueInteraction I hearing decision sizes
        (claimType exported.description sizes)).accepts claim transcript ()) 0 :=
  (prover.passes completes _ List.length_range answer tape).accepts sized plain heard decides
    spoke answers

/-- **The prover of a round that a loop calls, from the author's part**, where the speaking roles
ask no sample. Where the round completes at a claim and a witness of each speaking role, the run
of the speaking roles at the addresses that the caller gives passes the hearing of the export of
the round, and returns what the rule of a call takes. -/
theorem Prover.called (prover : Prover I exported sizes)
    (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true)
    (unsampled : samples exported.description = false) (answers : QueryImpl (Asks I) Id)
    (completes : Completes I exported sizes claim witnesses holds) (addresses : List Nat)
    (counted : addresses.length = exported.description.source.signature.roles.length)
    (answer : QueryImpl (signature I) (OptionT ProbComp)) :
    FailsAtMost answer uniformly
      ((exported.detailed I (decode I.carrier) answers sizes).hearing (encode I.carrier _ claim))
      (simulateQ (classify I) (exported.description.run I (speakers exported.description)
        (sizes ++ addresses) (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses)))
      (fun packet mine => ∃ output results,
        mine = .tuple [Source.wireOf packet, encode I.carrier _ output,
          .tuple (encodeAll I.carrier _ results)] ∧
        holds output results ∧ outputOf packet = encode I.carrier _ output ∧
        (exported.detailed I (decode I.carrier) answers sizes).accepts (encode I.carrier _ claim)
          packet (encode I.carrier _ output)) 0 := by
  obtain ⟨tape⟩ := tape_nonempty I
  have bound := (prover.passes completes addresses counted answer tape).called sized plain
    answers
  rwa [prover.untaken unsampled] at bound

end

end Demonstrandum.Source.Round
