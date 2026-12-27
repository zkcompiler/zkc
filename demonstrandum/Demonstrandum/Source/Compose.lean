module

public import Demonstrandum.Source.Ties
public import Demonstrandum.Theory.Compose.Export
public import Demonstrandum.Theory.Compose.Inside

/-!
# What a description exports

What a library exports is its checked description: a linked description in hand with its
typing, in the class (`Exported`). The rest is computed from it: the hearing of its public
verifiers (the run of their group read as a hearing, `publicHearing`), its decision (the
decision fold, `linkedDecision`), which is a process that may perform the operations of its
interface, and, where what the decision asks is answered by a function, its interaction
(`Exported.interaction`), which the evidence of each property is stated over.

The run of the public verifiers returns more than the transcript: the output claim and the
results that a caller goes on with. The detailed interaction (`Exported.detailed`) keeps all of
it as its transcript, and is what a caller composes with; it agrees with the interaction
(`Exported.interaction_agree_detailed`), so a record over one is a record over the other.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The base of an export -/

/-- **What a library exports**: a linked description in hand with its typing, in the class. -/
structure Exported (v : Vocabulary) where
  /-- The linked description. -/
  description : ResolvedDescription
  /-- It is typed jointly and its public verifiers only hear. -/
  supported : Supported v description

/-! ## A decision read with what it asks answered -/

variable {v : Vocabulary} {I : Interpretation v}

variable (I) in
/-- A process read as deciding, what it asks answered by a function: the value that it ends
with, or none where it ends with no value. -/
def answeredBy (answers : QueryImpl (Asks I) Id) {α : Type} (process : Process I α) :
    Option α :=
  (simulateQ answers (decidingOf I process).run).run

section Answered

variable {answers : QueryImpl (Asks I) Id} {α β : Type}

@[simp] theorem answeredBy_pure (value : α) :
    answeredBy I answers (pure value : Process I α) = some value := by
  simp [answeredBy]

@[simp] theorem answeredBy_exit (which : Ending) :
    answeredBy I answers (exit which : Process I α) = none := by
  simp [answeredBy]

/-- Read as deciding, with what it asks answered, a value or an end is its value, and nothing
at an end. -/
theorem answeredBy_orEnd (outcome : Except Ending α) :
    answeredBy I answers (orEnd outcome : Process I α) = outcome.toOption := by
  cases outcome with
  | ok value => exact answeredBy_pure value
  | error which => exact answeredBy_exit which

/-- **A decision that performs nothing returns the value that it decides**: where it is read as
deciding a value, the process is that value. The other way is `decidingOf_pure`. -/
theorem returns_of_decidingOf {process : Process I α} (only : Effects.Only [] process) {value : α}
    (decides : decidingOf I process = pure value) : process = pure value := by
  obtain ⟨outcome, rfl⟩ := Effects.orEnd_of_only only
  cases outcome with
  | ok found =>
    cases (OracleComp.pure_inj _ _).mp (congrArg OptionT.run decides)
    rfl
  | error which =>
    cases (OracleComp.pure_inj _ _).mp
      (congrArg OptionT.run ((decidingOf_exit which).symm.trans decides))

/-- **A decision that performs nothing returns the value that it gives**, read as deciding with
what it asks answered: where the reading gives a value, the process is that value. The other way
is `answeredBy_pure`. -/
theorem returns_of_answeredBy {process : Process I α} (only : Effects.Only [] process)
    {value : α} (gives : answeredBy I answers process = some value) : process = pure value := by
  obtain ⟨outcome, rfl⟩ := Effects.orEnd_of_only only
  rw [answeredBy_orEnd] at gives
  cases outcome with
  | ok found =>
    cases gives
    rfl
  | error which => cases gives

theorem answeredBy_bind (process : Process I α) (next : α → Process I β) :
    answeredBy I answers (process >>= next) =
      (answeredBy I answers process).bind fun value => answeredBy I answers (next value) := by
  simp only [answeredBy, decidingOf_bind, OptionT.run_bind, Option.elimM, simulateQ_bind]
  generalize simulateQ answers (decidingOf I process).run = first
  cases first with
  | none =>
    show (simulateQ answers (pure none : OracleComp (Asks I) (Option β))).run = none
    simp
  | some value => rfl

end Answered

variable (I) in
/-- The interaction of the public verifier of an export at its naturals, heard through a
reader: the hearing of its public verifiers, and the decision fold read as deciding, with what
it asks answered by a function. A decision that performs an operation other than a query of an
oracle message accepts nothing here: its interaction is a game's matter. -/
def Exported.interaction {Message : Type} (read : Reader I Message)
    (answers : QueryImpl (Asks I) Id) (exported : Exported v) (sizes : List Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
      (Val I.carrier) where
  hearing := publicHearing I read exported.description sizes
  accepts claim transcript output :=
    answeredBy I answers (linkedDecision I exported.description sizes claim transcript) =
      some output

variable (I) in
/-- **The detailed interaction** of the public verifier of an export at its naturals: the
hearing is the run of its public verifiers, which ends with the packet of the wire, the output
claim and the results; it accepts where the decision does on the packet's wire. It is what a
parent reads a child by: a later step of a parent runs on what the child's run returns. The
interaction of the export is this one with the packet erased to its wire
(`Exported.interaction_agree_detailed`). -/
def Exported.detailed {Message : Type} (read : Reader I Message)
    (answers : QueryImpl (Asks I) Id) (exported : Exported v) (sizes : List Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
      (Val I.carrier) where
  hearing claim :=
    hearingOfBy I read (exported.description.run I exported.description.source.signature.verifiers
      (sizes ++ List.range exported.description.source.signature.roles.length)
      (claim :: exported.description.source.signature.verifiers.map fun _ => .tuple []))
  accepts claim packet output :=
    answeredBy I answers
      (linkedDecision I exported.description sizes claim (wireOf packet)) = some output

/-- The interaction of an export and its detailed interaction agree: the same hearing, the
transcript of the one the wire of the other's packet, and the same decision on it. -/
theorem Exported.interaction_agree_detailed {Message : Type} (read : Reader I Message)
    (answers : QueryImpl (Asks I) Id) (exported : Exported v) (sizes : List Nat) :
    (exported.interaction I read answers sizes).Agree
      (exported.detailed I read answers sizes) := by
  have erased : ∀ claim, Hearing.InStep (fun transcript packet => transcript = wireOf packet)
      ((exported.interaction I read answers sizes).hearing claim)
      ((exported.detailed I read answers sizes).hearing claim) := fun claim => by
    change Hearing.InStep _ (publicHearing I read exported.description sizes claim) _
    rw [publicHearing_eq]
    exact Hearing.inStep_map _ wireOf
  refine ⟨fun claim => (erased claim).weaken ?_, fun claim => (erased claim).swap.weaken ?_⟩
  · rintro _ packet rfl output accepted
    exact accepted
  · rintro packet _ rfl output accepted
    exact accepted

theorem answeredBy_map {answers : QueryImpl (Asks I) Id} {α β : Type} (change : α → β)
    (process : Process I α) :
    answeredBy I answers (change <$> process) = change <$> answeredBy I answers process := by
  rw [map_eq_bind_pure_comp, answeredBy_bind]
  cases answeredBy I answers process <;> rfl

end

end Demonstrandum.Source
