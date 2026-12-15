module

public import Demonstrandum.Source.Ties
public import Demonstrandum.Theory.Compose.Export

/-!
# What a description exports

What a library exports is its checked description: a linked description in hand with its
typing, in the class that the folds cover (`Exported`). The rest is computed from it: the
hearing of its public verifier (the fold of its hearer, `publicHearing`), its decision (the
decision fold, `linkedDecision`), which is a process that may perform the operations of its
interface, and, where what the decision asks is answered by a function, its interaction
(`Exported.interaction`), which the evidence of each property is stated over.

A call is the sequence: the hearing of a call is the hearing of the linked child's hearer, bound
to what follows, by the definition of the fold. A loop is the iteration of its body's block, each
round from its frame (`Demonstrandum.Source.Loop`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The base of an export -/

/-- **What a library exports**: a linked description in hand with its typing, in the class that
the folds cover. -/
structure Exported (v : Vocabulary) where
  /-- The linked description. -/
  description : ResolvedDescription
  /-- It is typed jointly and its public verifier has a hearer. -/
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
reader: the fold of its hearer, and the decision fold read as deciding, with what it asks
answered by a function. A decision that performs an operation other than a query of an oracle
message accepts nothing here: its interaction is a game's matter. -/
def Exported.interaction {Message : Type} (read : Reader I Message)
    (answers : QueryImpl (Asks I) Id) (exported : Exported v) (sizes : List Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
      (Val I.carrier) where
  hearing := publicHearing I read exported.description sizes
  accepts claim transcript output :=
    answeredBy I answers (linkedDecision I exported.description sizes claim transcript) =
      some output

/-- The empty tuple as the default universal value: an instance only where a module opens it, as
this one does for the output function of an export. -/
abbrev emptyTupleDefault {carrier : Key → Type} : Inhabited (Val carrier) := ⟨.tuple []⟩

attribute [local instance] emptyTupleDefault

/-- The output function of an export: the output that its decision gives, read as deciding with
what it asks answered, and the default value where it gives none; with it, rounds of the export
accept the outputs of the decision in order (`Interaction.iterate_accepts_fold`). -/
def Exported.output (answers : QueryImpl (Asks I) Id) (exported : Exported v)
    (sizes : List Nat) (claim transcript : Val I.carrier) : Val I.carrier :=
  (answeredBy I answers (linkedDecision I exported.description sizes claim transcript)).getD
    default

theorem answeredBy_map {answers : QueryImpl (Asks I) Id} {α β : Type} (change : α → β)
    (process : Process I α) :
    answeredBy I answers (change <$> process) = change <$> answeredBy I answers process := by
  rw [map_eq_bind_pure_comp, answeredBy_bind]
  cases answeredBy I answers process <;> rfl

end

end Demonstrandum.Source
