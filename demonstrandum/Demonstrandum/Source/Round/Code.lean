module

public import Demonstrandum.Source.Round.Keeps
public import Demonstrandum.Source.Round.Stands
public import Demonstrandum.Source.Follows.Ideal

/-!
# The code of a description as its round

`Round.Code` says that the code of an export at sizes is the round that is read off its
description: the run of its public verifiers is the round's hearing, its decision gives the round's
output claim, and at a claim of its type that output claim is of its type. It speaks of names
alone, for the code knows nothing of what stands behind a handle.

What a caller, a deployment and an author need follows from it and names no step. At every keeping
(`Round.Keeps`) the interaction of the code is in step with the round, and the two accept the same
(`Round.Code.inStep`). With answers given beforehand that is the interaction of an export with no
commitment, and at the payloads heard it is the ideal interaction.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary}

/-- The run of the public verifiers of an export at sizes and a claim, each at the address of its
position and with no witness. -/
abbrev Exported.verifiersRun (I : Interpretation v) (exported : Exported v) (sizes : List Nat)
    (claim : Val I.carrier) : Process I (Val I.carrier) :=
  exported.description.run I exported.description.source.signature.verifiers
    (sizes ++ List.range exported.description.source.signature.roles.length)
    (claim :: exported.description.source.signature.verifiers.map fun _ => .tuple [])

/-- **The code of an export at sizes is the round read off its description.**

- `runs`: the run of the public verifiers is in step with the round's hearing, at every claim, of
  its type or not. It returns the entries of the wire, an output claim and a result of each
  verifier. The output claim is the round's wherever the round gives one, and of the results it says
  how many there are.
- `decides`: on the entries of the wire the decision is the round's, whatever answers its queries.
- `typed`: at a claim of its type the output claim that the round gives is of its type. -/
structure Round.Code (I : Interpretation v) (exported : Exported v) (sizes : List Nat) : Prop where
  runs : ∀ {Message : Type} (read : Reader I Message) (claim : Val I.carrier),
    Hearing.InStep (fun packet values => ∃ output kept,
        packet = .tuple [.tuple (Round.fields Round.byName _ [] values), output, .tuple kept] ∧
        kept.length = exported.description.source.signature.verifiers.length ∧
        ∀ known result, Round.outputAt I known exported.description sizes claim
          (Round.fields Round.byName _ [] values) = pure result → output = result)
      (hearingOfBy I read (exported.verifiersRun I sizes claim))
      (Round.hears (Round.Reading.names read) Round.byName (benchOf I exported.description sizes)
        (Round.scaleOf exported.description sizes)
        (Round.publicView exported.description).body.steps [] [claim])
  decides : ∀ (known : Known I) (claim : Val I.carrier)
    (values : Round.Values I (Name OracleLabel) (Round.wire exported.description sizes)),
    judgedBy I known (linkedDecision I exported.description sizes claim
        (.tuple (Round.fields Round.byName _ [] values))) =
      Round.outputAt I known exported.description sizes claim
        (Round.fields Round.byName _ [] values)
  typed : ∀ (known : Known I) (claim : El I.carrier (Round.claimType exported.description sizes))
    (values : Round.Values I (Name OracleLabel) (Round.wire exported.description sizes)) output,
    Round.outputAt I known exported.description sizes (encode I.carrier _ claim)
        (Round.fields Round.byName _ [] values) = pure output →
      ∃ result, output = encode I.carrier (Round.outputType exported.description sizes) result

end

public section

variable {v : Vocabulary} {I : Interpretation v}

/-- A type of a linked description at the sizes of a run is the type at its bench. -/
theorem Round.scaleOf_type (root : ResolvedDescription) (sizes : List Nat) (indices : List Nat)
    (type : Ty) : (Round.scaleOf root sizes).type indices type =
      type.eval (benchOf I root sizes).naturals (benchOf I root sizes).environment.families
        indices := by
  cases root
  rfl

/-- **A value that a checked description hears is of a type of data**, at every size. -/
theorem Round.isData_of_hear (I : Interpretation v) (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description) {type : Ty}
    (member : .hear type ∈ (Round.publicView exported.description).body.steps) :
    ((Round.scaleOf exported.description sizes).type [] type).isData = true := by
  unfold Round.publicView at member
  cases viewed : exported.description.source.view [] with
  | error _ => rw [viewed] at member; cases member
  | ok view =>
    rw [viewed] at member
    obtain ⟨admitted, -⟩ :=
      (steps_stand (I := I) exported.supported.1 viewed sized).1 type member
    rw [Round.scaleOf_type (I := I)]
    simp only [admits, Bool.and_eq_true] at admitted
    have data := admitted.1.2
    simp only [Core.receive, Core.one, admitsTypes, ofClass, Bool.and_eq_true] at data
    exact data.1.2

/-- The entries of a wire at any naming are entries by names. -/
theorem Round.fields_byName {At : OracleLabel → Type} (name : Round.Naming At) :
    (wire : List Round.Entry) → (before : Handles OracleLabel At) →
    (values : Round.Values I At wire) → (first : Handles OracleLabel (Name OracleLabel)) →
    ∃ named, Round.fields name wire before values = Round.fields Round.byName wire first named
  | [], _, _, _ => ⟨(), rfl⟩
  | .said _ :: rest, before, values, first | .drawn _ :: rest, before, values, first
  | .row _ _ :: rest, before, values, first =>
    have ⟨named, same⟩ := Round.fields_byName name rest before values.2 first
    ⟨(values.1, named), congrArg _ same⟩
  | .committed label :: rest, before, values, first =>
    have ⟨named, same⟩ := Round.fields_byName name rest (before ++ [⟨label, values.1⟩]) values.2
      (first ++ [⟨label, name before label values.1⟩])
    ⟨(name before label values.1, named), congrArg _ same⟩

namespace Round.Code

variable {exported : Exported v} {sizes : List Nat} {At : OracleLabel → Type}
  {Message Inner Kept : Type}

/-- **At what is kept, the code is the round.** The interaction of an export is in step with its
round, where what is kept at the start stands for messages committed before: the transcript of the
one is the entries of the other, what is kept at the end stands for the messages committed then,
the decision gives the round's output claim, and the packet holds it. -/
theorem inStep (code : Round.Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) {read : Reader I Inner}
    {keeping : Keeping I Inner Message Kept} {reading : Round.Reading I Message At}
    {behind : Round.Behind I At} {stands : Kept → Handles OracleLabel At → Prop}
    (keeps : Round.Keeps read keeping reading behind stands) {claim : Val I.carrier × Kept}
    {before : Handles OracleLabel At} (stood : stands claim.2 before) :
    Hearing.InStep (fun packet values => ∃ output kept,
        packet.1 = .tuple [.tuple (Round.fields behind.name _ before values), output,
          .tuple kept] ∧
        kept.length = exported.description.source.signature.verifiers.length ∧
        judgedBy I (keeping.answers packet.2)
            (linkedDecision I exported.description sizes claim.1 (Source.wireOf packet.1)) =
          Round.outputAt I (behind.answers (Round.committed _ before values))
            exported.description sizes claim.1 (Round.fields behind.name _ before values) ∧
        ∀ known result, Round.outputAt I known exported.description sizes claim.1
          (Round.fields behind.name _ before values) = pure result → output = result)
      ((exported.detailedAt I read keeping sizes).hearing claim)
      ((Round.interaction reading behind before exported.description sizes).hearing claim.1) := by
  refine ((code.runs read claim.1).keeping keeping.hears keeping.after claim.2).trans
    (Round.hears_keeping keeps _ (fun _ member => Round.isData_of_hear I exported sized member)
      stood [] [claim.1]) ?_
  rintro ⟨packet, kept⟩ ⟨named, held⟩ values ⟨⟨output, results, same, count, gave⟩, kept_same⟩
    ⟨entries, ended⟩
  dsimp only at same gave kept_same entries ended ⊢
  subst same kept_same
  refine ⟨output, results, congrArg (fun items => Val.tuple [.tuple items, output, .tuple results])
    entries, count, (code.decides _ _ named).trans ?_, fun known value found => gave known value
      ((congrArg (Round.outputAt I known _ _ _) entries).trans found)⟩
  rw [keeps.answers ended]
  exact congrArg (Round.outputAt I _ _ _ _) entries

/-- **At a claim of its type a round accepts an output claim of its type**, the one that its
decision gives. -/
theorem accepts_iff_gives (code : Round.Code I exported sizes)
    (reading : Round.Reading I Message At) (behind : Round.Behind I At)
    (claim : El I.carrier (Round.claimType exported.description sizes))
    (values : Round.Values I At (Round.wire exported.description sizes)) (output : Val I.carrier) :
    (Round.interaction reading behind [] exported.description sizes).accepts
        (encode I.carrier _ claim) values output ↔
      ∃ result, Round.gives behind exported.description sizes claim values = some result ∧
        output = encode I.carrier _ result := by
  unfold Round.gives
  constructor
  · intro accepted
    obtain ⟨named, same⟩ := Round.fields_byName (I := I) behind.name _ [] values []
    have found := accepted
    simp only [Round.interaction] at found
    rw [same] at found
    obtain ⟨result, rfl⟩ := code.typed _ claim named output found
    refine ⟨result, ?_, rfl⟩
    simp only [Round.interaction] at accepted
    rw [accepted]
    exact decode_encode I.carrier _ result
  · rintro ⟨result, found, rfl⟩
    obtain ⟨output, read, decoded⟩ := Option.bind_eq_some_iff.mp found
    have accepted : Round.outputAt I (behind.answers (Round.committed _ [] values))
        exported.description sizes (encode I.carrier _ claim)
          (Round.fields behind.name _ [] values) = pure output :=
      OptionT.ext (Option.join_eq_some_iff.mp read)
    obtain ⟨named, same⟩ := Round.fields_byName (I := I) behind.name _ [] values []
    have found := accepted
    rw [same] at found
    obtain ⟨other, rfl⟩ := code.typed _ claim named output found
    rw [decode_encode] at decoded
    cases decoded
    exact accepted

end Round.Code

end

end Demonstrandum.Source
