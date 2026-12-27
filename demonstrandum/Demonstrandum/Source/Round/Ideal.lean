module

public import Demonstrandum.Source.Round.Record
public import Demonstrandum.Source.Opening
public import Demonstrandum.Bridge.Opening.Names

/-!
# A round whose messages are committed, at the ideal game

An author of a description that commits to messages speaks of their payloads. So the round that
the author's part is about has a payload behind each handle (`Round.atPayloads`), and its values
are the payloads, the values said and the challenges.

Where the code of the description is its round (`Round.Code`), the ideal interaction of the export
at names is inside that round (`Round.Code.ideal_inside`), by the library's rule for a part
(`Exported.ideal_inside`). So the author's evidence for the round is evidence for the ideal
interaction, with the same error (`Round.Code.idealExport`), and what holds at the ends of the round
holds at the ends of the ideal interaction (`Round.Code.closes`). The ideal interaction has the
blocks of the round (`Round.Code.ideal_blocks`). These are what the route of a deployment takes
(`Demonstrandum.Source.authorRoute`), so **an author's part is a route** (`Round.Argument.route`),
whose claims are the valid ones, where every output claim holds.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Plain : Type} {Payload : OracleLabel → Type}

/-- **The round of a description at payloads**: it hears a commitment where the code does, and the
payload of a message stands behind its handle. The salts of the messages are not read. -/
abbrev atPayloads (Salt : OracleLabel → Type)
    (hears : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (root : ResolvedDescription) (sizes : List Nat) :
    Interaction (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf v) (CoinOf I)
      (Val I.carrier) (Values I Payload (wire root sizes)) (Val I.carrier) :=
  interaction (Reading.payloads Salt hears) (Behind.payloads read) [] root sizes

/-- A round as a part of a larger description: its claim comes with what is kept, which it does not
read. -/
abbrev part {Message : Type} {At : OracleLabel → Type} (reading : Reading I Message At)
    (behind : Behind I At) (root : ResolvedDescription) (sizes : List Nat) (Kept : Type) :
    Part I Message (Val I.carrier × Kept) (Values I At (wire root sizes)) (Val I.carrier) :=
  (interaction reading behind [] root sizes).inFrame Prod.fst fun _ _ output => output

/-- The output claim that a round gives, where it gives one. -/
def outputClaim {At : OracleLabel → Type} (behind : Behind I At) (root : ResolvedDescription)
    (sizes : List Nat) (claim : Val I.carrier) (values : Values I At (wire root sizes)) :
    Val I.carrier :=
  (outputAt I (behind.answers (committed _ [] values)) root sizes claim
    (fields behind.name _ [] values)).run.join.getD (.tuple [])

/-! ## The reader at chunks -/

/-- **At chunks a handle is heard from a commitment alone.** -/
theorem hearsHandles_heardChunk (I : Interpretation v) (profile : Nat) :
    HearsHandles (heardChunk I profile) := by
  intro label heard value found
  cases heard with
  | plain chunk =>
    rw [heardChunk_handle I profile label _ (by simp [Heard.kind])] at found
    cases found
  | oracle other name =>
    by_cases same : other = label
    · subst same
      have named := (decode_encode I.carrier (handleOf other) ⟨name⟩).symm.trans found
      cases named
      rfl
    · rw [heardChunk_handle I profile label _ (by simpa [Heard.kind] using same)] at found
      cases found

/-- **At chunks a value that is no handle is heard from a plain chunk alone.** -/
theorem hearsPlain_heardChunk (I : Interpretation v) (profile : Nat) :
    HearsPlain (heardChunk I profile) := by
  intro type heard value other found
  cases heard with
  | plain chunk => exact ⟨chunk, rfl⟩
  | oracle label name =>
    have read : decode I.carrier type (.handle label.kind label.naturals label.types name) =
      some value := found
    exact absurd (decode_handle type (by rw [read]; rfl)) (other label)

namespace Code

variable {exported : Exported v} {sizes : List Nat}
  {hears : Reader I (Heard Plain OracleLabel (Name OracleLabel))}
  {read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label}

/-- **What the library asks of a part, of the round at payloads**: the interaction of the export at
the payloads heard, from an empty table, is in step with the round, and what the one accepts the
other accepts. -/
theorem ideal_inStep (code : Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) (handles : HearsHandles hears)
    (plain : HearsPlain hears) (Salt : OracleLabel → Type) (claim : Val I.carrier) :
    Hearing.InStep (fun packet values =>
        ∀ output, (exported.detailedAt I hears (payloadsHeard Plain Salt read) sizes).accepts
            (claim, []) packet output →
          (part (Reading.payloads Salt hears) (Behind.payloads read) exported.description sizes
            (Handles OracleLabel (Salted Salt Payload))).accepts (claim, []) values
              (outputClaim (Behind.payloads read) exported.description sizes claim values) ∧
            output.1 = outputClaim (Behind.payloads read) exported.description sizes claim values)
      ((exported.detailedAt I hears (payloadsHeard Plain Salt read) sizes).hearing (claim, []))
      ((part (Reading.payloads Salt hears) (Behind.payloads read) exported.description sizes
        (Handles OracleLabel (Salted Salt Payload))).hearing (claim, [])) := by
  refine (code.inStep sized (keeps_payloads handles plain read) (claim := (claim, []))
    (before := []) rfl).weaken ?_
  rintro packet values ⟨_, _, _, _, judged, -⟩ output ⟨accepted, -⟩
  have found := judged.symm.trans accepted
  have same : outputClaim (Behind.payloads read) exported.description sizes claim values =
      output.1 := by
    unfold outputClaim
    rw [found]
    rfl
  exact ⟨⟨output.1, found, same⟩, same.symm⟩

/-- **The ideal interaction of an export is inside its round at payloads.** -/
theorem ideal_inside (code : Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) (handles : HearsHandles hears)
    (plain : HearsPlain hears) (Salt : OracleLabel → Type) :
    ((exported.names I hears sizes).ideal Salt read).Inside
      (((part (Reading.payloads Salt hears) (Behind.payloads read) exported.description sizes
        (Handles OracleLabel (Salted Salt Payload))).observed
          (fun claim => outputClaim (Behind.payloads read) exported.description sizes claim.1)
          id).inFrame
            (fun claim => (claim, [])) fun _ _ output => output) :=
  Exported.ideal_inside Salt hears read fun claim =>
    code.ideal_inStep sized handles plain Salt claim

variable [∀ type, SampleableType (CoinOf I type)] {Witness Given : Type}
  {relationIn : Val I.carrier → Witness → Prop} {relationOut : Val I.carrier → Given → Prop}

/-- **An author's evidence for the round is evidence for the ideal interaction.** -/
noncomputable def idealExport (code : Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) (handles : HearsHandles hears)
    (plain : HearsPlain hears) (Salt : OracleLabel → Type)
    (evidence : Export (atPayloads Salt hears read exported.description sizes) relationIn
      relationOut) :
    Export ((exported.names I hears sizes).ideal Salt read) relationIn relationOut :=
  Exported.idealExport Salt hears read
    ((evidence.inFrame Prod.fst (fun _ _ output => output) (fun _ after => after)
      (fun _ _ _ _ _ _ => rfl) (fun _ (_ : Unit) => True) relationOut (fun given => ((), given))
      (fun _ _ _ _ _ _ _ holds => ⟨trivial, holds⟩)).changeInput
        (relationOther := fun claim => relationIn claim.1) (fun _ witness => witness.2)
        fun _ _ holds => holds.2)
    (code.ideal_inside sized handles plain Salt)

/-- Its error is the author's. -/
theorem idealExport_error (code : Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) (handles : HearsHandles hears)
    (plain : HearsPlain hears) (Salt : OracleLabel → Type)
    (evidence : Export (atPayloads Salt hears read exported.description sizes) relationIn
      relationOut) (claim : Val I.carrier)
    (path : Path (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf v) (CoinOf I)) :
    (code.idealExport sized handles plain Salt evidence).error claim path =
      evidence.error claim path := rfl

omit [∀ type, SampleableType (CoinOf I type)] in
/-- **Where acceptance of the round closes a relation, acceptance of the ideal interaction
does.** -/
theorem closes (code : Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) (handles : HearsHandles hears)
    (plain : HearsPlain hears) (Salt : OracleLabel → Type)
    (closed : Closes (atPayloads Salt hears read exported.description sizes) relationOut) :
    Closes ((exported.names I hears sizes).ideal Salt read) relationOut := by
  intro claim path packet output reached accepted
  obtain ⟨values, found, holds⟩ :=
    (code.ideal_inside sized handles plain Salt claim).swap.endAt path reached
  obtain ⟨_, ⟨⟨_, given, rfl⟩, rfl⟩, rfl⟩ := holds output accepted
  exact closed claim path values _ found given

omit [∀ type, SampleableType (CoinOf I type)] in
/-- **The ideal interaction has at most the blocks of the wire**, at every salt. -/
theorem ideal_blocks (code : Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) (handles : HearsHandles hears)
    (plain : HearsPlain hears) (Salt : OracleLabel → Type) (claim : Val I.carrier) :
    (((exported.names I hears sizes).ideal Salt read).hearing claim).blocksAtMost
      (blocks false (wire exported.description sizes)) := by
  rw [Exported.ideal_hearing]
  exact (code.ideal_inStep (read := read) sized handles plain Salt claim).blocksAtMost
    (hears_blocks _ _ _)

end Code

/-! ## An author's part as a route -/

section Route

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {Com Evidence : OracleLabel → Type}
  [DecidableEq Plain] [DecidableEq (Val I.carrier)]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (CoinOf I type)] {exported : Exported v} {sizes : List Nat}
  {hears : Reader I (Heard Plain OracleLabel (Name OracleLabel))}
  {valid : El I.carrier (claimType exported.description sizes) → Prop}
  {holds : El I.carrier (outputType exported.description sizes) → Prop}

/-- **The route from the ideal game of an export, from its author's part**: no player wins at a
claim that reads at its type and is not valid but with the errors of the author's blocks. It is
the library's route (`Demonstrandum.Source.authorRoute`), with each of its premises given: that
acceptance closes the output relation, where every output claim holds; the number of blocks, read
off the wire; and the bound on an error. -/
noncomputable def Argument.route
    (provider : Opening.Rules prim Com Payload (QueryPosition I) (AnswerOf I) Evidence)
    (drawing : Drawing (CoinTypeOf v) (CoinOf I))
    (argument : Argument (Behind.payloads provider.read) exported.description sizes valid holds)
    (code : Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) (handles : HearsHandles hears)
    (plain : HearsPlain hears) (closed : ∀ output, holds output) {largest : ENNReal}
    (within : argument.errors.Within largest) :
    Route ((exported.names I hears sizes).idealGame Com provider.read drawing
      (fun claim => ∃ witness, reads I _ valid claim witness)) [] :=
  authorRoute (relationOut := reads I _ holds) provider drawing
    (code.idealExport sized handles plain Unsalted
      (argument.export code (Reading.payloads Unsalted hears)))
    (code.closes sized handles plain Unsalted fun _ _ _ _ _ _ =>
      ⟨(), fun output _ => closed output⟩)
    (blocks false (wire exported.description sizes))
    (code.ideal_blocks sized handles plain Com) largest
    fun claim path =>
      argument.export_error_le code (Reading.payloads Unsalted hears) within claim path

end Route

end

end Demonstrandum.Source.Round
