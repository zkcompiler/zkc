module

public import Demonstrandum.Source.Follows.Root
public import Demonstrandum.Theory.Compose.Decided
public import Demonstrandum.Theory.Compose.Frame

/-!
# The ideal interaction of an export, by the rules

At the payloads heard (`payloadsHeard`), from none, the interaction of an export at what is kept is
the ideal interaction of the export's programs at names, which reads the payloads by position in
the table of the whole run (`Exported.ideal_hearing`, `Exported.ideal_accepts`). The two agree
(`Exported.agree_ideal`), once for every export.

So evidence is owed of the part that the steps of an export follow. Where the part is in step with
the interaction from an empty table, the ideal interaction is inside it (`Exported.ideal_inside`),
and an export of the part is one of the ideal interaction (`Exported.idealExport`), with the part's
error (`Exported.idealExport_error`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v}

section Ideal

variable {Label : Type} [DecidableEq Label] {Salt Payload Position Reply : Label → Type}
  (read : (label : Label) → Payload label → Position label → Reply label)
  (table : Handles Label (Salted Salt Payload))

/-- A computation whose queries are at names, asked by position in a table and read at the
payloads there, gives what it gives where the table answers what it holds. -/
theorem simulateQ_byPosition {α : Type}
    (computation : OracleComp (Queries Label (Name Label) Position Reply) α) :
    (simulateQ (reads read) (simulateQ (byPosition (Reply := Reply) table) computation).run).run =
      simulateQ (tableAnswers read table) computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind asked rest ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
      id_map, OptionT.run_bind, Option.elimM]
    simp only [tableAnswers, byPosition]
    cases found : table[asked.2.1]? with
    | none => simp
    | some held =>
      obtain ⟨label, salt, payload⟩ := held
      by_cases same : label = asked.1
      · subst same
        simp only [reads, dite_true]
        exact ih _
      · simp [same]

/-- A decision asked by position in a table of payloads gives a value exactly where the table's
partial answers give it. -/
theorem decideWith_byPosition {α : Type}
    (decision : OptionT (OracleComp (Queries Label (Name Label) Position Reply)) α)
    (output : α) :
    (simulateQ (reads read) (decideWith (byPosition table) decision).run).run = some output ↔
      simulateQ (tableAnswers read table) decision.run = some (some output) := by
  rw [← simulateQ_byPosition]
  simp only [decideWith, OptionT.run_mk, simulateQ_map]
  exact Option.join_eq_some_iff

end Ideal

variable (I) in
/-- The interaction at names of an export: the run of its public verifiers heard through a
reader, and its decision on the packet's wire, read as deciding. -/
def Exported.names {Plain : Type} (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
    (exported : Exported v) (sizes : List Nat) :
    NamedInteraction Plain OracleLabel (CoinTypeOf v) (CoinOf I) (QueryPosition I) (AnswerOf I)
      (Val I.carrier) (Val I.carrier) (Val I.carrier) where
  hearing claim := hearingOfBy I read
    (exported.description.run I exported.description.source.signature.verifiers
      (sizes ++ List.range exported.description.source.signature.roles.length)
      (claim :: exported.description.source.signature.verifiers.map fun _ => .tuple []))
  decision claim packet :=
    decidingOf I (linkedDecision I exported.description sizes claim (wireOf packet))

section Export

variable {Transcript After : Type} {Plain : Type} (Salt : OracleLabel → Type)
  {Payload : OracleLabel → Type}
  (hears : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
  (exported : Exported v) (sizes : List Nat)

/-- **The hearing at the payloads heard is the ideal hearing.** -/
theorem Exported.ideal_hearing (claim : Val I.carrier) :
    ((exported.names I hears sizes).ideal Salt read).hearing claim =
      (exported.detailedAt I hears (payloadsHeard Plain Salt read) sizes).hearing (claim, []) :=
  (keeping_payloadsHeard read _ []).symm

/-- **The acceptance at the payloads heard is the ideal acceptance.** -/
theorem Exported.ideal_accepts (claim output : Val I.carrier)
    (packet : Val I.carrier × Handles OracleLabel (Salted Salt Payload)) :
    ((exported.names I hears sizes).ideal Salt read).accepts claim packet output ↔
      (exported.detailedAt I hears (payloadsHeard Plain Salt read) sizes).accepts (claim, [])
        packet (output, packet.2) := by
  refine (decideWith_byPosition read packet.2 _ output).trans ?_
  exact ⟨fun found => ⟨OptionT.ext found, rfl⟩, fun found => congrArg OptionT.run found.1⟩

/-- **The ideal interaction is the one at the payloads heard**, from a table that is empty. -/
theorem Exported.agree_ideal :
    ((exported.names I hears sizes).ideal Salt read).Agree
      ((exported.detailedAt I hears (payloadsHeard Plain Salt read) sizes).inFrame
        (fun claim => (claim, [])) fun _ _ output => output.1) := by
  refine Interaction.agree_of_agreeAt fun claim => ⟨?_, ?_⟩
  · unfold Interaction.InsideAt
    rw [Exported.ideal_hearing]
    refine (Hearing.InStep.refl _).weaken ?_
    rintro packet _ rfl output accepted
    exact ⟨_, (Exported.ideal_accepts Salt hears read exported sizes claim output packet).mp
      accepted, rfl⟩
  · unfold Interaction.InsideAt
    rw [Exported.ideal_hearing]
    refine (Hearing.InStep.refl _).weaken ?_
    rintro packet _ rfl output ⟨given, accepted, rfl⟩
    exact (Exported.ideal_accepts Salt hears read exported sizes claim given.1 packet).mpr
      ⟨accepted.1, rfl⟩

variable {exported sizes}
  {part : Part I (Heard Plain OracleLabel (Salted Salt Payload))
    (Val I.carrier × Handles OracleLabel (Salted Salt Payload)) Transcript After}
  {next : Val I.carrier × Handles OracleLabel (Salted Salt Payload) → Transcript → After}
  {gives : After → Val I.carrier}

/-- **The ideal interaction is inside a part** that the interaction at the payloads heard is in
step with from an empty table, closed by what the part gives: where the one accepts the other
does, with that output. -/
theorem Exported.ideal_inside
    (inStep : ∀ claim : Val I.carrier, Hearing.InStep (fun packet transcript =>
        ∀ output, (exported.detailedAt I hears (payloadsHeard Plain Salt read) sizes).accepts
            (claim, []) packet output →
          part.accepts (claim, []) transcript (next (claim, []) transcript) ∧
            output.1 = gives (next (claim, []) transcript))
      ((exported.detailedAt I hears (payloadsHeard Plain Salt read) sizes).hearing (claim, []))
      (part.hearing (claim, []))) :
    ((exported.names I hears sizes).ideal Salt read).Inside
      ((part.observed next gives).inFrame (fun claim => (claim, [])) fun _ _ output => output) := by
  refine (Exported.agree_ideal Salt hears read exported sizes).1.trans fun claim => ?_
  refine (inStep claim).weaken ?_
  rintro packet transcript carries _ ⟨output, accepted, rfl⟩
  exact ⟨_, carries output accepted, rfl⟩

/-- **Evidence for a part is evidence for the ideal interaction** that is inside it: at relations
of the claim and of the output claim alone, for the table of the claim is empty. -/
noncomputable def Exported.idealExport [∀ type, SampleableType (CoinOf I type)]
    {Witness Given : Type} {relationIn : Val I.carrier → Witness → Prop}
    {relationOut : Val I.carrier → Given → Prop}
    (evidence : Export part (fun claim => relationIn claim.1)
      (fun after => relationOut (gives after)))
    (inside : ((exported.names I hears sizes).ideal Salt read).Inside
      ((part.observed next gives).inFrame (fun claim => (claim, [])) fun _ _ output => output)) :
    Export ((exported.names I hears sizes).ideal Salt read) relationIn relationOut :=
  ((Export.inFrame (evidence.observed next gives relationOut (fun _ given => given)
      fun _ _ holds => holds) (fun claim : Val I.carrier => (claim, [])) (fun _ _ output => output)
    (fun _ after => after) (fun _ _ _ _ _ _ => rfl) (fun _ (_ : Unit) => True) relationOut
    (fun given => ((), given)) (fun _ _ _ _ _ _ _ holds => ⟨trivial, holds⟩)).changeInput
      (fun _ witness => witness.2) fun _ _ holds => holds.2).ofInside inside

/-- The error there is the part's, at the claim with an empty table. -/
theorem Exported.idealExport_error [∀ type, SampleableType (CoinOf I type)]
    {Witness Given : Type} {relationIn : Val I.carrier → Witness → Prop}
    {relationOut : Val I.carrier → Given → Prop}
    (evidence : Export part (fun claim => relationIn claim.1)
      (fun after => relationOut (gives after)))
    (inside : ((exported.names I hears sizes).ideal Salt read).Inside
      ((part.observed next gives).inFrame (fun claim => (claim, [])) fun _ _ output => output))
    (claim : Val I.carrier)
    (path : Path (Heard Plain OracleLabel (Salted Salt Payload)) (CoinTypeOf v) (CoinOf I)) :
    (Exported.idealExport Salt hears read evidence inside).error claim path =
      evidence.error (claim, []) path := rfl

end Export

end

end Demonstrandum.Source
