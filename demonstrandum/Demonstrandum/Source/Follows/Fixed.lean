module

public import Demonstrandum.Source.Follows.CallLoop
public import Demonstrandum.Theory.Compose.Frame

/-!
# The rules at answers fixed beforehand

A description whose decision asks nothing that it heard as a message is read at answers fixed
beforehand (`fixedAnswers`), where nothing is kept. Its claims are values
(`Exported.detailed`), and the claims of the rules are values with nothing kept. This module
carries what is known of an export at values to the rules and back, once for every export:

- a check that passes exactly where a condition holds judges it (`judges_fixed`), and a decision is
  settled at every claim (`Exported.settledAt_fixed`);
- an output claim selected at values is selected (`Exported.selects_fixed`);
- the interaction at values agrees with the one at what is kept (`Exported.agree_fixed`);
- an export at values is one at values with nothing kept (`Exported.exportFixed`), with the same
  error (`Exported.exportFixed_error`), and an export of a part comes back to values
  (`Export.unkept`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **At answers fixed beforehand the interaction is the detailed one**: the same hearing and
the same acceptance. -/
theorem Exported.detailed_agree_fixed {Message : Type} (read : Reader I Message)
    (answers : QueryImpl (Asks I) Id) (exported : Exported v) (sizes : List Nat)
    (claim : Val I.carrier) :
    Hearing.InStep (fun packet kept => kept = (packet, ()) ∧
        ∀ output, (exported.detailed I read answers sizes).accepts claim packet output ↔
          (exported.detailedAt I read (fixedAnswers Message answers) sizes).accepts (claim, ())
            kept (output, ()))
      ((exported.detailed I read answers sizes).hearing claim)
      ((exported.detailedAt I read (fixedAnswers Message answers) sizes).hearing (claim, ())) := by
  simp only [Exported.detailedAt, Exported.detailed]
  rw [keeping_fixedAnswers]
  refine (Hearing.inStep_map _ _).swap.weaken ?_
  rintro packet _ rfl
  refine ⟨rfl, fun output => ?_⟩
  rw [judgedBy_fixedAnswers]
  constructor
  · intro found
    exact ⟨OptionT.ext (congrArg some found), trivial⟩
  · rintro ⟨found, -⟩
    have inside : some _ = some (some output) := congrArg OptionT.run found
    exact Option.some.inj inside

variable {Message : Type} (read : Reader I Message)
  (answers : QueryImpl (Asks I) Id) (exported : Exported v) (sizes : List Nat)

variable {exported sizes} in
/-- A check that passes at answers fixed beforehand exactly where a condition holds judges it: a
reading there is always settled. -/
theorem judges_fixed {process : Process I Unit} {accepts : Prop} (kept : Unit)
    (same : answeredBy I answers process = some () ↔ accepts) :
    Judges (judgedBy I ((fixedAnswers Message answers).answers kept) process) accepts () := by
  rw [judgedBy_fixedAnswers]
  refine ⟨fun holds => OptionT.ext (congrArg some (same.mpr holds)), fun fails => ?_⟩
  cases found : answeredBy I answers process with
  | none => rfl
  | some value => exact absurd (same.mp found) fails

/-- A decision at answers fixed beforehand is settled. -/
theorem Exported.settledAt_fixed (claim : Val I.carrier × Unit) :
    exported.SettledAt I read (fixedAnswers Message answers) sizes claim := by
  intro path packet _
  rw [judgedBy_fixedAnswers]
  exact Option.some_ne_none _

/-- The interaction at what is kept hears what the one at values does, with nothing kept. -/
theorem Exported.hearing_fixed (claim : Val I.carrier × Unit) :
    (exported.detailedAt I read (fixedAnswers Message answers) sizes).hearing claim =
      ((exported.detailed I read answers sizes).hearing claim.1).map fun packet => (packet, ()) :=
  keeping_fixedAnswers answers _ _

/-- At an end that a path reaches at answers fixed beforehand, the detailed interaction reaches
the packet, and accepts there what the interaction at what is kept accepts. -/
theorem Exported.reached_fixed {claim : Val I.carrier × Unit}
    {path : Path Message (CoinTypeOf v) (CoinOf I)} {packet : Val I.carrier × Unit}
    (reached : ((exported.detailedAt I read (fixedAnswers Message answers) sizes).hearing
      claim).advance path = some (.done packet)) :
    ((exported.detailed I read answers sizes).hearing claim.1).advance path =
        some (.done packet.1) ∧
      ∀ output, (exported.detailedAt I read (fixedAnswers Message answers) sizes).accepts claim
        packet output ↔ (exported.detailed I read answers sizes).accepts claim.1 packet.1
          output.1 := by
  obtain ⟨found, along, rfl, accepts⟩ :=
    (Exported.detailed_agree_fixed read answers exported sizes claim.1).endAt path reached
  exact ⟨along, fun output => (accepts output.1).symm⟩

/-- An export that selects its output claim selects it, with nothing kept. -/
theorem Exported.selects_fixed
    (selects : (exported.detailed I read answers sizes).Selects fun _ packet => outputOf packet) :
    (exported.detailedAt I read (fixedAnswers Message answers) sizes).Selects
      fun _ packet => claimAfter packet := by
  intro claim path packet result reached accepted
  obtain ⟨along, accepts⟩ := Exported.reached_fixed read answers exported sizes reached
  exact Prod.ext (selects claim.1 path packet.1 result.1 along ((accepts result).mp accepted)) rfl

/-- An interaction at values with nothing kept, at values: started with nothing kept, and closed
by its value. -/
abbrev _root_.Demonstrandum.Interaction.unkept {Transcript : Type}
    (part : Part I Message (Val I.carrier × Unit) Transcript (Val I.carrier × Unit)) :
    Part I Message (Val I.carrier) Transcript (Val I.carrier) :=
  part.inFrame (fun claim => (claim, ())) fun _ _ output => output.1

/-- What a part closed by an observation hears at values. -/
theorem _root_.Demonstrandum.Interaction.unkept_hearing {Transcript After : Type}
    (part : Part I Message (Val I.carrier × Unit) Transcript After)
    (next : Val I.carrier × Unit → Transcript → After) (gives : After → Val I.carrier × Unit)
    (claim : Val I.carrier) :
    (part.observed next gives).unkept.hearing claim = part.hearing (claim, ()) := rfl

/-- Interactions that agree at a claim with nothing kept agree there at values. -/
theorem _root_.Demonstrandum.Interaction.AgreeAt.unkept {First Second : Type}
    {part : Part I Message (Val I.carrier × Unit) First (Val I.carrier × Unit)}
    {other : Part I Message (Val I.carrier × Unit) Second (Val I.carrier × Unit)}
    {claim : Val I.carrier} (agree : part.AgreeAt (claim, ()) other) :
    part.unkept.AgreeAt claim other.unkept :=
  ⟨agree.1.weaken fun _ _ inside _ ⟨output, accepted, same⟩ =>
      ⟨output, inside output accepted, same⟩,
    agree.2.weaken fun _ _ inside _ ⟨output, accepted, same⟩ =>
      ⟨output, inside output accepted, same⟩⟩

/-- **The interaction at values agrees with the one at what is kept**, from the claim with nothing
kept. -/
theorem Exported.agree_fixed :
    (exported.detailed I read answers sizes).Agree
      (exported.detailedAt I read (fixedAnswers Message answers) sizes).unkept := by
  refine Interaction.agree_of_agreeAt fun claim => ?_
  have inStep := Exported.detailed_agree_fixed read answers exported sizes claim
  refine ⟨inStep.weaken ?_, inStep.swap.weaken ?_⟩
  · rintro packet _ ⟨rfl, accepts⟩ output accepted
    exact ⟨(output, ()), (accepts output).mp accepted, rfl⟩
  · rintro _ packet ⟨rfl, accepts⟩ _ ⟨output, accepted, rfl⟩
    exact (accepts output.1).mpr accepted

variable [∀ type, SampleableType (CoinOf I type)] {Witness Given : Type}
  {relationIn : Val I.carrier → Witness → Prop} {relationOut : Val I.carrier → Given → Prop}

/-- **An export at values is one at values with nothing kept.** -/
noncomputable def Exported.exportFixed
    (evidence : Export (exported.detailed I read answers sizes) relationIn relationOut) :
    Export (exported.detailedAt I read (fixedAnswers Message answers) sizes)
      (fun claim => relationIn claim.1) (fun output => relationOut output.1) :=
  (((Export.inFrame evidence (Prod.fst : Val I.carrier × Unit → Val I.carrier)
    (fun _ _ output => (output, ())) (fun _ after => after.1) (fun _ _ _ _ _ _ => rfl)
    (fun _ (_ : Unit) => True) (fun after witness => relationOut after.1 witness)
    (fun witness => ((), witness)) (fun _ _ _ _ _ _ _ holds => ⟨trivial, holds⟩)).ofInside
      (inner := exported.detailedAt I read (fixedAnswers Message answers) sizes)
      fun claim => by
        refine (Exported.detailed_agree_fixed read answers exported sizes claim.1).swap.weaken ?_
        rintro _ packet ⟨rfl, accepts⟩ output accepted
        exact ⟨output.1, (accepts output.1).mpr accepted, rfl⟩).changeInput
    (fun _ witness => witness.2) fun _ _ holds => holds.2)

/-- An export of a part at values with nothing kept is one of the part at values. -/
noncomputable def _root_.Demonstrandum.Export.unkept {Transcript : Type}
    {part : Part I Message (Val I.carrier × Unit) Transcript (Val I.carrier × Unit)}
    (evidence : Export part (fun claim => relationIn claim.1)
      (fun output => relationOut output.1)) :
    Export part.unkept relationIn relationOut :=
  (Export.inFrame evidence (fun claim : Val I.carrier => (claim, ())) (fun _ _ output => output.1)
    (fun _ after => (after, ())) (fun _ _ _ _ _ _ => rfl) (fun _ (_ : Unit) => True) relationOut
    (fun witness => ((), witness)) (fun _ _ _ _ _ _ _ holds => ⟨trivial, holds⟩)).changeInput
      (fun _ witness => witness.2) fun _ _ holds => holds.2

/-- The error of an export with nothing kept is the export's. -/
theorem Exported.exportFixed_error
    (evidence : Export (exported.detailed I read answers sizes) relationIn relationOut)
    (claim : Val I.carrier × Unit) (path : Path Message (CoinTypeOf v) (CoinOf I)) :
    (exported.exportFixed read answers sizes evidence).error claim path =
      evidence.error claim.1 path := rfl

end

end Demonstrandum.Source
