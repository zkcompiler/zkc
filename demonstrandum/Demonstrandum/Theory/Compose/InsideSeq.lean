module

public import Demonstrandum.Theory.Compose.Inside

/-!
# Sequences and rounds, one inside the other

Two sequences are compared part by part. At a claim, the first part of one inside the first part
of the other, both output functions selecting the accepted output: at an end of the first part
at which it accepts, the two output functions give the same claim, and the second parts are
compared there; at an end at which it accepts nothing, the whole accepts nothing on either side,
and all that is asked is that the two second parts hear alike from there, at the claims that
the two output functions give, whatever they are (`Interaction.InsideAt.seq`). So a second part
needs to agree only at the claims that the first part's accepted outputs reach, which is how a
part that agrees only at some claims, as a call does at the frames where the hearer's and the
decision's claim are one value, is put into a sequence.

The same rule both ways is agreement at a claim (`Interaction.AgreeAt.seq`), and an output
function of the second part fixed by acceptance gives one of the sequence
(`Interaction.Fixes.seq`). From it: the rule for one inside the other at every claim
(`Interaction.Inside.seq`); three interactions in sequence, either way round
(`Interaction.seq_assoc_agree`); for parts
that agree, sequences that agree exactly where the second parts hear alike at every end of the
first part at which it accepts nothing (`Interaction.Agree.seq_iff`); for output functions that
are equal at the two ends that one path reaches, with no selection (`Interaction.Agree.seq`),
and so one first part followed by second parts that agree (`Interaction.Agree.seq_after`);
and rounds of bodies that agree, at output functions equal at such ends
(`Interaction.Agree.iterate`). The shape of a sequence is the shape of its first part followed by
the shapes of its second part (`Interaction.seq_shape`).

The output function matters at the ends at which the first part accepts nothing: two sequences
whose outputs differ only there accept the same paths with the same outputs, and they agree only
where the second parts hear alike from both outputs.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  {Claim First Second Third Fourth Middle Output : Type}
  {before : Interaction Message CoinType Coin Claim First Middle}
  {beforeOther : Interaction Message CoinType Coin Claim Second Middle}
  {after : Interaction Message CoinType Coin Middle Third Output}
  {afterOther : Interaction Message CoinType Coin Middle Fourth Output}
  {output : Claim → First → Middle} {outputOther : Claim → Second → Middle}

/-- Where a path reaches an end of the first part, the sequence stands at the second part from
the claim that the output function gives there. -/
theorem Interaction.seq_advance_done {claim : Claim} {path : Path Message CoinType Coin}
    {heard : First} (reached : (before.hearing claim).advance path = some (.done heard)) :
    ((before.seq output after).hearing claim).advance path =
      some ((after.hearing (output claim heard)).map fun later => (heard, later)) := by
  simp only [Interaction.seq]
  rw [Hearing.advance_bind_of_advance _ _ reached]
  rfl

/-- **The shape of a sequence**: first parts in step, at one claim or two, and second parts of
the same shape from the two ends that one path reaches, give sequences of the same shape. -/
theorem Interaction.seq_shape {claim claimOther : Claim} {related : First → Second → Prop}
    (first : Hearing.InStep related (before.hearing claim) (beforeOther.hearing claimOther))
    (last : ∀ path heard heardOther, (before.hearing claim).advance path = some (.done heard) →
      (beforeOther.hearing claimOther).advance path = some (.done heardOther) →
      (after.hearing (output claim heard)).shape =
        (afterOther.hearing (outputOther claimOther heardOther)).shape) :
    ((before.seq output after).hearing claim).shape =
      ((beforeOther.seq outputOther afterOther).hearing claimOther).shape := by
  refine Hearing.InStep.shape_eq (related := fun _ _ => True) ?_
  simp only [Interaction.seq]
  refine first.reached.bind fun heard heardOther ⟨_, path, left, right⟩ => ?_
  exact (Hearing.inStep_of_shape (last path heard heardOther left right)).map fun _ _ _ => trivial

/-- **A sequence inside another at a claim.** The first parts inside one another at the claim,
both output functions selecting: at each end of the first part at which it accepts, the second
parts inside one another at the claim that the output functions give; at each end at which it
accepts nothing, the second parts of the same shape from the two claims that they give. -/
theorem Interaction.InsideAt.seq {claim : Claim} (first : before.InsideAt claim beforeOther)
    (left : before.Selects output) (right : beforeOther.Selects outputOther)
    (accepted : ∀ path heard result, (before.hearing claim).advance path = some (.done heard) →
      before.accepts claim heard result → after.InsideAt (output claim heard) afterOther)
    (rejected : ∀ path heard heardOther, (before.hearing claim).advance path = some (.done heard) →
      (beforeOther.hearing claim).advance path = some (.done heardOther) →
      (∀ result, ¬ before.accepts claim heard result) →
      (after.hearing (output claim heard)).shape =
        (afterOther.hearing (outputOther claim heardOther)).shape) :
    (before.seq output after).InsideAt claim (beforeOther.seq outputOther afterOther) := by
  unfold Interaction.InsideAt
  simp only [Interaction.seq]
  refine first.reached.bind fun heard heardOther ⟨carries, path, reachedLeft, reachedRight⟩ => ?_
  by_cases accepts : ∃ result, before.accepts claim heard result
  · obtain ⟨result, acceptedThere⟩ := accepts
    have same : output claim heard = outputOther claim heardOther :=
      (left claim path heard result reachedLeft acceptedThere).trans
        (right claim path heardOther result reachedRight (carries result acceptedThere)).symm
    have inner := accepted path heard result reachedLeft acceptedThere
    rw [same] at inner ⊢
    refine inner.map fun later laterOther holds final both => ?_
    refine ⟨?_, holds final ?_⟩
    · rw [← same]
      exact carries _ both.1
    · rw [← same]
      exact both.2
  · refine (Hearing.inStep_of_shape (rejected path heard heardOther reachedLeft reachedRight
      fun result acceptedThere => accepts ⟨result, acceptedThere⟩)).map
        fun _ _ _ final both => absurd ⟨_, both.1⟩ accepts

/-- **A sequence that agrees with another at a claim.** The first parts agree at the claim,
both output functions selecting: at each end of the first part at which it accepts, the second
parts agree at the claim that the output functions give; at each end at which it accepts
nothing, the second parts are of the same shape from the two claims that they give. -/
theorem Interaction.AgreeAt.seq {claim : Claim} (first : before.AgreeAt claim beforeOther)
    (left : before.Selects output) (right : beforeOther.Selects outputOther)
    (accepted : ∀ path heard result, (before.hearing claim).advance path = some (.done heard) →
      before.accepts claim heard result → after.AgreeAt (output claim heard) afterOther)
    (rejected : ∀ path heard heardOther, (before.hearing claim).advance path = some (.done heard) →
      (beforeOther.hearing claim).advance path = some (.done heardOther) →
      (∀ result, ¬ before.accepts claim heard result) →
      (after.hearing (output claim heard)).shape =
        (afterOther.hearing (outputOther claim heardOther)).shape) :
    (before.seq output after).AgreeAt claim (beforeOther.seq outputOther afterOther) := by
  refine ⟨first.1.seq left right (fun path heard result reached acceptedThere =>
    (accepted path heard result reached acceptedThere).1) rejected, first.2.seq right left ?_ ?_⟩
  · intro path heardOther result reachedOther acceptedOther
    obtain ⟨heard, reached, carries⟩ := first.2.swap.endAt path reachedOther
    have acceptedThere := carries result acceptedOther
    have same : output claim heard = outputOther claim heardOther :=
      (left claim path heard result reached acceptedThere).trans
        (right claim path heardOther result reachedOther acceptedOther).symm
    have inner := (accepted path heard result reached acceptedThere).2
    rwa [same] at inner
  · intro path heardOther heard reachedOther reached refuses
    obtain ⟨_, found, carries⟩ := first.1.endAt path reachedOther
    rw [reached] at found
    cases found
    exact (rejected path heard heardOther reached reachedOther
      fun result acceptedThere => refuses result (carries result acceptedThere)).symm

omit [DecidableEq CoinType] in
/-- **An output function of the second part fixed by acceptance** gives one of the sequence. -/
theorem Interaction.Fixes.seq {secondOutput : Middle → Third → Output}
    (fixes : after.Fixes secondOutput) :
    (before.seq output after).Fixes fun claim transcript =>
      secondOutput (output claim transcript.1) transcript.2 :=
  fun _ _ _ accepted => fixes _ _ _ accepted.2

/-- **Three interactions in sequence agree either way round**, the output function of the
first two that of the second after the first's. -/
theorem Interaction.seq_assoc_agree {Fifth Last : Type}
    {third : Interaction Message CoinType Coin Output Fifth Last}
    (output : Claim → First → Middle) (secondOutput : Middle → Third → Output) :
    ((before.seq output after).seq (fun claim transcript =>
        secondOutput (output claim transcript.1) transcript.2) third).Agree
      (before.seq output (after.seq secondOutput third)) := by
  refine Interaction.agree_of_agreeAt fun claim => Interaction.agreeAt_iff.mpr ?_
  have regrouped : ((before.seq output (after.seq secondOutput third)).hearing claim) =
      (((before.seq output after).seq (fun claim transcript =>
        secondOutput (output claim transcript.1) transcript.2) third).hearing claim).map
        fun transcript => (transcript.1.1, transcript.1.2, transcript.2) := by
    simp only [Interaction.seq, Hearing.map_eq_bind, Hearing.bind_assoc]
    rfl
  rw [regrouped]
  refine (Hearing.inStep_map _ _).swap.weaken fun transcript later same result => ?_
  subst same
  simp only [Interaction.seq, and_assoc]

/-- **A sequence inside another**: first parts and second parts inside one another, both output
functions selecting, and the second parts of the same shape from each end of the first part at
which it accepts nothing. -/
theorem Interaction.Inside.seq (first : before.Inside beforeOther) (last : after.Inside afterOther)
    (left : before.Selects output) (right : beforeOther.Selects outputOther)
    (rejected : ∀ claim path heard heardOther,
      (before.hearing claim).advance path = some (.done heard) →
      (beforeOther.hearing claim).advance path = some (.done heardOther) →
      (∀ result, ¬ before.accepts claim heard result) →
      (after.hearing (output claim heard)).shape =
        (afterOther.hearing (outputOther claim heardOther)).shape) :
    (before.seq output after).Inside (beforeOther.seq outputOther afterOther) := fun claim =>
  (first claim).seq left right (fun _ _ _ _ _ => last _) (rejected claim)

/-- **Sequences of parts that agree**, both output functions selecting, agree exactly where the
second parts have the same shape from each end of the first part at which it accepts nothing. -/
theorem Interaction.Agree.seq_iff (first : before.Agree beforeOther) (last : after.Agree afterOther)
    (left : before.Selects output) (right : beforeOther.Selects outputOther) :
    (before.seq output after).Agree (beforeOther.seq outputOther afterOther) ↔
      ∀ claim path heard heardOther, (before.hearing claim).advance path = some (.done heard) →
        (beforeOther.hearing claim).advance path = some (.done heardOther) →
        (∀ result, ¬ before.accepts claim heard result) →
        (after.hearing (output claim heard)).shape =
          (afterOther.hearing (outputOther claim heardOther)).shape := by
  constructor
  · intro agree claim path heard heardOther reachedLeft reachedRight _
    obtain ⟨found, there, inStep⟩ := (agree.1 claim).follow path
      (Interaction.seq_advance_done (output := outputOther) (after := afterOther) reachedRight)
    rw [Interaction.seq_advance_done (output := output) (after := after) reachedLeft] at there
    cases there
    have shapes := inStep.shape_eq
    simp only [Hearing.shape, Hearing.map_map] at shapes
    exact shapes
  · intro rejected
    refine ⟨first.1.seq last.1 left right rejected, first.2.seq last.2 right left ?_⟩
    intro claim path heardOther heard reachedRight reachedLeft refuses
    obtain ⟨_, found, carries⟩ := (first.1 claim).endAt path reachedRight
    rw [reachedLeft] at found
    cases found
    exact (rejected claim path heard heardOther reachedLeft reachedRight
      fun result acceptedThere => refuses result (carries result acceptedThere)).symm

/-- **Sequences of parts that agree, at output functions equal at the two ends that one path
reaches**, agree: no selection is asked. -/
theorem Interaction.Agree.seq (first : before.Agree beforeOther) (last : after.Agree afterOther)
    (route : ∀ claim path heard heardOther, (before.hearing claim).advance path = some (.done heard) →
      (beforeOther.hearing claim).advance path = some (.done heardOther) →
      output claim heard = outputOther claim heardOther) :
    (before.seq output after).Agree (beforeOther.seq outputOther afterOther) := by
  refine Interaction.agree_of_agreeAt fun claim => Interaction.agreeAt_iff.mpr ?_
  simp only [Interaction.seq]
  refine (Interaction.agreeAt_iff.mp (first.at claim)).reached.bind
    fun heard heardOther ⟨carries, path, reachedLeft, reachedRight⟩ => ?_
  have same := route claim path heard heardOther reachedLeft reachedRight
  rw [same]
  refine (Interaction.agreeAt_iff.mp (last.at _)).map fun later laterOther holds final => ?_
  show (before.accepts claim heard (output claim heard) ∧ after.accepts _ later final) ↔
    (beforeOther.accepts claim heardOther (outputOther claim heardOther) ∧
      afterOther.accepts _ laterOther final)
  rw [same]
  exact and_congr (carries _) (holds final)

/-- **One first part followed by second parts that agree**, at one output function, agree. -/
theorem Interaction.Agree.seq_after (output : Claim → First → Middle)
    (last : after.Agree afterOther) :
    (before.seq output after).Agree (before.seq output afterOther) :=
  Interaction.Agree.seq (.refl before) last fun _ _ _ _ left right => by
    rw [left] at right
    cases right
    rfl

/-- **Rounds of bodies that agree**, at output functions equal at the two ends that one path
reaches, agree. -/
theorem Interaction.Agree.iterate {Transcript Later : Type}
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    {bodyOther : Nat → Interaction Message CoinType Coin Claim Later Claim}
    {round : Nat → Claim → Transcript → Claim} {roundOther : Nat → Claim → Later → Claim}
    (each : ∀ index, (body index).Agree (bodyOther index))
    (route : ∀ index claim path heard heardOther,
      ((body index).hearing claim).advance path = some (.done heard) →
      ((bodyOther index).hearing claim).advance path = some (.done heardOther) →
      round index claim heard = roundOther index claim heardOther) :
    (rounds first : Nat) →
      (Interaction.iterate body round rounds first).Agree
        (Interaction.iterate bodyOther roundOther rounds first)
  | 0, _ => .refl _
  | rounds + 1, first =>
    (each first).seq (Interaction.Agree.iterate each route rounds (first + 1)) (route first)

omit [DecidableEq CoinType] in
/-- **Rounds of bodies whose hearings are in step** at two claims of one key, where every round's
output keeps the key, are in step at two claims of one key: the transcripts of their rounds
related round by round. -/
theorem Interaction.iterate_inStep {Key Transcript Later : Type} (key : Claim → Key)
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    {bodyOther : Nat → Interaction Message CoinType Coin Claim Later Claim}
    {round : Nat → Claim → Transcript → Claim} {roundOther : Nat → Claim → Later → Claim}
    {related : Transcript → Later → Prop}
    (each : ∀ index claim claimOther, key claim = key claimOther →
      Hearing.InStep related ((body index).hearing claim) ((bodyOther index).hearing claimOther))
    (keeps : ∀ index claim heard, key (round index claim heard) = key claim)
    (keepsOther : ∀ index claim heard, key (roundOther index claim heard) = key claim) :
    (rounds first : Nat) → (claim claimOther : Claim) → key claim = key claimOther →
      Hearing.InStep (fun heard heardOther =>
          List.Forall₂ related (Rounds.toList rounds heard) (Rounds.toList rounds heardOther))
        ((Interaction.iterate body round rounds first).hearing claim)
        ((Interaction.iterate bodyOther roundOther rounds first).hearing claimOther)
  | 0, _, _, _, _ => .done .nil
  | rounds + 1, first, claim, claimOther, same =>
    (each first claim claimOther same).bind fun heard heardOther holds =>
      (Interaction.iterate_inStep key each keeps keepsOther rounds (first + 1) _ _
        (by rw [keeps, keepsOther, same])).map fun _ _ rest => .cons holds rest

/-- **Rounds of bodies that agree at the claims that the rounds before reach.** Each round's body
agrees with the other's at a claim where a predicate of the round holds, both output functions
selecting; an end at which the body accepts gives a claim where the predicate of the next round
holds; at an end at which it accepts nothing, the rounds after are of the same shape from the
two claims that the output functions give. -/
theorem Interaction.AgreeAt.iterate {Transcript Later : Type}
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    {bodyOther : Nat → Interaction Message CoinType Coin Claim Later Claim}
    {round : Nat → Claim → Transcript → Claim} {roundOther : Nat → Claim → Later → Claim}
    (holds : Nat → Claim → Prop)
    (each : ∀ index claim, holds index claim → (body index).AgreeAt claim (bodyOther index))
    (left : ∀ index, (body index).Selects (round index))
    (right : ∀ index, (bodyOther index).Selects (roundOther index))
    (kept : ∀ index claim path heard result, holds index claim →
      ((body index).hearing claim).advance path = some (.done heard) →
      (body index).accepts claim heard result → holds (index + 1) (round index claim heard))
    (rejected : ∀ index claim path heard heardOther rounds, holds index claim →
      ((body index).hearing claim).advance path = some (.done heard) →
      ((bodyOther index).hearing claim).advance path = some (.done heardOther) →
      (∀ result, ¬ (body index).accepts claim heard result) →
      ((Interaction.iterate body round rounds (index + 1)).hearing (round index claim heard)).shape =
        ((Interaction.iterate bodyOther roundOther rounds (index + 1)).hearing
          (roundOther index claim heardOther)).shape) :
    (rounds first : Nat) → (claim : Claim) → holds first claim →
      (Interaction.iterate body round rounds first).AgreeAt claim
        (Interaction.iterate bodyOther roundOther rounds first)
  | 0, _, claim, _ => .refl _ claim
  | rounds + 1, first, claim, held =>
    (each first claim held).seq (left first) (right first)
      (fun path heard result reached accepted =>
        Interaction.AgreeAt.iterate holds each left right kept rejected rounds (first + 1) _
          (kept first claim path heard result held reached accepted))
      fun path heard heardOther reached reachedOther refuses =>
        rejected first claim path heard heardOther rounds held reached reachedOther refuses

end

end Demonstrandum
