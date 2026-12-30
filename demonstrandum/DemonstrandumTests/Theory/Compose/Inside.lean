module

public import Demonstrandum.Theory.Compose.Inside
public import Demonstrandum.Theory.Compose.Decided
public import DemonstrandumTests.Theory.Compose.Seq
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds

/-!
One interaction inside another, at the one-coin interactions of the tests of a sequence.

The first part of those tests (`guess`) hears a bit, says one, and accepts its output claim. It
is compared with itself with the transcript the other way round (`guessSwapped`), with the
interaction that hears alike and accepts every output (`acceptsAll`) and with the one that hears
alike and accepts none (`acceptsNothing`, its decision closed). The two forms of `guess` agree,
so its record carries to the other form; the closed one is inside `guess`, so it keeps the
record of soundness; and the open one has `guess` inside it but is not inside `guess`, and no
record of soundness carries to it: at a false claim every end is accepted with a true output, so
the error of the block of its coin is one.
-/

namespace DemonstrandumTests.Theory.Compose.Inside

open Demonstrandum OracleSpec OracleComp DemonstrandumTests.Theory.Compose.Seq

@[expose] public section

/-! ## The interactions -/

/-- A hearing that hears nothing and ends with a bit. -/
abbrev ends (value : Bool) : Hearing Bool Unit Bit Bool := .done value

/-- The first part of the tests of a sequence, with its transcript the other way round. -/
def guessSwapped : Interaction Bool Unit Bit Bool (Bool × Bool) Bool where
  hearing claim := (guess.hearing claim).map Prod.swap
  accepts claim later result := guess.accepts claim later.swap result

/-- The hearing of the first part, with a decision that accepts every output. -/
def acceptsAll : Interaction Bool Unit Bit Bool (Bool × Bool) Bool where
  hearing := guess.hearing
  accepts _ _ _ := True

/-- The hearing of the first part, with its decision closed: it accepts nothing. -/
def acceptsNothing : Interaction Bool Unit Bit Bool (Bool × Bool) Bool where
  hearing := guess.hearing
  accepts _ _ _ := False

/-- The path of the first part to the end where the bit heard is one and the bit said is
zero. -/
abbrev oneZero : Path Bool Unit Bit := [.heard true, .coin () false]

/-! ## Two hearings in step -/

/-- The first part and its other form are in step, each end the swap of the other. -/
theorem guess_inStep_swapped (claim : Bool) :
    Hearing.InStep (fun transcript later => later = transcript.swap) (guess.hearing claim)
      (guessSwapped.hearing claim) :=
  .hear fun _ => .coin () fun _ => .done rfl

-- `refl`: a hearing is in step with itself at equality.
example (claim : Bool) : Hearing.InStep Eq (guess.hearing claim) (guess.hearing claim) :=
  Hearing.InStep.refl _

/-- Control of `refl`: a hearing with an end is in step with itself at no relation that leaves
the end out. -/
theorem ends_not_inStep_empty : ¬ Hearing.InStep (fun _ _ => False) (ends true) (ends true) := by
  intro inStep
  cases inStep with
  | done held => exact held

-- `swap`: the other form is in step with the first part, at the relation the other way.
example (claim : Bool) :
    Hearing.InStep (fun later transcript => later = transcript.swap) (guessSwapped.hearing claim)
      (guess.hearing claim) :=
  (guess_inStep_swapped claim).swap

/-- Control of `swap`: a relation that is not symmetric relates the two the one way only. -/
theorem swap_needs_reversed :
    Hearing.InStep (fun first second => first = true ∧ second = false) (ends true) (ends false) ∧
      ¬ Hearing.InStep (fun first second => first = true ∧ second = false) (ends false)
        (ends true) := by
  refine ⟨.done ⟨rfl, rfl⟩, fun inStep => ?_⟩
  cases inStep with
  | done held => exact Bool.false_ne_true held.1

-- `trans`: through the other form and back, the first part is in step with itself.
example (claim : Bool) :
    Hearing.InStep (fun transcript again => again = transcript) (guess.hearing claim)
      (guess.hearing claim) :=
  (guess_inStep_swapped claim).trans (guess_inStep_swapped claim).swap
    fun _ _ _ forth back => Prod.swap_injective (back.symm.trans forth)

/-- Control of `trans`: the relation of the two ends is what the two relations give, not one
that they do not give: the negation twice is no negation. -/
theorem trans_needs_cut :
    Hearing.InStep (fun first second => second = !first) (ends true) (ends false) ∧
      Hearing.InStep (fun first second => second = !first) (ends false) (ends true) ∧
      ¬ Hearing.InStep (fun first second => second = !first) (ends true) (ends true) := by
  refine ⟨.done rfl, .done rfl, fun inStep => ?_⟩
  cases inStep with
  | done held => exact Bool.noConfusion held

-- `bind`: the sequence of the tests and the sequence of the other form of the first part, at
-- the same output claim, are in step.
theorem joined_inStep (claim : Bool) :
    Hearing.InStep (fun transcript later => later = (transcript.1.swap, transcript.2))
      (joined.hearing claim)
      ((guessSwapped.seq (fun claim transcript => guessOutput claim transcript.swap)
        drawFirst).hearing claim) :=
  (guess_inStep_swapped claim).bind fun transcript later swapped => by
    subst swapped
    exact (Hearing.InStep.refl _).map fun _ _ same => by rw [same]

/-- Control of `bind`: what follows two related ends must be in step there. -/
theorem bind_needs_next :
    ¬ Hearing.InStep (fun _ _ => True) ((ends true).bind fun _ => (.reject : Hearing Bool Unit Bit Bool))
      ((ends true).bind ends) := by
  intro inStep
  cases inStep

-- `map`: changes of transcripts that keep the relation.
example (claim : Bool) :
    Hearing.InStep (fun swapped transcript => swapped = transcript.swap)
      ((guess.hearing claim).map Prod.swap) ((guess.hearing claim).map id) :=
  (Hearing.InStep.refl _).map fun _ _ same => by rw [same]; rfl

/-- Control of `map`: a change that does not keep the relation breaks it. -/
theorem map_needs_keeps : ¬ Hearing.InStep Eq ((ends true).map not) ((ends true).map id) := by
  intro inStep
  cases inStep with
  | done held => exact Bool.noConfusion held

-- `weaken`: in step at the relation that always holds.
example (claim : Bool) :
    Hearing.InStep (fun _ _ => True) (guess.hearing claim) (guessSwapped.hearing claim) :=
  (guess_inStep_swapped claim).weaken fun _ _ _ => trivial

/-- Control of `weaken`, `shape_eq` and `inStep_iff`: the first part and its other form have the
same shape, but they are not in step at equality, since at the end where the bit heard is one
and the bit said is zero their transcripts differ. -/
theorem guess_not_inStep_eq (claim : Bool) :
    ¬ Hearing.InStep Eq (guess.hearing claim) (guessSwapped.hearing claim) := by
  intro inStep
  obtain ⟨transcript, found, same⟩ := inStep.endAt oneZero (later := (false, true)) rfl
  simp [guess, Hearing.advance] at found
  subst found
  simp at same

-- `shape_eq`: the first part and its other form have the same shape.
example (claim : Bool) : (guess.hearing claim).shape = (guessSwapped.hearing claim).shape :=
  (guess_inStep_swapped claim).shape_eq

-- `eq`: a hearing with its transcript through the identity is the hearing.
example (claim : Bool) : (guess.hearing claim).map id = guess.hearing claim :=
  ((Hearing.inStep_map (guess.hearing claim) id).weaken fun _ _ same => same).eq

/-- Control of `eq`: two hearings in step at a relation other than equality need not be
equal. -/
theorem eq_needs_equality :
    Hearing.InStep (fun _ _ => True) (ends true) (ends false) ∧ ends true ≠ ends false :=
  ⟨.done trivial, fun same => Bool.noConfusion (Hearing.done.inj same)⟩

-- `follow`: after a heard bit, the two forms stand at processes in step.
example (claim : Bool) : ∃ before, (guess.hearing claim).advance [.heard true] = some before ∧
    Hearing.InStep (fun transcript later => later = transcript.swap) before
      (.coin () fun said => .done (said, true)) :=
  (guess_inStep_swapped claim).follow [.heard true] rfl

/-- Control of `follow`: without being in step, a path of the second may lead nowhere in the
first: the sequence's second part starts on a coin and the first part does not. -/
theorem follow_needs_inStep (claim : Bool) :
    (drawFirst.hearing claim).advance [.coin () true] ≠ none ∧
      (guess.hearing claim).advance [.coin () true] = none :=
  ⟨by simp [drawFirst, Hearing.advance], rfl⟩

-- `endAt`: the ends that one path reaches are related.
example (claim : Bool) : ∃ transcript,
    (guess.hearing claim).advance oneZero = some (.done transcript) ∧
      (false, true) = transcript.swap :=
  (guess_inStep_swapped claim).endAt oneZero rfl

/-- Control of `endAt`: without being in step, an end of the one need not be an end of the
other: where the first part ends, a part that hears once more stands at a hearing. -/
theorem endAt_needs_inStep (claim : Bool) :
    (guess.hearing claim).advance firstPath = some (.done (true, true)) ∧
      ¬ ∃ transcript, (listen.hearing claim).advance firstPath = some (.done transcript) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, found⟩
  cases found

-- `reached`: in step at the ends that a path reaches.
example : Hearing.InStep (fun first second => first = second ∧ ∃ path,
    (ends true).advance path = some (.done first) ∧ (ends true).advance path = some (.done second))
    (ends true) (ends true) :=
  (Hearing.InStep.refl _).reached

/-- Control of `reached`: an end that no path reaches is not related. -/
theorem reached_excludes : ¬ ∃ path, (ends true).advance path = some (.done false) := by
  rintro ⟨path, found⟩
  rcases path with _ | ⟨step, rest⟩
  · exact Bool.noConfusion (Hearing.done.inj (Option.some.inj found))
  · cases step <;> simp [Hearing.advance] at found

-- `inStep_map`: a hearing through a function is in step with the hearing.
example (claim : Bool) :
    Hearing.InStep (fun swapped transcript => swapped = transcript.swap)
      ((guess.hearing claim).map Prod.swap) (guess.hearing claim) :=
  Hearing.inStep_map _ _

/-- Control of `inStep_map`: the relation is the change, not equality. -/
theorem inStep_map_not_eq : ¬ Hearing.InStep Eq ((ends true).map not) (ends true) := by
  intro inStep
  cases inStep with
  | done held => exact Bool.noConfusion held

-- `inStep_of_shape`: two ends of one shape are in step at the relation that always holds.
example : Hearing.InStep (fun _ _ => True) (ends true) (ends false) :=
  Hearing.inStep_of_shape rfl

/-- Control of `inStep_of_shape` and `shape_eq`: a part that hears first and a part that draws
first have different shapes and are in step at no relation. -/
theorem guess_drawFirst_apart (claim : Bool) :
    (guess.hearing claim).shape ≠ (drawFirst.hearing claim).shape ∧
      ¬ Hearing.InStep (fun _ _ => True) (guess.hearing claim) (drawFirst.hearing claim) := by
  have shapes : (guess.hearing claim).shape ≠ (drawFirst.hearing claim).shape := by
    simp [Hearing.shape, guess, drawFirst, Hearing.map]
  exact ⟨shapes, fun inStep => shapes inStep.shape_eq⟩

-- `inStep_iff`: in step is the same shape and related ends.
example (claim : Bool) :
    Hearing.InStep (fun transcript later => later = transcript.swap) (guess.hearing claim)
      (guessSwapped.hearing claim) :=
  Hearing.inStep_iff.mpr ⟨(guess_inStep_swapped claim).shape_eq, fun path _ _ left right => by
    obtain ⟨_, found, swapped⟩ := (guess_inStep_swapped claim).endAt path right
    rw [left] at found
    cases found
    exact swapped⟩

/-! ### The coins of a block -/

-- `block_prEvent`: the coins of the second part's block have the same law with its transcript
-- swapped.
example (claim : Bool) (event : Path Bool Unit Bit → Prop) :
    Pr{let drawn ← ((drawFirst.hearing claim).map Prod.swap).block}[event drawn.1] =
      Pr{let drawn ← (drawFirst.hearing claim).block}[event drawn.1] :=
  (Hearing.inStep_map _ _).block_prEvent event

/-- Control of `block_prEvent`: a hearing that draws a coin and one that ends draw blocks of
different laws. -/
theorem block_needs_inStep :
    Pr{let drawn ← (Hearing.coin () ends : Hearing Bool Unit Bit Bool).block}[drawn.1 = []] ≠
      Pr{let drawn ← (ends true).block}[drawn.1 = []] := by
  simp [Hearing.block]

-- `blocksAtMost`: the first part has one block, as its other form does.
example (claim : Bool) : (guess.hearing claim).blocksAtMost 1 :=
  (guess_inStep_swapped claim).blocksAtMost fun _ _ => trivial

-- `blocks`: the same inside a block.
example (claim : Bool) : (guess.hearing claim).blocksInside 1 :=
  ((guess_inStep_swapped claim).blocks 1).2 fun _ _ => trivial

/-- Control of `blocksAtMost`: a hearing that draws a coin has a block, one that ends has none;
and the first part, in step with itself, has a block. -/
theorem blocks_need_inStep : (ends true).blocksAtMost 0 ∧
    ¬ (Hearing.coin () ends : Hearing Bool Unit Bit Bool).blocksAtMost 0 ∧
      ¬ (guess.hearing false).blocksAtMost 0 :=
  ⟨trivial, id, fun bounded => bounded true⟩

-- `permitsWithin`: the first part draws one coin of the one type to a block, as its other form
-- does.
example (claim : Bool) : (guess.hearing claim).permitsWithin (· = ()) 1 0 :=
  (guess_inStep_swapped claim).permitsWithin fun _ => ⟨rfl, fun _ => trivial⟩

/-- Control of `permitsWithin`: a hearing that draws a coin is not permitted with no coin left, one
that ends is; and the first part, in step with itself, draws a coin that a profile of no type does
not permit. -/
theorem permits_need_inStep : (ends true).permitsWithin (· = ()) 1 0 ∧
    ¬ (Hearing.coin () ends : Hearing Bool Unit Bit Bool).permitsWithin (· = ()) 1 0 ∧
      ¬ (guess.hearing false).permitsWithin (fun _ => False) 1 0 :=
  ⟨trivial, id, fun permitted => (permitted true).1⟩

/-! ## One interaction inside another -/

/-- The first part and its other form agree. -/
theorem guess_agree_swapped : guess.Agree guessSwapped :=
  Interaction.agree_of_agreeAt fun claim => Interaction.agreeAt_iff.mpr
    ((guess_inStep_swapped claim).weaken fun transcript later swapped output => by
      subst swapped
      simp [guessSwapped])

/-- The closed decision accepts no more than the first part. -/
theorem closed_fewer : ∀ claim path transcript result,
    (guess.hearing claim).advance path = some (.done transcript) →
      acceptsNothing.accepts claim transcript result → guess.accepts claim transcript result :=
  fun _ _ _ _ _ accepted => accepted.elim

/-- The open decision accepts no less than the first part. -/
theorem open_more : ∀ claim path transcript result,
    (guess.hearing claim).advance path = some (.done transcript) →
      guess.accepts claim transcript result → acceptsAll.accepts claim transcript result :=
  fun _ _ _ _ _ _ => trivial

/-- The closed decision is inside the first part: it hears alike and accepts no more. -/
theorem acceptsNothing_inside : acceptsNothing.Inside guess :=
  Interaction.inside_of_fewer (fun _ => rfl) closed_fewer

/-- The first part is inside the open decision: it hears alike and accepts no less. -/
theorem guess_inside_acceptsAll : guess.Inside acceptsAll :=
  Interaction.inside_of_fewer (fun _ => rfl) open_more

/-- **Control: an interaction that accepts everything is not inside a sound one.** At a false
claim, the open decision accepts the output true where the bit heard is one and the bit said
zero; the first part accepts only false there. -/
theorem acceptsAll_not_inside : ¬ acceptsAll.Inside guess := by
  intro inside
  obtain ⟨transcript, found, carries⟩ := (inside false).endAt oneZero (later := (true, false)) rfl
  have accepted := carries true trivial
  simp [guess, guessOutput] at accepted

/-- The first part is not inside the closed decision: it accepts where that accepts nothing. -/
theorem guess_not_inside_closed : ¬ guess.Inside acceptsNothing := by
  intro inside
  obtain ⟨transcript, found, carries⟩ := (inside false).endAt oneZero (later := (true, false)) rfl
  exact carries (guessOutput false transcript) rfl

-- `InsideAt.refl`, `Inside.refl`.
example (claim : Bool) : guess.InsideAt claim guess := .refl guess claim
example : guess.Inside guess := .refl guess

-- `InsideAt.trans`, `Inside.trans`: the closed decision, the first part, the open decision.
example : acceptsNothing.Inside acceptsAll := acceptsNothing_inside.trans guess_inside_acceptsAll
example (claim : Bool) : acceptsNothing.InsideAt claim acceptsAll :=
  (acceptsNothing_inside claim).trans (guess_inside_acceptsAll claim)

-- `Agree.refl`, `Agree.symm`, `Agree.trans`, `Agree.at`.
example : guess.Agree guess := .refl guess
example : guessSwapped.Agree guess := guess_agree_swapped.symm
example : guessSwapped.Agree guessSwapped := guess_agree_swapped.symm.trans guess_agree_swapped
example (claim : Bool) : guess.AgreeAt claim guessSwapped := guess_agree_swapped.at claim

/-- Control of `Agree` and `agreeAt_iff`: the first part is inside the open decision, which is
not inside it; so the two do not agree, at the false claim. -/
theorem guess_not_agree_open : guess.InsideAt false acceptsAll ∧ ¬ guess.AgreeAt false acceptsAll :=
  ⟨guess_inside_acceptsAll false, fun agree => by
    obtain ⟨_, _, carries⟩ := agree.2.endAt oneZero (later := (true, false)) rfl
    have accepted := carries true trivial
    simp [guess, guessOutput] at accepted⟩

-- `Selects`: the output function of the first part selects.
theorem guessOutput_selects : guess.Selects guessOutput :=
  fun _ _ _ _ _ accepted => accepted.symm

/-- Control of `Selects`: an output function that gives one always does not select. -/
theorem one_not_selects : ¬ guess.Selects fun _ _ => true := by
  intro selects
  exact Bool.noConfusion (selects false oneZero (true, false) false rfl rfl)

/-! ## Records along the relation -/

/-- A record with no error at a false claim: where every end is accepted with an output of the
output relation and no witness relates to the claim, the block of the coin is charged one. -/
theorem no_record {Claim Transcript Output Witness OutputWitness Candidate : Type}
    {interaction : Interaction Bool Unit Bit Claim Transcript Output}
    {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
    {back : Backward Bool Unit Bit Claim Output Witness OutputWitness Candidate}
    {error : Claim → Path Bool Unit Bit → ENNReal}
    (sound : RoundByRound interaction relationIn relationOut back error) {claim : Claim}
    (make : Bool → Bool → Transcript)
    (hears : interaction.hearing claim =
      .hear fun heard => .coin () fun said => .done (make heard said))
    (unrelated : ∀ witness, ¬ relationIn claim witness)
    (accepted : ∀ transcript, ∃ output witness,
      interaction.accepts claim transcript output ∧ relationOut output witness)
    (heard : Bool) : 1 ≤ error claim [.heard heard] := by
  have never : ∀ before, ¬ sound.holds claim [.heard heard] before := by
    intro before held
    obtain ⟨earlier, _, heldEarlier⟩ := sound.heard claim [] heard before held
    obtain ⟨witness, _, related⟩ := sound.start claim earlier heldEarlier
    exact unrelated witness related
  have always : ∀ said, ∃ candidate, sound.holds claim [.heard heard, .coin () said] candidate := by
    intro said
    obtain ⟨output, witness, acceptedThere, related⟩ := accepted (make heard said)
    obtain ⟨candidate, _, held⟩ := sound.finish claim [.heard heard, .coin () said] _ output
      witness (by rw [hears]; rfl) acceptedThere related
    exact ⟨candidate, held⟩
  have bound := sound.bound claim [.heard heard] (.coin () fun said => .done (make heard said))
    (by rw [hears]; rfl) rfl
  refine le_trans (le_of_eq ?_) bound
  refine (prEvent_eq_one_of_forall_mem_support _ _ fun drawn inside => ?_).symm
  have event : ∀ said, ∃ candidate,
      sound.holds claim ([.heard heard] ++ [.coin () said]) candidate ∧
        ¬ ∃ before, back.along claim [.heard heard] [.coin () said] candidate = some before ∧
          sound.holds claim [.heard heard] before := fun said => by
    obtain ⟨candidate, held⟩ := always said
    exact ⟨candidate, held, fun ⟨before, _, heldBefore⟩ => never before heldBefore⟩
  simp [Hearing.block] at inside
  rcases inside with rfl | rfl <;> exact event _

/-- **Control: no record of soundness carries to the open decision**, whatever its backward
maps, at the error of the first part. -/
theorem acceptsAll_no_record (back : Backward Bool Unit Bit Bool Bool Unit Unit Unit) :
    ¬ Nonempty (RoundByRound acceptsAll holdsTrue holdsTrue back fun _ _ => 1 / 2) := by
  rintro ⟨sound⟩
  have charged := no_record sound (claim := false) (fun heard said => (heard, said)) rfl
    (fun _ held => Bool.noConfusion held) (fun _ => ⟨true, (), trivial, rfl⟩) true
  exact absurd charged (by norm_num)

/-- The export of the first part. -/
noncomputable def guessExport : Export guess holdsTrue holdsTrue where
  Candidate := Unit
  back := keeps Bool Bool
  error _ _ := 1 / 2
  record := guessSound

/-- **Closing the decision keeps soundness**: the first part's record carries to the closed
decision, with the same predicate, backward maps and errors. -/
noncomputable def closedSound :
    RoundByRound acceptsNothing holdsTrue holdsTrue (keeps Bool Bool) fun _ _ => 1 / 2 :=
  guessSound.ofInside acceptsNothing_inside

noncomputable def closedExport : Export acceptsNothing holdsTrue holdsTrue :=
  guessExport.ofInside acceptsNothing_inside

example : closedExport.error false [.heard true] = 1 / 2 := rfl

/-- The first part's record carries to its other form, whose hearing is another process. -/
noncomputable def swappedSound :
    RoundByRound guessSwapped holdsTrue holdsTrue (keeps Bool Bool) fun _ _ => 1 / 2 :=
  guessSound.ofInside guess_agree_swapped.2

/-! ## The transports before, as cases -/

/-- The second part with its transcript cut to the bit said, and read back with a zero heard:
no left inverse, and still inside, since its decision reads the bit said alone. -/
def drawSaid : Interaction Bool Unit Bit Bool Bool Unit where
  hearing claim := (drawFirst.hearing claim).map Prod.fst
  accepts claim said result := drawFirst.accepts claim (said, false) result

theorem drawSaid_inside : drawSaid.Inside drawFirst := fun claim =>
  (Hearing.inStep_map (drawFirst.hearing claim) Prod.fst).weaken
    fun _ _ cut _ accepted => by
      subst cut
      exact accepted

/-- **Control of the special cases of the transports**: the relation reaches where they do not.
The other form hears another process, so `Interaction.inside_of_fewer` does not apply, and the cut
transcript does not read back, so it is no other form of the same transcript; both records carry
by `RoundByRound.ofInside`. -/
theorem transports_narrower :
    (¬ ∀ claim, guessSwapped.hearing claim = guess.hearing claim) ∧
      ¬ ∀ transcript : Bool × Bool, (transcript.1, false) = transcript := by
  refine ⟨fun same => ?_, fun inverse => ?_⟩
  · have ends := congrArg (fun hearing => hearing.advance oneZero) (same false)
    simp [guessSwapped, guess, Hearing.map, Hearing.advance] at ends
  · simpa using inverse (true, true)

noncomputable def drawSaidSound :
    RoundByRound drawSaid holdsTrue (fun _ (_ : Unit) => True) (keeps Bool Unit)
      fun _ _ => 1 / 2 :=
  drawSound.ofInside drawSaid_inside

-- `inside_of_fewer` at the instances: above. Its controls: the open decision is not inside, and
-- the first part is not inside the closed one.
example : ¬ acceptsAll.Inside guess ∧ ¬ guess.Inside acceptsNothing :=
  ⟨acceptsAll_not_inside, guess_not_inside_closed⟩

-- The records through the common notion, at the instances.
noncomputable example := guessSound.ofInside
  (Interaction.inside_of_fewer (other := acceptsNothing) (interaction := guess) (fun _ => rfl)
    closed_fewer)

end

end DemonstrandumTests.Theory.Compose.Inside
