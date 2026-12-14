module

public import Demonstrandum.Theory.Compose.Seq
import Demonstrandum.Theory.Interaction.Drawing
import Demonstrandum.Theory.Interaction.Paths
import Demonstrandum.Theory.StateRestoration.Replay
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Sum
import Mathlib.Tactic.Finiteness

/-!
Two interactions of one coin each, in sequence. The first hears a bit and says one, and its
output claim is that its claim holds or the two bits are the same; the second says a bit and
hears one, and accepts where its claim holds or the bit said is one. Each has a record of
soundness with the error one half. The first ends on its coin and the second starts on one,
so in the sequence the two coins are one block, whose error is the sum of the two: at a false
claim the predicate of the whole goes from false to true over that block where the first
bit heard is the first coin or the second coin is one, which is three quarters, more than
either part's error. A sequence whose first part hears after its coin has two blocks, and its
first block is charged the first part's error alone.
-/

namespace DemonstrandumTests.Theory.Compose.Seq

open Demonstrandum OracleSpec OracleComp

@[expose] public section

/-- A coin of the tests: a bit. -/
abbrev Bit : Unit → Type := fun _ => Bool

/-- A claim holds where it is true. -/
def holdsTrue (claim : Bool) (_ : Unit) : Prop := claim = true

/-- Backward maps that keep a candidate. -/
def keeps (Claim Output : Type) : Backward Bool Unit Bit Claim Output Unit Unit Unit where
  step _ _ _ candidate := some candidate
  first _ candidate := some candidate
  last _ _ _ witness := some witness

theorem keeps_along {Claim Output : Type} (claim : Claim) (segment before : Path Bool Unit Bit)
    (candidate : Unit) : (keeps Claim Output).along claim before segment candidate =
      some candidate := by
  induction segment generalizing before with
  | nil => rfl
  | cons step rest kept =>
    show ((keeps Claim Output).along claim (before ++ [step]) rest candidate).bind _ = _
    rw [kept]
    rfl

/-- A bit drawn uniformly is a given bit with one half. -/
theorem half (bit : Bool) : Pr{let drawn ← $ᵗ Bool}[drawn = bit] = 1 / 2 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, one_div]
  simp

/-! ## The first part: a bit heard, a bit said -/

/-- The output claim of the first part: its claim holds or the two bits are the same. -/
def guessOutput (claim : Bool) (transcript : Bool × Bool) : Bool :=
  claim || transcript.1 == transcript.2

/-- A bit is heard and a bit is said; the decision accepts the output claim alone. -/
def guess : Interaction Bool Unit Bit Bool (Bool × Bool) Bool where
  hearing _ := .hear fun heard => .coin () fun said => .done (heard, said)
  accepts claim transcript result := result = guessOutput claim transcript

/-- The predicate of the first part's record: the claim holds, or the path is a bit heard and
the same bit said. -/
def guessHolds (claim : Bool) (path : Path Bool Unit Bit) (_ : Unit) : Prop :=
  claim = true ∨ ∃ heard, path = [.heard heard, .coin () heard]

theorem guess_done {claim : Bool} {path : Path Bool Unit Bit} {transcript : Bool × Bool}
    (found : (guess.hearing claim).advance path = some (.done transcript)) :
    path = [.heard transcript.1, .coin () transcript.2] := by
  rcases path with _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨step, rest⟩⟩⟩ <;>
    simp [guess, Hearing.advance] at found
  subst found
  rfl

theorem guess_coin {claim : Bool} {path : Path Bool Unit Bit}
    {after : Hearing Bool Unit Bit (Bool × Bool)}
    (found : (guess.hearing claim).advance path = some after) (coin : after.atCoin = true) :
    ∃ heard, path = [.heard heard] ∧ after = .coin () fun said => .done (heard, said) := by
  rcases path with _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨step, rest⟩⟩⟩ <;>
    simp [guess, Hearing.advance] at found
  · subst found; simp [Hearing.atCoin] at coin
  · exact ⟨_, rfl, found.symm⟩
  · subst found; simp [Hearing.atCoin] at coin

/-- The first part is round by round sound with the error one half at its one block: where the
claim does not hold, the bit said is the bit heard with one half. -/
noncomputable def guessSound :
    RoundByRound guess holdsTrue holdsTrue (keeps Bool Bool) (fun _ _ => 1 / 2) where
  holds := guessHolds
  start _ candidate held := ⟨candidate, rfl, by
    rcases held with held | ⟨_, empty⟩
    · exact held
    · simp at empty⟩
  heard _ _ _ candidate held := ⟨candidate, rfl, by
    rcases held with held | ⟨_, extended⟩
    · exact .inl held
    · have last := congrArg List.getLast? extended
      simp at last⟩
  finish claim path transcript result _ found accepted related := by
    refine ⟨(), rfl, ?_⟩
    rw [guess_done found]
    have output : guessOutput claim transcript = true := accepted.symm.trans related
    obtain ⟨heard, said⟩ := transcript
    cases claim
    · simp only [guessOutput, Bool.false_or, beq_iff_eq] at output
      subst output
      exact .inr ⟨heard, rfl⟩
    · exact .inl rfl
  bound claim path _ found coin := by
    obtain ⟨heard, rfl, rfl⟩ := guess_coin found coin
    simp [Hearing.block, keeps_along, guessHolds]
    cases claim <;> cases heard <;> simp [ENNReal.div_mul_cancel] <;> decide

/-! ## The second part: a bit said, a bit heard -/

/-- A bit is said and then a bit is heard; the decision accepts where the claim holds or the
bit said is one. -/
def drawFirst : Interaction Bool Unit Bit Bool (Bool × Bool) Unit where
  hearing _ := .coin () fun said => .hear fun heard => .done (said, heard)
  accepts claim transcript _ := (claim || transcript.1) = true

/-- The predicate of the second part's record: the claim holds, or the bit said is one. -/
def drawHolds (claim : Bool) (path : Path Bool Unit Bit) (_ : Unit) : Prop :=
  claim = true ∨ ∃ rest, path = .coin () true :: rest

theorem drawFirst_done {claim : Bool} {path : Path Bool Unit Bit} {transcript : Bool × Bool}
    (found : (drawFirst.hearing claim).advance path = some (.done transcript)) :
    path = [.coin () transcript.1, .heard transcript.2] := by
  rcases path with _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨step, rest⟩⟩⟩ <;>
    simp [drawFirst, Hearing.advance] at found
  subst found
  rfl

theorem drawFirst_coin {claim : Bool} {path : Path Bool Unit Bit}
    {after : Hearing Bool Unit Bit (Bool × Bool)}
    (found : (drawFirst.hearing claim).advance path = some after) (coin : after.atCoin = true) :
    path = [] ∧ after = drawFirst.hearing claim := by
  rcases path with _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨step, rest⟩⟩⟩ <;>
    simp [drawFirst, Hearing.advance] at found
  · exact ⟨rfl, found.symm⟩
  · subst found; simp [Hearing.atCoin] at coin
  · subst found; simp [Hearing.atCoin] at coin

/-- The second part is round by round sound with the error one half at its one block: where
the claim does not hold, the bit said is one with one half. -/
noncomputable def drawSound :
    RoundByRound drawFirst holdsTrue (fun _ (_ : Unit) => True) (keeps Bool Unit)
      (fun _ _ => 1 / 2) where
  holds := drawHolds
  start _ candidate held := ⟨candidate, rfl, by
    rcases held with held | ⟨_, empty⟩
    · exact held
    · simp at empty⟩
  heard _ path _ candidate held := ⟨candidate, rfl, by
    rcases held with held | ⟨rest, extended⟩
    · exact .inl held
    · rcases path with _ | ⟨step, path⟩
      · simp at extended
      · simp only [List.cons_append, List.cons.injEq] at extended
        exact .inr ⟨path, by rw [extended.1]⟩⟩
  finish claim path transcript _ _ found accepted _ := by
    refine ⟨(), rfl, ?_⟩
    rw [drawFirst_done found]
    obtain ⟨said, heard⟩ := transcript
    cases claim
    · simp only [drawFirst, Bool.false_or] at accepted
      subst accepted
      exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  bound claim path _ found coin := by
    obtain ⟨rfl, rfl⟩ := drawFirst_coin found coin
    simp [drawFirst, Hearing.block, keeps_along, drawHolds]
    cases claim
    · simp [ENNReal.div_mul_cancel]
      decide
    · simp

theorem guess_blocks (claim : Bool) : (guess.hearing claim).blocksAtMost 1 := fun _ _ => trivial

theorem drawFirst_blocks (claim : Bool) : (drawFirst.hearing claim).blocksAtMost 1 :=
  fun _ _ => trivial

/-! ## The two parts in sequence -/

/-- The first part, and then the second at the first's output claim. -/
def joined : Interaction Bool Unit Bit Bool ((Bool × Bool) × (Bool × Bool)) Unit :=
  guess.seq guessOutput drawFirst

-- The hearing process of the sequence: a bit heard, the coin of each part, and a bit heard.
example : ((joined.hearing false).advance [.heard true]).map (·.atCoin) = some true := rfl
example : ((joined.hearing false).advance [.heard true, .coin () true]).map (·.atCoin) =
    some true := rfl
example : ((joined.hearing false).advance [.heard true, .coin () true, .coin () false]).map
    (·.atCoin) = some false := rfl
example : (joined.hearing false).advance
    [.heard true, .coin () true, .coin () false, .heard false] =
      some (.done ((true, true), (false, false))) := rfl

-- The seam: after the first's coin, with the rest of the path; none before it, nor on a
-- coin where a value is heard.
example : (guess.hearing false).seam [.heard true, .coin () true, .coin () false] =
    some ([.heard true, .coin () true], (true, true), [.coin () false]) := rfl
example : (guess.hearing false).seam [.heard true, .coin () true] =
    some ([.heard true, .coin () true], (true, true), []) := rfl
example : (guess.hearing false).seam [.heard true] = none := rfl
example : (guess.hearing false).seam [.coin () true] = none := rfl

-- The decision: the first accepts with the output claim it gives, and the second accepts.
-- The output claim of a false claim and two different bits is false, and the second then
-- accepts only the coin one.
example : joined.accepts false ((true, true), (false, false)) () := ⟨rfl, rfl⟩
example : ¬ joined.accepts false ((true, false), (false, false)) () := by
  simp [joined, Interaction.seq, guess, drawFirst, guessOutput]

/-! ### Its blocks -/

/-- The two coins are one block: the first part ends on its coin and the second starts on
one. -/
example (claim : Bool) : (joined.hearing claim).blocksAtMost 1 := by
  simp [joined, Interaction.seq, guess, drawFirst, Hearing.bind, Hearing.map,
    Hearing.blocksAtMost, Hearing.blocksInside]

example (claim : Bool) : ¬ (joined.hearing claim).blocksAtMost 0 := by
  simp [joined, Interaction.seq, guess, Hearing.bind, Hearing.blocksAtMost]

/-- The bound from the bounds of the parts, which counts the merged block twice. -/
example (claim : Bool) : (joined.hearing claim).blocksAtMost 2 :=
  Interaction.seq_blocksAtMost guess_blocks drawFirst_blocks claim

/-! ### Its errors -/

/-- The error of the sequence at the block of the two coins: the sum of the errors of the two
parts. -/
theorem merged_error (claim heard : Bool) :
    guess.seqError guessOutput drawFirst (fun _ _ => 1 / 2) (fun _ _ => 1 / 2) claim
      [.heard heard] = 1 / 2 + 1 / 2 := by
  have inside : (guess.hearing claim).seam [.heard heard] = none := rfl
  simp only [Interaction.seqError, inside]
  congr 1
  apply le_antisymm
  · refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
    split <;> simp
  · refine le_iSup_of_le (heard, heard) (le_iSup_of_le [Path.Step.coin () heard] ?_)
    exact le_iSup_of_le (⟨rfl, rfl⟩ : _ ∧ _) (by simp [drawFirst, Hearing.atCoin])

/-- Past the seam, the second part's error alone. -/
example (claim heard said : Bool) :
    guess.seqError guessOutput drawFirst (fun _ _ => 1 / 2) (fun _ _ => 1 / 2) claim
      [.heard heard, .coin () said] = 1 / 2 := rfl

/-! ### Its record -/

/-- The record of the sequence, from the records of the two parts. -/
noncomputable def joinedSound :
    RoundByRound joined holdsTrue (fun _ (_ : Unit) => True)
      (Backward.seq guess guessOutput (keeps Bool Bool) (keeps Bool Unit))
      (guess.seqError guessOutput drawFirst (fun _ _ => 1 / 2) (fun _ _ => 1 / 2)) :=
  guessSound.seq guessOutput drawSound

/-- The backward maps of the sequence. -/
abbrev joinedBack := Backward.seq guess guessOutput (keeps Bool Bool) (keeps Bool Unit)

-- Over the first step of the second part, a candidate of the second goes to the first part;
-- past it, it stays in the second part; before the seam, it has no step back.
example : joinedBack.step false [.heard true, .coin () true] (.coin () false) (.inr ()) =
    some (.inl ()) := rfl
example : joinedBack.step false [.heard true, .coin () true, .coin () false] (.heard false)
    (.inr ()) = some (.inr ()) := rfl
example : joinedBack.step false [.heard true] (.coin () true) (.inr ()) = none := rfl
example : joinedBack.first false (.inr ()) = none := rfl
example : joinedBack.first true (.inl ()) = some () := rfl

-- The predicate of the record at the empty path holds only at a true claim.
example : joinedSound.holds true [] (.inl ()) := ⟨.inl rfl, fun _ _ _ found => by cases found⟩
example (candidate : Unit ⊕ Unit) : ¬ joinedSound.holds false [] candidate := by
  rcases candidate with _ | _ <;>
    simp [joinedSound, RoundByRound.seq, RoundByRound.seqHolds, guessSound, guessHolds,
      Hearing.seam, guess]

/-- At the end of a path on which the second part accepts at a false claim, a candidate of the
second holds. -/
example : joinedSound.holds false [.heard true, .coin () true, .coin () false, .heard false]
    (.inr ()) :=
  ⟨[.heard true, .coin () true], (true, true), [.coin () false, .heard false], rfl, by simp,
    rfl, .inl rfl⟩

/-- At the end of a path on which the sequence rejects at a false claim, no candidate holds. -/
example (candidate : Unit ⊕ Unit) :
    ¬ joinedSound.holds false [.heard true, .coin () false, .coin () false, .heard false]
      candidate := by
  rcases candidate with _ | _ <;>
    simp [joinedSound, RoundByRound.seq, RoundByRound.seqHolds, guessSound, guessHolds,
      drawSound, drawHolds, Hearing.seam, guess, guessOutput]

/-- Where the first part has heard a bit at a false claim, the hearing process of the sequence
stands at the block of the two coins. -/
theorem joined_reached (heard : Bool) : (joined.hearing false).advance [.heard heard] =
    some (.coin () fun said => (Hearing.done (heard, said)).bind fun first =>
      (drawFirst.hearing (guessOutput false first)).map fun later => (first, later)) := rfl

/-- The errors must add: at a false claim, the predicate of the whole goes from false to true
over the block of the two coins with three quarters, where the first coin is the bit heard or
the second coin is one. That is more than the error of either part, and at most their sum. -/
theorem joined_block_attained (heard : Bool) :
    Pr{let drawn ← (Hearing.coin () fun said => (Hearing.done (heard, said)).bind fun first =>
      (drawFirst.hearing (guessOutput false first)).map fun later => (first, later)).block}[
      ∃ candidate, joinedSound.holds false ([.heard heard] ++ drawn.1) candidate ∧
        ¬ ∃ before, joinedBack.along false [.heard heard] drawn.1 candidate = some before ∧
          joinedSound.holds false [.heard heard] before] = 3 / 4 := by
  have never : ∀ before, ¬ joinedSound.holds false [.heard heard] before := by
    rintro (_ | _) <;>
      simp [joinedSound, RoundByRound.seq, RoundByRound.seqHolds, guessSound, guessHolds,
        Hearing.seam, guess]
  simp only [never, and_false, exists_false, not_false_eq_true, and_true]
  simp [Hearing.block, Hearing.bind, Hearing.map, drawFirst, guessOutput]
  simp [joinedSound, RoundByRound.seq, RoundByRound.seqHolds, guessSound, guessHolds,
      drawSound, drawHolds, Hearing.seam, guess, guessOutput]
  have one : ∀ bit : Bool, (({z ∈ ({true, false} : Finset Bool) | z = bit}).card : ENNReal) =
      1 := by
    intro bit
    rw [show ({z ∈ ({true, false} : Finset Bool) | z = bit}).card = 1 by cases bit <;> decide]
    simp
  have sum : (2 : ENNReal)⁻¹ * 2⁻¹ + 2⁻¹ * (2 / 2) = 3 / 4 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_div]
    norm_num
  cases heard <;> simp only [exists_or] <;> simp <;>
    rw [prEvent_bind_eq_tsum_prEvent, tsum_fintype] <;> simp [Fintype.univ_bool, one]
  · exact sum
  · rw [add_comm]
    exact sum

/-- The bound of the sequence's record at that block is the sum of the two errors, one. -/
example (heard : Bool) :
    (3 : ENNReal) / 4 ≤
      guess.seqError guessOutput drawFirst (fun _ _ => 1 / 2) (fun _ _ => 1 / 2) false
        [.heard heard] := by
  rw [← joined_block_attained heard]
  exact joinedSound.bound false [.heard heard] _ (joined_reached heard) rfl

/-- One half, the error of either part alone, is less than what the block attains. -/
example : (1 : ENNReal) / 2 < 3 / 4 := by
  rw [ENNReal.div_lt_iff (by simp) (by simp), ENNReal.div_eq_inv_mul, mul_comm,
    ← mul_assoc]
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_mul]
  norm_num

-- The error of every position of the sequence is at most the sum of the parts' largest
-- errors; at the shared block that bound is attained.
example (claim : Bool) (path : Path Bool Unit Bit) :
    guess.seqError guessOutput drawFirst (fun _ _ => 1 / 2) (fun _ _ => 1 / 2) claim path ≤
      1 / 2 + 1 / 2 :=
  Interaction.seqError_le (fun _ _ => le_rfl) (fun _ _ => le_rfl) claim path
example : guess.seqError guessOutput drawFirst (fun _ _ => 1 / 2) (fun _ _ => 1 / 2) false
    [.heard true] = 1 / 2 + 1 / 2 := merged_error false true

/-- A bit is heard, a bit is said and a bit is heard; it accepts as the first part. -/
def listen : Interaction Bool Unit Bit Bool (Bool × Bool) Bool where
  hearing _ := .hear fun heard => .coin () fun said => .hear fun _ => .done (heard, said)
  accepts claim transcript result := result = guessOutput claim transcript

/-- A sequence whose first part hears after its coin: the two coins are two blocks. -/
def apart : Interaction Bool Unit Bit Bool ((Bool × Bool) × (Bool × Bool)) Unit :=
  listen.seq guessOutput drawFirst

example (claim : Bool) : (apart.hearing claim).blocksAtMost 2 := by
  simp [apart, Interaction.seq, listen, drawFirst, Hearing.bind, Hearing.map,
    Hearing.blocksAtMost, Hearing.blocksInside]

example (claim : Bool) : ¬ (apart.hearing claim).blocksAtMost 1 := by
  simp [apart, Interaction.seq, listen, drawFirst, Hearing.bind, Hearing.map,
    Hearing.blocksAtMost, Hearing.blocksInside]

/-- Its first block is charged the first part's error alone: no coins end the first part from
there. -/
theorem apart_error (claim heard : Bool) :
    listen.seqError guessOutput drawFirst (fun _ _ => 1 / 2) (fun _ _ => 1 / 2) claim
      [.heard heard] = 1 / 2 := by
  have inside : (listen.hearing claim).seam [.heard heard] = none := rfl
  simp only [Interaction.seqError, inside]
  conv_rhs => rw [← add_zero (1 / 2 : ENNReal)]
  congr 1
  refine le_antisymm (iSup_le fun _ => iSup_le fun coins => iSup_le fun ⟨only, ended⟩ => ?_)
    zero_le
  rcases coins with _ | ⟨_ | ⟨⟨⟩, said⟩, _ | ⟨_ | ⟨⟨⟩, _⟩, rest⟩⟩ <;>
    simp [listen, Hearing.advance] at only ended

/-! ## The lemmas at the instances -/

/-- The path of the sequence past the first's coin, and its parts. -/
abbrev pastSeam : Path Bool Unit Bit := [.heard true, .coin () true, .coin () false]

/-- The path of the first part to its end. -/
abbrev firstPath : Path Bool Unit Bit := [.heard true, .coin () true]

-- Where a path leaves the first part, and a path that does not leave it.
example : pastSeam = firstPath ++ [.coin () false] ∧
    (guess.hearing false).advance firstPath = some (.done (true, true)) :=
  Hearing.seam_eq_some.mp rfl
example : [.heard true, .coin () false, .heard true] =
      ([.heard true, .coin () false, .heard true] : Path Bool Unit Bit) ++ [] ∧
    (listen.hearing false).advance [.heard true, .coin () false, .heard true] =
      some (.done (true, false)) :=
  Hearing.seam_eq_some.mp rfl
example (front rest : Path Bool Unit Bit) (transcript : Bool × Bool) :
    ¬ ([.heard true] = front ++ rest ∧
      (guess.hearing false).advance front = some (.done transcript)) := fun found =>
  Option.some_ne_none _ ((Hearing.seam_eq_some.mpr found).symm.trans rfl)

example : (guess.hearing false).seam (firstPath ++ [.coin () false, .heard true]) =
    some (firstPath, (true, true), [] ++ [.coin () false, .heard true]) :=
  Hearing.seam_append (rfl : (guess.hearing false).seam firstPath = _) _
example : (guess.hearing false).seam firstPath = some (firstPath, (true, true), []) :=
  Hearing.seam_of_advance rfl
example : (listen.hearing true).seam [.heard false, .coin () true, .heard false] =
    some ([.heard false, .coin () true, .heard false], (false, true), []) :=
  Hearing.seam_of_advance rfl

example : (guess.hearing false).advance ([.heard true] ++ [.coin () true]) =
    ((guess.hearing false).advance [.heard true]).bind (·.advance [.coin () true]) :=
  Hearing.advance_append _ _ _

-- A path inside the first part that a coin ends: the end is at the last step.
example : [] = ([] : Path Bool Unit Bit) ∧
    (Hearing.done (true, true) : Hearing Bool Unit Bit (Bool × Bool)) = .done (true, true) :=
  Hearing.seam_of_seam_none (hearing := guess.hearing false) (path := [.heard true])
    (more := [.coin () true]) rfl rfl rfl

-- The process of the sequence after a path inside the first part, at its end, and past it.
example : (joined.hearing false).advance [.heard true] =
    some ((Hearing.coin () fun said => .done (true, said)).bind fun heard =>
      (drawFirst.hearing (guessOutput false heard)).map fun later => (heard, later)) :=
  Hearing.advance_bind_of_advance _ _ rfl
example : (joined.hearing false).advance pastSeam =
    ((drawFirst.hearing (guessOutput false (true, true))).map fun later =>
      ((true, true), later)).advance [.coin () false] :=
  Hearing.advance_bind_of_seam _ _ (rfl : (guess.hearing false).seam pastSeam = _)
example : (joined.hearing false).advance [.heard true] =
    ((guess.hearing false).advance [.heard true]).map (·.bind fun heard =>
      (drawFirst.hearing (guessOutput false heard)).map fun later => (heard, later)) :=
  Hearing.advance_bind_of_seam_none _ _ rfl
example : ((drawFirst.hearing true).map Prod.fst).advance [.coin () true] =
    ((drawFirst.hearing true).advance [.coin () true]).map (·.map Prod.fst) :=
  Hearing.advance_map _ _ _
example : ((drawFirst.hearing true).map Prod.fst).atCoin = true :=
  (Hearing.atCoin_map _ _).trans rfl
example : ((guess.hearing true).map Prod.fst).atCoin = false :=
  (Hearing.atCoin_map _ _).trans rfl

-- The block of the sequence's coins, drawn through the bind and the map.
example : ((drawFirst.hearing true).map Prod.fst).block =
    (fun drawn => (drawn.1, drawn.2.map Prod.fst)) <$> (drawFirst.hearing true).block :=
  Hearing.block_map _ _
example : ((Hearing.coin () fun said => .done (true, said)).bind fun heard =>
      (drawFirst.hearing (guessOutput false heard)).map fun later => (heard, later)).block =
    (Hearing.coin () fun said => (Hearing.done (true, said) : Hearing Bool Unit Bit _)).block >>=
      fun drawn => (fun more => (drawn.1 ++ more.1, more.2)) <$>
        (drawn.2.bind fun heard =>
          (drawFirst.hearing (guessOutput false heard)).map fun later => (heard, later)).block :=
  Hearing.block_bind _ _

/-- A block of the first's coin, drawn as one. -/
theorem drawnOne : (([.coin () true], .done (true, true)) :
      Path Bool Unit Bit × Hearing Bool Unit Bit (Bool × Bool)) ∈
    support (Hearing.coin () fun said => .done (true, said)).block := by
  simp [Hearing.block]

example : (Hearing.coin () fun said => .done (true, said)).advance [.coin () true] =
      some (Hearing.done (Message := Bool) (Coin := Bit) (true, true)) ∧
    Path.messages ([.coin () true] : Path Bool Unit Bit) = [] ∧
    (Hearing.done (Message := Bool) (Coin := Bit) (true, true)).atCoin = false :=
  Hearing.advance_of_mem_support_block drawnOne
example : ([.coin () true] : Path Bool Unit Bit) ≠ [] :=
  Hearing.ne_nil_of_mem_support_block rfl drawnOne

-- The bounds on blocks: a larger bound, inside a block, through a map and a bind. A bound
-- that is too small does not hold, as above.
example (claim : Bool) : (guess.hearing claim).blocksAtMost 3 :=
  Hearing.blocksAtMost_mono _ (guess_blocks claim) (by decide)
example (claim : Bool) : (drawFirst.hearing claim).blocksInside 1 :=
  Hearing.blocksInside_of_blocksAtMost _ (drawFirst_blocks claim)
example (claim : Bool) : (drawFirst.hearing claim).blocksInside 2 :=
  Hearing.blocksInside_mono _ (Hearing.blocksInside_of_blocksAtMost _ (drawFirst_blocks claim))
    (by decide)
example (claim : Bool) : ((drawFirst.hearing claim).map Prod.fst).blocksAtMost 1 :=
  Hearing.blocksAtMost_map _ _ (drawFirst_blocks claim)
example (claim : Bool) : ((drawFirst.hearing claim).map Prod.fst).blocksInside 1 :=
  Hearing.blocksInside_map _ _ (Hearing.blocksInside_of_blocksAtMost _ (drawFirst_blocks claim))
example (claim : Bool) : (joined.hearing claim).blocksAtMost (1 + 1) :=
  Hearing.blocksAtMost_bind (fun heard => Hearing.blocksAtMost_map _ _
    (drawFirst_blocks (guessOutput claim heard))) _ (guess_blocks claim)
example (claim said : Bool) :
    ((Hearing.done (true, said)).bind fun heard =>
      (drawFirst.hearing (guessOutput claim heard)).map fun later => (heard, later)).blocksInside
        (1 + 0) :=
  Hearing.blocksInside_bind (fun heard => Hearing.blocksAtMost_map _ _
    (drawFirst_blocks (guessOutput claim heard))) _ (count := 0) trivial

-- The backward maps of the sequence along segments.
example : joinedBack.along false [] (firstPath ++ [.coin () false]) (.inr ()) =
    (joinedBack.along false ([] ++ firstPath) [.coin () false] (.inr ())).bind
      (joinedBack.along false [] firstPath) :=
  Backward.along_append _ _ _ _ _ _
example : joinedBack.along true [] pastSeam (.inl ()) =
    ((keeps Bool Bool).along true [] pastSeam ()).map .inl :=
  Backward.seq_along_inl _ _ _ _ _ _ _ _
example : joinedBack.step false (pastSeam ++ [.heard false]) (.heard true) (.inr ()) =
    ((keeps Bool Unit).step (guessOutput false (true, true)) ([.coin () false] ++ [.heard false])
      (.heard true) ()).map .inr :=
  Backward.seq_step_past _ _ _ _ (Hearing.seam_append (rfl : (guess.hearing false).seam
    pastSeam = _) _) (by simp) _ _
example : joinedBack.step false firstPath (.coin () false) (.inr ()) = some (.inl ()) :=
  (Backward.seq_step_seam _ _ _ _ rfl _ _).trans rfl
example : joinedBack.last false (pastSeam ++ [.heard false]) () () = some (.inr ()) :=
  (Backward.seq_last_past _ _ _ _ (Hearing.seam_append (rfl : (guess.hearing false).seam
    pastSeam = _) _) (by simp) _ _).trans rfl
example : joinedBack.last false firstPath () () = some (.inl ()) :=
  (Backward.seq_last_seam _ _ _ _ rfl _ _).trans rfl
example : joinedBack.along false pastSeam [.heard false] (.inr ()) = some (.inr ()) :=
  (Backward.seq_along_past _ _ _ _ _ (rfl : (guess.hearing false).seam pastSeam = _)
    (by simp) _).trans rfl
example : joinedBack.along false firstPath [.coin () false, .heard false] (.inr ()) =
    some (.inl ()) :=
  (Backward.seq_along_seam _ _ _ _ rfl _ _ _).trans rfl

-- The process of the sequence inside the first part and past it.
example : (joined.hearing false).advance [.heard true] =
    ((guess.hearing false).advance [.heard true]).map fun hearing => hearing.bind fun heard =>
      (drawFirst.hearing (guessOutput false heard)).map fun later => (heard, later) :=
  Interaction.seq_advance_inside rfl
example : (joined.hearing false).advance pastSeam =
    ((drawFirst.hearing (guessOutput false (true, true))).advance [.coin () false]).map
      (·.map fun later => ((true, true), later)) :=
  Interaction.seq_advance_past (rfl : (guess.hearing false).seam pastSeam = _)

-- The laws of the record of the sequence at the instance.
example : ∃ former, (((keeps Bool Unit).first (guessOutput false (true, true)) ()).bind
      ((keeps Bool Bool).last false firstPath (guessOutput false (true, true)))) =
        some former ∧ guessSound.seqHolds guessOutput drawSound false firstPath (.inl former) :=
  guessSound.seq_back_seam drawSound rfl rfl (.inl rfl)
example : ∃ witness, joinedBack.first true (.inl ()) = some witness ∧ holdsTrue true witness :=
  guessSound.seq_start drawSound true (.inl ()) ⟨.inl rfl, fun _ _ _ found => by cases found⟩
example : ∃ before, joinedBack.step false pastSeam (.heard false) (.inr ()) = some before ∧
    guessSound.seqHolds guessOutput drawSound false pastSeam before :=
  guessSound.seq_heard drawSound false pastSeam false (.inr ())
    ⟨firstPath, (true, true), _, rfl, by simp, rfl, .inl rfl⟩
example : ∃ candidate, joinedBack.last false (pastSeam ++ [.heard false]) () () =
      some candidate ∧
    guessSound.seqHolds guessOutput drawSound false (pastSeam ++ [.heard false]) candidate :=
  guessSound.seq_finish drawSound false _ ((true, true), (false, false)) () () rfl ⟨rfl, rfl⟩
    trivial

end

end DemonstrandumTests.Theory.Compose.Seq
