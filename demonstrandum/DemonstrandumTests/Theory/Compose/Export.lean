module

public import Demonstrandum.Theory.Compose.Inside
public import Demonstrandum.Theory.Transport.Frames
public import DemonstrandumTests.Theory.Compose.Seq
public import Mathlib.Algebra.Field.ZMod
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
What a protocol exports, at two protocols.

The first is two checks of one transcript with one coin, as one description: a value is heard
and a coin of the field of 251 elements is said, and the decision accepts where the value plus
the coin times the second element of the claim is the first plus the coin times the first, and
the value plus the coin times the first is the first plus the coin times the second. Where the
two elements differ, the two checks pass together only at the coin zero, so the error of its
one block is one over 251, and it is attained where the value heard is the first element.
Either check alone passes at other coins.

The second is the sequence of the two one-coin interactions of the tests of a sequence, each
exported, and the export of their sequence: its interaction is the sequence, its output the
second's, and its number of blocks the sum of the two.

Last, two protocols that one table serves, each under its own root: no line of one is a line
of the other, while under one root the same claim and messages are the same line.
-/

namespace DemonstrandumTests.Theory.Compose.Export

open Demonstrandum OracleSpec OracleComp DemonstrandumTests.Theory.Compose.Seq

/-- Two hundred fifty-one is prime, so its integers modulo it are a field. -/
local instance : Fact (Nat.Prime 251) := ⟨by norm_num⟩

@[expose] public section

/-- The field of 251 elements. -/
abbrev Small := ZMod 251

/-- A coin of the field. -/
abbrev SmallCoin : Unit → Type := fun _ => Small

/-! ## Two checks with one coin -/

/-- The claim is two elements, and the relation is that they are the same. -/
def same (claim : Small × Small) (_ : Unit) : Prop := claim.1 = claim.2

/-- The first check: the value plus the coin times the second element is the first plus the
coin times the first. -/
def firstCheck (claim : Small × Small) (value coin : Small) : Prop :=
  value + coin * claim.2 = claim.1 + coin * claim.1

/-- The second check: the value plus the coin times the first element is the first plus the
coin times the second. -/
def secondCheck (claim : Small × Small) (value coin : Small) : Prop :=
  value + coin * claim.1 = claim.1 + coin * claim.2

/-- A value is heard and a coin is said; the decision accepts where both checks pass. -/
def twoChecks : Interaction Small Unit SmallCoin (Small × Small) (Small × Small) Unit where
  hearing _ := .hear fun value => .coin () fun coin => .done (value, coin)
  accepts claim transcript _ :=
    firstCheck claim transcript.1 transcript.2 ∧ secondCheck claim transcript.1 transcript.2

/-- Backward maps that keep a candidate. -/
def keepsSmall : Backward Small Unit SmallCoin (Small × Small) Unit Unit Unit Unit where
  step _ _ _ candidate := some candidate
  first _ candidate := some candidate
  last _ _ _ witness := some witness

theorem keepsSmall_along (claim : Small × Small) (segment before : Path Small Unit SmallCoin)
    (candidate : Unit) : keepsSmall.along claim before segment candidate = some candidate := by
  induction segment generalizing before with
  | nil => rfl
  | cons step rest kept =>
    show (keepsSmall.along claim (before ++ [step]) rest candidate).bind _ = _
    rw [kept]
    rfl

/-- The predicate of the record: the elements are the same, or the path is a value heard and a
coin at which both checks pass. -/
def sameOrPasses (claim : Small × Small) (path : Path Small Unit SmallCoin) (_ : Unit) : Prop :=
  same claim () ∨ ∃ value coin, path = [.heard value, .coin () coin] ∧
    firstCheck claim value coin ∧ secondCheck claim value coin

theorem twoChecks_done {claim : Small × Small} {path : Path Small Unit SmallCoin}
    {transcript : Small × Small}
    (found : (twoChecks.hearing claim).advance path = some (.done transcript)) :
    path = [.heard transcript.1, .coin () transcript.2] := by
  rcases path with _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨step, rest⟩⟩⟩ <;>
    simp [twoChecks, Hearing.advance] at found
  subst found
  rfl

theorem twoChecks_coin {claim : Small × Small} {path : Path Small Unit SmallCoin}
    {after : Hearing Small Unit SmallCoin (Small × Small)}
    (found : (twoChecks.hearing claim).advance path = some after) (coin : after.atCoin = true) :
    ∃ value, path = [.heard value] ∧ after = .coin () fun coin => .done (value, coin) := by
  rcases path with _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨_ | ⟨⟨⟩, _⟩, _ | ⟨step, rest⟩⟩⟩ <;>
    simp [twoChecks, Hearing.advance] at found
  · subst found; simp [Hearing.atCoin] at coin
  · exact ⟨_, rfl, found.symm⟩
  · subst found; simp [Hearing.atCoin] at coin

/-- Where the two elements differ, both checks pass only at the coin zero: their difference
is two times the coin times the difference of the elements. -/
theorem coin_zero {claim : Small × Small} (different : ¬ same claim ()) {value coin : Small}
    (first : firstCheck claim value coin) (second : secondCheck claim value coin) :
    coin = 0 := by
  have product : (2 * coin) * (claim.2 - claim.1) = 0 := by
    unfold firstCheck at first
    unfold secondCheck at second
    linear_combination first - second
  rcases mul_eq_zero.mp product with twice | apart
  · rcases mul_eq_zero.mp twice with two | zero
    · exact absurd two (by decide)
    · exact zero
  · exact absurd (sub_eq_zero.mp apart).symm different

/-- The event of the bound at the block after a value heard, as an event of the coin. -/
theorem block_event (claim : Small × Small) (value : Small) :
    Pr{let drawn ← (Hearing.coin (Message := Small) () fun coin =>
        Hearing.done (Coin := SmallCoin) (value, coin)).block}[
      ∃ candidate, sameOrPasses claim ([.heard value] ++ drawn.1) candidate ∧
        ¬ ∃ before, keepsSmall.along claim [.heard value] drawn.1 candidate = some before ∧
          sameOrPasses claim [.heard value] before] =
      Pr{let coin ← $ᵗ Small}[(same claim () ∨
        firstCheck claim value coin ∧ secondCheck claim value coin) ∧ ¬ same claim ()] := by
  simp [Hearing.block, keepsSmall_along, sameOrPasses]

/-- A coin is zero with one over 251. -/
theorem coin_is_zero : Pr{let coin ← $ᵗ Small}[coin = 0] = 1 / 251 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card, one_div]
  simp

/-- The error of the block is at most one over 251. -/
theorem bound_after_value (claim : Small × Small) (value : Small) :
    Pr{let coin ← $ᵗ Small}[(same claim () ∨
        firstCheck claim value coin ∧ secondCheck claim value coin) ∧ ¬ same claim ()] ≤
      1 / 251 := by
  refine le_of_le_of_eq (prEvent_mono _ _ _ fun coin event => ?_) coin_is_zero
  obtain ⟨held | ⟨first, second⟩, different⟩ := event
  · exact absurd held different
  · exact coin_zero different first second

/-- The two checks are round by round sound with the error one over 251 at their one block. -/
noncomputable def checksSound :
    RoundByRound twoChecks same (fun _ (_ : Unit) => True) keepsSmall (fun _ _ => 1 / 251) where
  holds := sameOrPasses
  start _ candidate held := ⟨candidate, rfl, by
    rcases held with held | ⟨_, _, empty, _⟩
    · exact held
    · simp at empty⟩
  heard _ _ _ candidate held := ⟨candidate, rfl, by
    rcases held with held | ⟨_, _, extended, _⟩
    · exact .inl held
    · have last := congrArg List.getLast? extended
      simp at last⟩
  finish _ _ transcript _ _ found accepted _ := by
    rw [twoChecks_done found]
    exact ⟨(), rfl, .inr ⟨_, _, rfl, accepted⟩⟩
  bound claim _ _ found coin := by
    obtain ⟨value, rfl, rfl⟩ := twoChecks_coin found coin
    exact le_of_eq_of_le (block_event claim value) (bound_after_value claim value)

/-- After the value zero, the hearing process stands at the block of the coin. -/
example : (twoChecks.hearing (0, 1)).advance [.heard 0] =
    some (.coin () fun coin => .done (0, coin)) := rfl

/-- The recorded error is attained: at the claim of zero and one, where the value heard is
zero, both checks pass at the coin zero alone. -/
theorem bound_attained :
    Pr{let drawn ← (Hearing.coin (Message := Small) () fun coin =>
        Hearing.done (Coin := SmallCoin) ((0 : Small), coin)).block}[
      ∃ candidate, checksSound.holds (0, 1) ([.heard 0] ++ drawn.1) candidate ∧
        ¬ ∃ before, keepsSmall.along (0, 1) [.heard 0] drawn.1 candidate = some before ∧
          checksSound.holds (0, 1) [.heard 0] before] = 1 / 251 := by
  rw [show checksSound.holds = sameOrPasses from rfl, block_event, ← coin_is_zero]
  refine prEvent_congr _ _ _ fun coin => ?_
  have different : ¬ same ((0 : Small), (1 : Small)) () := by
    unfold same
    decide
  constructor
  · rintro ⟨held | ⟨first, second⟩, -⟩
    · exact absurd held different
    · exact coin_zero different first second
  · rintro rfl
    exact ⟨.inr ⟨by unfold firstCheck; decide, by unfold secondCheck; decide⟩, different⟩

-- The honest transcript at a claim of two same elements is accepted at every coin; at the
-- claim of zero and one, the value zero and the coin zero pass both checks.
example (element value coin : Small) (honest : value = element) :
    twoChecks.accepts (element, element) (value, coin) () := by
  subst honest
  exact ⟨rfl, rfl⟩
example : twoChecks.accepts (0, 1) (0, 0) () := by
  unfold twoChecks firstCheck secondCheck
  decide

-- Either check alone is weaker: at the claim of zero and one, the value one and the coin one
-- pass the second check and not the first, and the decision rejects.
example : secondCheck (0, 1) 1 1 := by
  unfold secondCheck
  decide
example : ¬ firstCheck (0, 1) 1 1 := by
  unfold firstCheck
  decide
example : ¬ twoChecks.accepts (0, 1) (1, 1) () := by
  unfold twoChecks firstCheck secondCheck
  decide

/-! ## Exports -/

/-- What the two checks export over their interaction: their record, with the error one over
251 at their one block. -/
noncomputable def checksExport : Export twoChecks same (fun _ (_ : Unit) => True) where
  Candidate := Unit
  back := keepsSmall
  error _ _ := 1 / 251
  record := checksSound

example (claim : Small × Small) (path : Path Small Unit SmallCoin) :
    checksExport.error claim path = 1 / 251 := rfl

-- The bound on blocks is of the interaction, not of the export: one block, and not none.
example (claim : Small × Small) : (twoChecks.hearing claim).blocksAtMost 1 := fun _ _ => trivial
example (claim : Small × Small) : ¬ (twoChecks.hearing claim).blocksAtMost 0 := fun atMost =>
  atMost 0

/-- What the first part of the tests of a sequence exports: its output claim is that its
claim holds or the two bits are the same. -/
noncomputable def guessExport : Export guess holdsTrue holdsTrue where
  Candidate := Unit
  back := keeps Bool Bool
  error _ _ := 1 / 2
  record := guessSound

/-- What the second part exports. -/
noncomputable def drawExport : Export drawFirst holdsTrue (fun _ (_ : Unit) => True) where
  Candidate := Unit
  back := keeps Bool Unit
  error _ _ := 1 / 2
  record := drawSound

/-- The export of the two in sequence, the second at the first's output claim. -/
noncomputable def joinedExport := guessExport.seq guessOutput drawExport

-- It is over the sequence of the two interactions; the blocks of the sequence are counted as
-- the sum, from the bound of each part.
noncomputable example : Export joined holdsTrue (fun _ (_ : Unit) => True) := joinedExport
example (claim : Bool) : (joined.hearing claim).blocksAtMost (1 + 1) :=
  Interaction.seq_blocksAtMost guess_blocks drawFirst_blocks claim

-- Its error at the block of the two coins is the sum of the two parts' errors.
example (claim heard : Bool) : joinedExport.error claim [.heard heard] = 1 / 2 + 1 / 2 :=
  merged_error claim heard

-- Its decision accepts at an accepted transcript.
example : joined.accepts false ((true, true), (false, false)) () := ⟨rfl, rfl⟩

-- A decision accepts at most the output that the function gives: the first part does not
-- accept another output.
example : ¬ guess.accepts false (true, false) true := by
  simp [guess, guessOutput]

/-! ### At acceptance -/

-- The whole has no output and its output relation always holds, so its export gives the
-- export at acceptance: soundness of the claims that hold, with nothing extracted.
noncomputable example : Export joined.acceptance (fun claim (_ : Unit) => ∃ witness,
    holdsTrue claim witness) (fun _ (_ : Unit) => True) :=
  joinedExport.atAcceptance fun _ _ _ _ => ⟨(), trivial⟩

-- The control: the first part alone accepts the output false, which has no witness of its
-- output relation, so its export gives no export at acceptance by this rule.
example : ¬ ∀ claim transcript result, guess.accepts claim transcript result →
    ∃ witness, holdsTrue result witness := fun witnessed => by
  obtain ⟨_, held⟩ := witnessed false (true, false) false rfl
  exact Bool.false_ne_true held

/-! ## Two roots on one table -/

/-- A bit as one byte, zero or one. -/
def bits : Frames Bool where
  frame bit := [if bit then 1 else 0]
  next
    | 0 :: rest => some (false, rest)
    | 1 :: rest => some (true, rest)
    | _ => none
  nonempty _ := by simp
  readsBack bit rest := by cases bit <;> rfl
  canonical bytes bit rest found := by
    split at found
    · cases found; rfl
    · cases found; rfl
    · cases found

/-- The line of a protocol under its root, on the table that serves both: its claim and the
bits it heard, framed. -/
def lineUnder (root : Bool) (claim : Bool) (heard : List Bool) : List UInt8 :=
  framedLine bits bits bits (root, claim, heard)

/-- The first protocol under the root zero and the second under the root one have no line in
common, whatever their claims and messages. -/
example (claim claim' : Bool) (heard heard' : List Bool) :
    lineUnder false claim heard ≠ lineUnder true claim' heard' :=
  framedLine_apart bits bits bits (by decide) (claim, heard) (claim', heard')

-- The same claim and messages under the two roots are two lines; under one root, the line
-- of the root, the claim and the messages, each framed.
example : lineUnder false true [false] ≠ lineUnder true true [false] := by decide
example : lineUnder true true [false] = [1, 1, 0] := rfl
example : lineUnder false true [false] = [0, 1, 0] := rfl

end

end DemonstrandumTests.Theory.Compose.Export
