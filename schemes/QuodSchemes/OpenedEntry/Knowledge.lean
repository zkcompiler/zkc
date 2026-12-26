module

public import QuodSchemes.OpenedEntry.Soundness
public import Demonstrandum.Theory.StateRestoration.Bound
public import Demonstrandum.Theory.Oracle.Salt

/-!
# An entry opened: knowledge at the ideal game of the commitment

The relation has a witness that matters: a true claim is in it with a vector exactly where every
entry of the vector is zero (`QuodSchemes.OpenedEntry.Relation.relates_iff`). The statement of
straight-line knowledge here is at the ideal game of the scheme's commitment. The player of that
game says each payload beside its commitment, and no hash is asked, so the bound does not depend on
what a commitment is. That the payload behind a root is what the rules of the tree extract from the
queries of its hash (`QuodSchemes.OpenedEntry.Tree.extract`) is said by the transfer of soundness
and not by this statement. The extractor reads the vector that the payload holds, its answer at
each position (`vectorOf`), from the commitment heard first on the path (`reading`), and the game
is the state-restoration game of the interaction at that extractor (`knowledgeGame`), won where the
decision accepts and the vector read is not in the relation with the claim.

The check reads one entry, so a vector that is zero at all positions but one is accepted with a
true claim wherever the sum of the two positions is a zero, and elsewhere where the natural drawn
is the other entry: three in four and one in four times one in the size, which is the error of a
block (`knowledgeError`, three in four and one in a thousand and twenty-four). The record of
knowledge (`idealKnows`) holds where the vector is in the relation; after a handle and two
positions where the claim is true and the payload's answer at their sum is zero; and at the end
where the payload's answer passes the check. From the start of the block, the probability over
its three coins that a vector off the relation passes is at most the share of the positions whose
answer is zero with the claim true, and one in the size at the others; the positions' sum is
uniform below the length whatever the first position is, so the bound is the error of a block
at the first and the second coin. At the last coin, a path off the record after two positions has
a nonzero answer or a false claim, so only the guess of the natural drawn passes. The error is
the value that a player attains, not a union over the coins of the block: the record bounds the
whole rest of the block from each coin (`block_le`).

So no player that asks a number of cells wins the game of knowledge with more than that number
and one, times the ratio of the drawing and the error of a block, at commitments of any type
(`knows_bounded`), and so at the scheme's library, the commitments of its tree and the line's slots
(`knows_at_table`). The bound
of soundness that knowledge gives is then weaker than the record of soundness's own, one in the
size a block, since a false claim has no witness while a true claim may have a vector off the
relation.

The template of straight-line knowledge (`Demonstrandum.Model.knows`) has no instance with this
extractor: its extractor is the call of code that performs no operation on the tag, the claim and
the proof (`Demonstrandum.Port.takes`, `Demonstrandum.GenericPart.straightLine`), and a proof holds
the root and one opening, not the leaves. Knowledge at the game over wire messages is not stated.
-/

namespace QuodSchemes.OpenedEntry.Knowledge

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation

/- The hearer in hand is read through its equations; the elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer

@[expose] public section

variable {I : Interpretation vocabulary} {Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-! ## The extractor -/

/-- The vector that a payload of the kind's label holds: the answer at each position. -/
def vectorOf (payload : Payload entriesLabel) : El I.carrier witnessType :=
  fun place => answerNat (read entriesLabel payload (positionAt place))

/-- The vector of the commitment heard first on a path, where it is of the kind's label. -/
def firstVector :
    Path (Heard (List UInt8) OracleLabel (Salted (fun _ => Unit) Payload)) (CoinTypeOf vocabulary)
      (CoinOf I) → Option (El I.carrier witnessType)
  | .heard (.oracle label held) :: _ =>
    if same : label = entriesLabel then some (vectorOf read (same ▸ held).2) else none
  | _ => none

/-- **The extractor's maps**: the vector read from the commitment heard first, carried back
along the path unchanged. -/
def reading :
    Backward (Heard (List UInt8) OracleLabel (Salted (fun _ => Unit) Payload))
      (CoinTypeOf vocabulary) (CoinOf I) (List UInt8 × El I.carrier .bool) Unit
      (El I.carrier witnessType) Unit (El I.carrier witnessType) where
  step _ _ _ candidate := some candidate
  first _ candidate := some candidate
  last _ path _ _ := firstVector read path

/-- The maps carry a vector back along any segment unchanged. -/
theorem reading_along (tagged : List UInt8 × El I.carrier .bool) :
    ∀ (before segment : Path (Heard (List UInt8) OracleLabel (Salted (fun _ => Unit) Payload))
      (CoinTypeOf vocabulary) (CoinOf I)) (candidate : El I.carrier witnessType),
      (reading read).along tagged before segment candidate = some candidate
  | _, [], _ => rfl
  | before, step :: rest, candidate => by
    rw [Backward.along, reading_along tagged (before ++ [step]) rest candidate]
    rfl

/-- The relation of the claim and a vector, at a tagged claim. -/
def related (tagged : List UInt8 × El I.carrier .bool) (witness : El I.carrier witnessType) :
    Prop :=
  inRelation I Zero.linked [] .bool witnessType tagged.2 witness

/-! ## The error of a block -/

/-- **The error of knowledge of a block**: three positions in the length whose answer is zero, and
one whose answer is the natural drawn with one in the size. -/
noncomputable def knowledgeError : ENNReal :=
  (length : ENNReal)⁻¹ * (3 + (size : ENNReal)⁻¹)

/-- The chance that an answer passes the check over the natural drawn: one where the claim is true
and the answer is zero, and one in the size otherwise. -/
noncomputable def answerError (answer : Nat) (claim : Bool) : ENNReal :=
  if claim = true ∧ answer = 0 then 1 else (size : ENNReal)⁻¹

theorem size_inv_le : (size : ENNReal)⁻¹ ≤ knowledgeError := by
  unfold knowledgeError
  calc (size : ENNReal)⁻¹ ≤ (length : ENNReal)⁻¹ :=
        ENNReal.inv_le_inv.mpr (by norm_num [size, length])
    _ ≤ (length : ENNReal)⁻¹ * (3 + (size : ENNReal)⁻¹) :=
        le_mul_of_one_le_right zero_le (le_add_right (by norm_num))

/-- The answers at all positions pass, over the natural drawn, with at most three and one in the
size, where they are not all zero with a true claim. -/
theorem sum_answerError_le (answer : Fin length → Nat) (claim : Bool)
    (off : ¬ (claim = true ∧ ∀ place, answer place = 0)) :
    ∑ place, answerError (answer place) claim ≤ 3 + (size : ENNReal)⁻¹ := by
  obtain ⟨other, apart⟩ : ∃ other, ¬ (claim = true ∧ answer other = 0) := by
    by_contra none
    have each := fun place => not_not.mp (not_exists.mp none place)
    exact off ⟨(each ⟨0, by decide⟩).1, fun place => (each place).2⟩
  have each : ∀ place, answerError (answer place) claim ≤ 1 := fun place => by
    unfold answerError
    split
    · exact le_rfl
    · exact ENNReal.inv_le_one.mpr (by norm_num [size])
  have atOther : answerError (answer other) claim = (size : ENNReal)⁻¹ := by
    simp only [answerError, apart, ite_false]
  change ∑ place : Fin 4, answerError (answer place) claim ≤ _
  rw [Fin.sum_univ_four]
  rcases other with ⟨_ | _ | _ | _ | _, below⟩
  · rw [show (3 : ENNReal) + (size : ENNReal)⁻¹ = (size : ENNReal)⁻¹ + 1 + 1 + 1 by ring]
    exact add_le_add (add_le_add (add_le_add atOther.le (each _)) (each _)) (each _)
  · rw [show (3 : ENNReal) + (size : ENNReal)⁻¹ = 1 + (size : ENNReal)⁻¹ + 1 + 1 by ring]
    exact add_le_add (add_le_add (add_le_add (each _) atOther.le) (each _)) (each _)
  · rw [show (3 : ENNReal) + (size : ENNReal)⁻¹ = 1 + 1 + (size : ENNReal)⁻¹ + 1 by ring]
    exact add_le_add (add_le_add (add_le_add (each _) (each _)) atOther.le) (each _)
  · rw [show (3 : ENNReal) + (size : ENNReal)⁻¹ = 1 + 1 + 1 + (size : ENNReal)⁻¹ by ring]
    exact add_le_add (add_le_add (add_le_add (each _) (each _)) (each _)) atOther.le
  · exact absurd below (by simp [length])

/-- The sum over a position drawn of a function at its sum with a first position, each with one in
the length, is the mean of the function over the positions. -/
theorem tsum_positions (first : Fin length) (f : Fin length → ENNReal) :
    ∑' second : CoinOf I positionCoin, (length : ENNReal)⁻¹ * f (Fin.add first second) =
      (length : ENNReal)⁻¹ * ∑ place, f place := by
  have : NeZero length := ⟨by decide⟩
  change ∑' second : Fin length, _ = _
  rw [tsum_fintype, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft first) _ _ fun _ => rfl

section Drawn

variable [∀ type, SampleableType (CoinOf I type)]

/-- A position drawn is each position with one in the length. -/
theorem position_uniform (second : CoinOf I positionCoin) :
    Pr{let x ← $ᵗ (CoinOf I positionCoin)}[x = second] = (length : ENNReal)⁻¹ :=
  (SampleableType.prEvent_uniformSample_eq_singleton_natCard
    (α := CoinOf I positionCoin) second).trans (by
      show ((Nat.card (Fin length) : Nat) : ENNReal)⁻¹ = _
      rw [Nat.card_eq_fintype_card, Fintype.card_fin])

/-- Over the natural drawn, an event that implies that an answer passes the check has at most the
chance that the answer passes. -/
theorem drawn_le (answer : Nat) (claim : Bool) {X : Type} (make : CoinOf I targetCoin → X)
    (event : X → Prop) (sub : ∀ drawn, event (make drawn) → passes answer drawn claim = true) :
    Pr{let x ← make <$> ($ᵗ (CoinOf I targetCoin))}[event x] ≤ answerError answer claim := by
  rw [prEvent_map]
  unfold answerError
  split
  · exact prEvent_le_one (m := ProbComp) _
  · rename_i apart
    refine (prEvent_mono _ _ _ fun drawn happens => ?_).trans ((guess_le answer).trans
      (le_of_eq (one_div _)))
    rcases (passes_iff _ _ _).mp (sub drawn happens) with guessed | zero
    · exact guessed
    · exact absurd zero apart

/-- **The bound of the rest of a block from the second position**: an event that implies that the
answer at the sum of the positions passes the check, with the answers off the relation, has at
most the error of a block. The sum is uniform below the length whatever the first position is. -/
theorem block_le (answer : Fin length → Nat) (claim : Bool) (first : Fin length) {X : Type}
    (make : CoinOf I positionCoin → CoinOf I targetCoin → X) (event : X → Prop)
    (sub : ∀ second drawn, event (make second drawn) →
      passes (answer (Fin.add first second)) drawn claim = true ∧
        ¬ (claim = true ∧ ∀ place, answer place = 0)) :
    Pr{let x ← ($ᵗ (CoinOf I positionCoin)) >>= fun second =>
        (fun drawn => make second drawn) <$> ($ᵗ (CoinOf I targetCoin))}[event x] ≤
      knowledgeError := by
  rw [prEvent_bind_eq_tsum]
  by_cases all : claim = true ∧ ∀ place, answer place = 0
  · have none : ∀ second : CoinOf I positionCoin,
        Pr{let x ← (fun drawn => make second drawn) <$> ($ᵗ (CoinOf I targetCoin))}[event x] =
          0 := fun second => by
      rw [prEvent_map]
      exact (prEvent_eq_zero_iff _ _).mpr fun drawn _ happens =>
        absurd all (sub second drawn happens).2
    simp only [none, mul_zero, tsum_zero, zero_le]
  · calc ∑' second : CoinOf I positionCoin,
          Pr{let x ← $ᵗ (CoinOf I positionCoin)}[x = second] *
            Pr{let x ← (fun drawn => make second drawn) <$> ($ᵗ (CoinOf I targetCoin))}[event x]
        ≤ ∑' second : CoinOf I positionCoin, (length : ENNReal)⁻¹ *
            answerError (answer (Fin.add first second)) claim :=
          tsum_le_tsum fun second => by
            rw [position_uniform second]
            gcongr
            exact drawn_le _ _ _ _ fun drawn happens => (sub second drawn happens).1
      _ = (length : ENNReal)⁻¹ * ∑ place, answerError (answer place) claim :=
          tsum_positions first fun place => answerError (answer place) claim
      _ ≤ knowledgeError := by
          unfold knowledgeError
          gcongr
          exact sum_answerError_le answer claim all

end Drawn

/-! ## The record of knowledge -/

/-- The payload's answer at the sum of two positions. -/
def answerAt (held : Unit × Payload entriesLabel) (first second : Fin length) : Nat :=
  answerNat (read entriesLabel held.2 (positionAt (first + second)))

/-- The predicate of the record: the vector is in the relation with the claim; or the path is a
handle of the kind's label and two positions, the claim is true and the payload's answer at their
sum is zero; or the path is a handle, two positions and a natural at which the payload's answer
passes the check; and the vector is the payload's. -/
def known (tagged : List UInt8 × El I.carrier .bool)
    (path : Path (Heard (List UInt8) OracleLabel (Salted (fun _ => Unit) Payload))
      (CoinTypeOf vocabulary) (CoinOf I)) (candidate : El I.carrier witnessType) : Prop :=
  related tagged candidate ∨
    (∃ (held : Unit × Payload entriesLabel) (first second : Fin length),
      path = [.heard (.oracle entriesLabel held), .coin positionCoin first,
        .coin positionCoin second] ∧ candidate = vectorOf read held.2 ∧ tagged.2 = true ∧
        answerAt read held first second = 0) ∨
    ∃ (held : Unit × Payload entriesLabel) (first second : Fin length) (drawn : Fin size),
      path = fullPath held first second drawn ∧ candidate = vectorOf read held.2 ∧
        passes (answerAt read held first second) drawn tagged.2 = true

/-- A path whose last step is a value heard is neither of the record's paths after a handle. -/
theorem known_heard {tagged : List UInt8 × El I.carrier .bool}
    {path : Path (Heard (List UInt8) OracleLabel (Salted (fun _ => Unit) Payload))
      (CoinTypeOf vocabulary) (CoinOf I)} {message} {candidate : El I.carrier witnessType}
    (holds : known read tagged (path ++ [.heard message]) candidate) :
    related tagged candidate := by
  rcases holds with inside | ⟨_, _, _, same, _⟩ | ⟨_, _, _, _, same, _⟩
  · exact inside
  · have last := congrArg List.getLast? same
    simp at last
  · have last := congrArg List.getLast? same
    simp at last

/-- Off the relation, the record along a handle, two positions and a natural is the payload's
vector, whose answer at the sum of the positions passes the check. -/
theorem known_full {tagged : List UInt8 × El I.carrier .bool}
    {candidate : El I.carrier witnessType} {held : Unit × Payload entriesLabel}
    {first second : Fin length} {drawn : Fin size} (unrelated : ¬ related tagged candidate)
    (holds : known read tagged (fullPath held first second drawn) candidate) :
    candidate = vectorOf read held.2 ∧
      passes (answerAt read held first second) drawn tagged.2 = true := by
  rcases holds with inside | ⟨_, _, _, same, _⟩ |
      ⟨held', first', second', drawn', same, rfl, passed⟩
  · exact absurd inside unrelated
  · simp [fullPath] at same
  · simp only [fullPath, List.cons.injEq, Path.Step.heard.injEq, Heard.oracle.injEq, heq_eq_eq,
      true_and, and_true] at same
    obtain ⟨rfl, onFirst, onSecond, onDrawn⟩ := same
    rw [eq_of_heq (Path.Step.coin.inj onFirst).2, eq_of_heq (Path.Step.coin.inj onSecond).2,
      eq_of_heq (Path.Step.coin.inj onDrawn).2]
    exact ⟨rfl, passed⟩

/-- **The record of knowledge at the ideal interaction**: an accepted transcript has its answer
passing the check, and a
path off the relation reaches it from the start of the block with at most the error of a block,
and from the last coin with at most one in the size. -/
noncomputable def idealKnows [∀ type, SampleableType (CoinOf I type)] (profile : Nat) :
    RoundByRound ((idealNames I profile).acceptance.ideal (fun _ => Unit) read)
      (related (I := I)) (fun _ (_ : Unit) => True) (reading read)
      (fun _ _ => knowledgeError) where
  holds := known read
  start _ candidate held := ⟨candidate, rfl, held.resolve_right fun rest => by
    rcases rest with ⟨_, _, _, empty, _⟩ | ⟨_, _, _, _, empty, _⟩ <;> cases empty⟩
  heard _ _ _ candidate held := ⟨candidate, rfl, .inl (known_heard read held)⟩
  finish tagged path transcript _ _ found accepted _ := by
    rw [idealAcceptance_hearing] at found
    obtain ⟨held, first, second, drawn, rfl, rfl⟩ := idealHearing_done found
    exact ⟨vectorOf read held.2, by simp [reading, firstVector, fullPath],
      .inr (.inr ⟨held, first, second, drawn, rfl, rfl,
        (ideal_accepts_iff read profile tagged held first second drawn).mp accepted⟩)⟩
  bound tagged path hearing found atCoin := by
    rw [idealAcceptance_hearing] at found
    have fresh : ∀ (segment : Path (Heard (List UInt8) OracleLabel
        (Salted (fun _ => Unit) Payload)) (CoinTypeOf vocabulary) (CoinOf I))
        (candidate : El I.carrier witnessType),
        ¬ (∃ before, (reading read).along tagged path segment candidate = some before ∧
          known read tagged path before) → ¬ known read tagged path candidate :=
      fun segment candidate outside inside =>
        outside ⟨candidate, reading_along read tagged path segment candidate, inside⟩
    have offRelation : ∀ held : Unit × Payload entriesLabel,
        ¬ related tagged (vectorOf read held.2) →
          ¬ (tagged.2 = true ∧ ∀ place, entryOf (vectorOf read held.2) place = 0) :=
      fun _ unrelated all => unrelated ((relates_iff _ _).mpr all)
    obtain ⟨held, ⟨rfl, rfl⟩ | ⟨first, rfl, rfl⟩ | ⟨first, second, rfl, rfl⟩⟩ :=
      idealHearing_atCoin found atCoin
    · rw [positionHearing_block]
      refine prEvent_bind_le_of_forall_le_of_support (m := ProbComp) _ _ _
        fun (first : Fin length) _ => ?_
      refine block_le (entryOf (vectorOf read held.2)) tagged.2 first _ _ fun second drawn => ?_
      rintro ⟨candidate, after, outside⟩
      have unrelated := fun inside => fresh _ candidate outside (.inl inside)
      obtain ⟨rfl, passed⟩ := known_full read unrelated after
      exact ⟨passed, offRelation held unrelated⟩
    · rw [secondHearing_block]
      refine block_le (entryOf (vectorOf read held.2)) tagged.2 first _ _ fun second drawn => ?_
      rintro ⟨candidate, after, outside⟩
      have unrelated := fun inside => fresh _ candidate outside (.inl inside)
      obtain ⟨rfl, passed⟩ := known_full read unrelated after
      exact ⟨passed, offRelation held unrelated⟩
    · rw [targetHearing_block]
      by_cases zeroHere : tagged.2 = true ∧ answerAt read held first second = 0
      · rw [prEvent_map]
        refine le_of_eq_of_le ((prEvent_eq_zero_iff _ _).mpr fun drawn _ happens => ?_) zero_le
        obtain ⟨candidate, after, outside⟩ := happens
        have unrelated := fun inside => fresh _ candidate outside (.inl inside)
        obtain ⟨rfl, _⟩ := known_full read unrelated after
        exact fresh _ _ outside (.inr (.inl ⟨held, first, second, rfl, rfl, zeroHere⟩))
      · refine (drawn_le (answerAt read held first second) tagged.2 _ _ fun drawn => ?_).trans ?_
        · rintro ⟨candidate, after, outside⟩
          have unrelated := fun inside => fresh _ candidate outside (.inl inside)
          exact (known_full read unrelated after).2
        · unfold answerError
          split
          · rename_i zero
            exact absurd zero zeroHere
          · exact size_inv_le

/-! ## The game of knowledge and its bound -/

variable [∀ label, DecidableEq (Payload label)] [DecidableEq (El I.carrier .bool)]
  (Com : OracleLabel → Type) [∀ label, DecidableEq (Com label)]

/-- **The game of straight-line knowledge at the ideal game of the commitment**: the player
gives a tagged claim, the values heard and the empty output; it wins where the decision accepts
and the vector that the extractor reads from the commitment heard first is not in the relation
with the claim. -/
noncomputable def knowledgeGame [∀ type, SampleableType (CoinOf I type)] (profile : Nat)
    (drawing : Drawing (CoinTypeOf vocabulary) (CoinOf I)) : Game :=
  ((idealNames I profile).acceptance.ideal Com read).stateRestoration drawing (related (I := I))
    (fun _ (_ : Unit) => True) ((reading read).comap Heard.unsalted).extract

/-- **The bound of knowledge at the ideal game**: no player that asks a number of cells wins
with more than that number and one, times the ratio of the drawing and the error of a block. -/
theorem knows_bounded [∀ type, SampleableType (CoinOf I type)]
    (profile : Nat) (drawing : Drawing (CoinTypeOf vocabulary) (CoinOf I)) :
    (knowledgeGame read Com profile drawing).bounded fun budget =>
      ((budget cells + 1 : Nat) : ENNReal) * (drawing.ratio * knowledgeError) :=
  RoundByRound.stateRestoration ((idealKnows read profile).salted Com) drawing 1
    (idealNames_blocks read Com profile) knowledgeError fun _ _ => le_rfl

end

/-! ## At the scheme's table -/

@[expose] public section

open Demonstrandum.Opening (ComOf)
open QuodSchemes.OpenedEntry (L)
open QuodSchemes.OpenedEntry.Stage (coins)
open QuodSchemes.OpenedEntry.Soundness (blockRatio)
open QuodSchemes.OpenedEntry.Tree (grounds)
open scoped Classical

attribute [local instance] coins

/-- **The bound of knowledge at the scheme's table**: at the scheme's library, the commitments and
the payloads of its tree, both said by the player, and the drawing of the line's slots, three coins
a block at the ratio of three slots of one byte. -/
theorem knows_at_table :
    (knowledgeGame Tree.rules.read (ComOf L grounds) 0
      (slotDrawing L 1 3)).bounded fun budget =>
        ((budget cells + 1 : Nat) : ENNReal) * (4913 / 4096 * knowledgeError) := by
  have bound := knows_bounded Tree.rules.read (ComOf L grounds) 0 (slotDrawing L 1 3)
  rwa [show (slotDrawing L 1 3).ratio = 4913 / 4096 from blockRatio] at bound

/-- **The range of the bound of knowledge**: the bound at the scheme's table is below one exactly
at a budget of no cell asked, and above one from one cell on. The error of a block is three in
four and one in a thousand and twenty-four at the scheme's length and size, so the bound says
something of a player that asks nothing only. The range is that of the stated bound and not of
what a player attains. -/
theorem knows_range (asked : Nat) :
    ((asked + 1 : Nat) : ENNReal) * (4913 / 4096 * knowledgeError) < 1 ↔ asked = 0 := by
  have none : ((0 + 1 : Nat) : ENNReal) * (4913 / 4096 * knowledgeError) < 1 := by
    unfold knowledgeError length size
    refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]
  have one : 1 < ((1 + 1 : Nat) : ENNReal) * (4913 / 4096 * knowledgeError) := by
    unfold knowledgeError length size
    refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]
  constructor
  · intro below
    by_contra positive
    have more : 1 + 1 ≤ asked + 1 := by omega
    exact absurd below (not_lt.mpr (one.le.trans (mul_le_mul' (Nat.cast_le.mpr more) le_rfl)))
  · rintro rfl
    exact none

end

end QuodSchemes.OpenedEntry.Knowledge
