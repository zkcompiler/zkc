module

public import Quod.Bytes.Digest
public import Quod.Bytes.Digest.Packed
import all Quod.Bytes.Digest

/-!
# SHA-256 of packed bytes is SHA-256

`Sha256.packed` of `Quod.Bytes.Digest.Packed`, which the kernel computes, and `Sha256.hash` of
`Quod.Bytes.Digest`, which is compiled, are one function: at every sequence of bytes the first
gives the natural of the 32 bytes that the second gives (`Sha256.packed_of`).

The proof goes through a form that is neither: the schedule as a function of every position, with
no end (`scheduled`), and the rounds and the blocks as recursions on their count (`State.rounds`,
`State.blocks`). The loops of `hash` reach it by their invariants (`foldl_attach`), and so do the
packed rounds, whose window is sixteen words of that schedule (`windowAt`). It opens
`Quod.Bytes.Digest` privately, since the pieces of `hash` are private there.
-/

namespace Quod.Datum.Sha256

open Bytes

/-! ## Loops -/

/-- What a loop over positions keeps, from before the first of them to after the last. -/

private theorem foldl_attach {β : Type} (holds : Nat → β → Prop) :
    ∀ (count start : Nat) (positions : List Nat) (_ : positions = List.range' start count)
      (step : β → {x // x ∈ positions} → β) (first : β), holds start first →
      (∀ value position, holds position.1 value → holds (position.1 + 1) (step value position)) →
      holds (start + count) (positions.attach.foldl step first)
  | 0, _, _, rfl, _, _, base, _ => base
  | count + 1, start, _, same, step, first, base, keeps => by
    rw [List.range'_succ] at same
    subst same
    rw [show start + (count + 1) = start + 1 + count by omega, List.attach_cons, List.foldl_cons,
      List.foldl_map]
    exact foldl_attach holds count (start + 1) _ rfl _ _ (keeps _ ⟨start, _⟩ base)
      (fun value ⟨position, member⟩ => keeps value ⟨position, List.mem_cons_of_mem _ member⟩)

/-! ## The schedule -/

/-- The word at a position of a block, given by its bytes. -/
private def wordAt (block : Fin 64 → UInt8) (position : Nat) (inRange : position < 16) : UInt32 :=
  ((block ⟨4 * position, by omega⟩).toUInt32 <<< 24) |||
    ((block ⟨4 * position + 1, by omega⟩).toUInt32 <<< 16) |||
    ((block ⟨4 * position + 2, by omega⟩).toUInt32 <<< 8) |||
    (block ⟨4 * position + 3, by omega⟩).toUInt32

/-- The words of the schedule of a block, without an end. -/
private def scheduled (block : Fin 64 → UInt8) (position : Nat) : UInt32 :=
  if early : position < 16 then wordAt block position early
  else
    let w15 := scheduled block (position - 15)
    let w2 := scheduled block (position - 2)
    scheduled block (position - 16) +
      (rotateRight w15 7 ^^^ rotateRight w15 18 ^^^ (w15 >>> 3)) + scheduled block (position - 7) +
      (rotateRight w2 17 ^^^ rotateRight w2 19 ^^^ (w2 >>> 10))
termination_by position

private theorem getElem_schedule (block : Fin 64 → UInt8) (position : Nat)
    (inRange : position < 64) : (schedule block)[position] = scheduled block position := by
  have fill := foldl_attach (β := Vector UInt32 64)
    (fun reached words => ∀ i (inRange : i < 64), i < reached → words[i] = scheduled block i)
  simp [schedule]
  refine fill 48 16 _ rfl _ _ ?_ ?_ position inRange inRange
  · refine fill 16 0 _ rfl _ _ (fun i _ below => absurd below (Nat.not_lt_zero _)) ?_
    intro words ⟨i, member⟩ same j inRange below
    have early : i < 16 := by simpa using member
    rw [Vector.getElem_set]
    split
    · subst_vars
      rw [scheduled, dite_eq_left early]
      rfl
    · exact same j inRange (by simp at *; omega)
  · intro words ⟨i, member⟩ same j inRange below
    have late : 16 ≤ i ∧ i < 64 := by simpa using member
    have before (less : Nat) (positive : 0 < less) (small : less ≤ 16) :
        words[i - less] = scheduled block (i - less) :=
      same (i - less) (by omega) (show i - less < i by omega)
    rw [Vector.getElem_set]
    split
    · subst_vars
      rw [scheduled, dite_eq_right (show ¬ i < 16 by omega), before 16, before 15, before 7,
        before 2]
        <;> decide
    · exact same j inRange (by simp at *; omega)

/-! ## The rounds -/

/-- The words of a state. -/
private structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- The state after a round with a constant and a word of the schedule. -/
private def State.step (constant word : UInt32) (s : State) : State :=
  let t1 := s.h + (rotateRight s.e 6 ^^^ rotateRight s.e 11 ^^^ rotateRight s.e 25) +
    ((s.e &&& s.f) ^^^ (~~~s.e &&& s.g)) + constant + word
  let t2 := (rotateRight s.a 2 ^^^ rotateRight s.a 13 ^^^ rotateRight s.a 22) +
    ((s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c))
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- The constant of a round. -/
private def constantAt (position : Nat) : UInt32 :=
  roundConstants.toList[position]?.getD 0

/-- The state after a number of rounds of a block. -/
private def State.rounds (block : Fin 64 → UInt8) (first : State) : Nat → State
  | 0 => first
  | count + 1 => (first.rounds block count).step (constantAt count) (scheduled block count)

private def State.plus (s t : State) : State :=
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

private def State.ofVector (state : Vector UInt32 8) : State :=
  ⟨state[0], state[1], state[2], state[3], state[4], state[5], state[6], state[7]⟩

/-- Eight words, as the loop over the rounds holds them. -/
private abbrev Words := UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

private def State.ofWords (words : Words) : State :=
  ⟨words.1, words.2.1, words.2.2.1, words.2.2.2.1, words.2.2.2.2.1, words.2.2.2.2.2.1,
    words.2.2.2.2.2.2.1, words.2.2.2.2.2.2.2⟩

private theorem ofVector_compress (state : Vector UInt32 8) (block : Fin 64 → UInt8) :
    State.ofVector (compress state block) =
      (State.ofVector state).plus ((State.ofVector state).rounds block 64) := by
  have ended (last : Words) : (State.ofVector state).rounds block 64 = .ofWords last →
      State.ofVector #v[state[0] + last.1, state[1] + last.2.1, state[2] + last.2.2.1,
          state[3] + last.2.2.2.1, state[4] + last.2.2.2.2.1, state[5] + last.2.2.2.2.2.1,
          state[6] + last.2.2.2.2.2.2.1, state[7] + last.2.2.2.2.2.2.2] =
        (State.ofVector state).plus ((State.ofVector state).rounds block 64) := fun same => by
    rw [same]
    rfl
  simp only [compress, bind_pure_comp, map_pure, Std.Legacy.Range.forIn'_eq_forIn'_range',
    List.forIn'_pure_yield_eq_foldl, Id.run_pure]
  refine ended _ (foldl_attach (fun reached last =>
    (State.ofVector state).rounds block reached = .ofWords last) 64 0 _ rfl _ _ rfl ?_)
  intro last ⟨i, member⟩ same
  have small : i < 64 := by simpa using member
  rw [State.rounds, same]
  simp [State.step, State.ofWords, constantAt, getElem_schedule, small]

/-! ## Words and naturals

A natural stands for the word of its low 32 bits (`UInt32.ofNat`), and the kernel's functions on
naturals for those on words. -/

private theorem low_eq (value : Nat) : low value = (UInt32.ofNat value).toNat := by
  rw [UInt32.toNat_ofNat']
  rfl

private theorem ofNat_add (first second : Nat) :
    UInt32.ofNat (Nat.add first second) = UInt32.ofNat first + UInt32.ofNat second :=
  UInt32.ofNat_add first second

private theorem ofNat_xor (first second : Nat) :
    UInt32.ofNat (Nat.xor first second) = UInt32.ofNat first ^^^ UInt32.ofNat second := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_xor]
  exact Nat.xor_mod_two_pow

private theorem ofNat_land (first second : Nat) :
    UInt32.ofNat (Nat.land first second) = UInt32.ofNat first &&& UInt32.ofNat second := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_and]
  exact Nat.and_mod_two_pow

/-- A shift of a word that stands twice in a natural is a rotation of the word. -/
private theorem ofNat_rotated (word : UInt32) (count : Nat) (inRange : 0 < count ∧ count < 32) :
    UInt32.ofNat (Nat.shiftRight (twice word.toNat) count) =
      rotateRight word (UInt32.ofNat count) := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have small := word.toNat_lt
  have both : twice word.toNat = 2 ^ 32 * word.toNat + word.toNat := by
    change word.toNat * 0x100000001 = _
    omega
  have amount : (UInt32.ofNat count).toNat = count := by
    rw [UInt32.toNat_ofNat']
    omega
  have other : (32 - UInt32.ofNat count).toNat = 32 - count := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, amount]; simp; omega), amount]
    rfl
  have above (j : Nat) (high : 32 ≤ j) : word.toNat.testBit j = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) high))
  rw [both]
  simp only [rotateRight, UInt32.toNat_ofNat', UInt32.toNat_or, UInt32.toNat_shiftRight,
    UInt32.toNat_shiftLeft, amount, other, Nat.testBit_mod_two_pow, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  change (_ && ((2 ^ 32 * word.toNat + word.toNat) >>> count).testBit i) = _
  rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_mul_add _ small, Nat.mod_eq_of_lt inRange.2,
    Nat.mod_eq_of_lt (show 32 - count < 32 by omega)]
  by_cases inside : i < 32
  · by_cases late : count + i < 32
    · have : ¬ 32 - count ≤ i := by omega
      simp [inside, late, this]
    · have : 32 - count ≤ i := by omega
      have same : count + i - 32 = i - (32 - count) := by omega
      simp [inside, late, this, same, above (count + i) (by omega)]
  · simp [inside, above (count + i) (by omega)]

/-- A shift past the lower of the two is a shift of the word. -/
private theorem ofNat_shifted (word : UInt32) (count : Nat) (inRange : count < 32) :
    UInt32.ofNat (Nat.shiftRight (twice word.toNat) (32 + count)) =
      word >>> UInt32.ofNat count := by
  have small := word.toNat_lt
  have same : Nat.shiftRight (twice word.toNat) (32 + count) = word.toNat >>> count := by
    change (word.toNat * 0x100000001) >>> (32 + count) = _
    rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 32]
    congr 1
    omega
  have amount : (UInt32.ofNat count).toNat = count := by
    rw [UInt32.toNat_ofNat']
    omega
  apply UInt32.toNat_inj.mp
  rw [same, UInt32.toNat_ofNat', UInt32.toNat_shiftRight, amount, Nat.mod_eq_of_lt inRange]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) small)

private theorem choice_eq (e f g : UInt32) :
    g ^^^ (e &&& (f ^^^ g)) = (e &&& f) ^^^ (~~~e &&& g) := by
  apply UInt32.toBitVec_inj.mp
  ext i
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not, BitVec.getElem_xor,
    BitVec.getElem_and, BitVec.getElem_not]
  cases e.toBitVec[i] <;> cases f.toBitVec[i] <;> cases g.toBitVec[i] <;> rfl

private theorem majority_eq (a b c : UInt32) :
    (a &&& (b ^^^ c)) ^^^ (b &&& c) = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  apply UInt32.toBitVec_inj.mp
  ext i
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getElem_xor, BitVec.getElem_and]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> rfl

/-! ## The window -/

/-- Words of the schedule from a position on as one natural, the first highest. -/
private def windowAt (block : Fin 64 → UInt8) (start : Nat) : (count : Nat) → Nat
  | 0 => 0
  | count + 1 => windowAt block start count * 2 ^ 32 + (scheduled block (start + count)).toNat

private theorem windowAt_lt (block : Fin 64 → UInt8) (start count : Nat) :
    windowAt block start count < 2 ^ (32 * count) := by
  induction count with
  | zero => simp [windowAt]
  | succ count ih =>
    have := (scheduled block (start + count)).toNat_lt
    rw [windowAt, Nat.mul_add, Nat.pow_add]
    omega

private theorem windowAt_add (block : Fin 64 → UInt8) (start first second : Nat) :
    windowAt block start (first + second) =
      windowAt block start first * 2 ^ (32 * second) + windowAt block (start + first) second := by
  induction second with
  | zero => simp [windowAt]
  | succ second ih =>
    rw [← Nat.add_assoc, windowAt, ih, windowAt, Nat.mul_add, Nat.pow_add, ← Nat.mul_assoc,
      Nat.add_mul, Nat.add_assoc start, Nat.add_assoc]

/-- A word of the window, by a shift. -/
private theorem ofNat_window (block : Fin 64 → UInt8) (start before after : Nat) :
    UInt32.ofNat (Nat.shiftRight (windowAt block start (before + 1 + after)) (32 * after)) =
      scheduled block (start + before) := by
  apply UInt32.toNat_inj.mp
  change UInt32.toNat (UInt32.ofNat (windowAt block start (before + 1 + after) >>> _)) = _
  have := (scheduled block (start + before)).toNat_lt
  rw [windowAt_add, Nat.shiftRight_eq_div_pow, Nat.mul_comm _ (2 ^ (32 * after)),
    Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (windowAt_lt ..), Nat.add_zero,
    windowAt, UInt32.toNat_ofNat']
  omega

/-- The window a word further on. -/
private theorem window_next (block : Fin 64 → UInt8) (start : Nat) :
    Nat.add (Nat.shiftLeft (Nat.mod (windowAt block start 16) (Nat.pow 2 480)) 32)
        (scheduled block (start + 16)).toNat = windowAt block (start + 1) 16 := by
  have cut (count : Nat) : Nat.mod (windowAt block start (1 + count)) (Nat.pow 2 (32 * count)) =
      windowAt block (start + 1) count := by
    change _ % 2 ^ (32 * count) = _
    rw [windowAt_add, Nat.mul_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (windowAt_lt ..)
  have moved (value : Nat) : Nat.shiftLeft value 32 = value * 2 ^ 32 := Nat.shiftLeft_eq value 32
  rw [show (480 : Nat) = 32 * 15 from rfl, cut 15, windowAt, Nat.add_right_comm start 1 15, moved]
  rfl

/-! ## The rounds of packed words -/

/-- What follows a state, given its words. -/
private def Following.at (next : Following) (s : State) : Nat :=
  next s.a.toNat s.b.toNat s.c.toNat s.d.toNat s.e.toNat s.f.toNat s.g.toNat s.h.toNat

private theorem packedRounds_cons (block : Fin 64 → UInt8) (constant : UInt32)
    (constants : List Nat) (next : Following) (start : Nat) (s : State) :
    Following.at (packedRounds (constant.toNat :: constants) next (windowAt block start 16)) s =
      Following.at (packedRounds constants next (windowAt block (start + 1) 16))
        (s.step constant (scheduled block start)) := by
  have oldest := ofNat_window block start 0 15
  have second := ofNat_window block start 1 14
  have tenth := ofNat_window block start 9 6
  have fifteenth := ofNat_window block start 14 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.add_zero] at oldest second tenth fifteenth
  obtain ⟨a, b, c, d, e, f, g, h⟩ := s
  have first : UInt32.ofNat (Nat.add (Nat.add (Nat.add h.toNat (shifts (twice e.toNat) 6 11 25))
        (Nat.xor g.toNat (Nat.land e.toNat (Nat.xor f.toNat g.toNat))))
      (Nat.add constant.toNat (Nat.shiftRight (windowAt block start 16) 480))) =
      h + (rotateRight e 6 ^^^ rotateRight e 11 ^^^ rotateRight e 25) +
        ((e &&& f) ^^^ (~~~e &&& g)) + constant + scheduled block start := by
    simp only [shifts, ofNat_add, ofNat_xor, ofNat_land, UInt32.ofNat_toNat, oldest,
      ofNat_rotated e 6 (by decide), ofNat_rotated e 11 (by decide),
      ofNat_rotated e 25 (by decide), choice_eq, UInt32.add_assoc]
    rfl
  have last : low (Nat.add (Nat.add (Nat.shiftRight (windowAt block start 16) 480)
        (shifts (twice (low (Nat.shiftRight (windowAt block start 16) 448))) 7 18 35))
      (Nat.add (Nat.shiftRight (windowAt block start 16) 192)
        (shifts (twice (low (Nat.shiftRight (windowAt block start 16) 32))) 17 19 42))) =
      (scheduled block (start + 16)).toNat := by
    rw [scheduled, dite_eq_right (by omega), low_eq, low_eq, low_eq, second, fifteenth]
    simp only [shifts, ofNat_add, ofNat_xor, oldest, tenth, ofNat_rotated _ 7 (by decide),
      ofNat_rotated _ 18 (by decide), ofNat_rotated _ 17 (by decide),
      ofNat_rotated _ 19 (by decide), ofNat_shifted _ 3 (by decide),
      ofNat_shifted _ 10 (by decide), UInt32.add_assoc]
    rfl
  simp only [Following.at, packedRounds, evaluated_eq]
  rw [last, window_next, low_eq, low_eq]
  simp only [ofNat_add, first, shifts, ofNat_xor, ofNat_land, UInt32.ofNat_toNat, majority_eq,
    ofNat_rotated a 2 (by decide), ofNat_rotated a 13 (by decide),
    ofNat_rotated a 22 (by decide)]
  rfl

/-- The packed constants are those of the rounds. -/
private theorem packedConstants_eq :
    packedConstants = (List.range' 0 64).map fun position => (constantAt position).toNat := by
  decide +kernel

private theorem packedRounds_eq (block : Fin 64 → UInt8) (next : Following) (first : State) :
    ∀ count start : Nat, Following.at (packedRounds
        ((List.range' start count).map fun position => (constantAt position).toNat) next
        (windowAt block start 16)) (first.rounds block start) =
      next.at (first.rounds block (start + count))
  | 0, _ => rfl
  | count + 1, start => by
    rw [List.range'_succ, List.map_cons, packedRounds_cons]
    refine (packedRounds_eq block next first count (start + 1)).trans ?_
    rw [Nat.add_right_comm]
    rfl

/-! ## The blocks -/

/-- The four bytes of a word, the high one first. -/
private def wordBytes (word : UInt32) : List UInt8 :=
  [(word >>> 24).toUInt8, (word >>> 16).toUInt8, (word >>> 8).toUInt8, word.toUInt8]

private theorem number_wordBytes (word : UInt32) : number (wordBytes word) = word.toNat := by
  have := word.toNat_lt
  simp [number, wordBytes, Nat.shiftRight_eq_div_pow]
  omega

private theorem toNat_word (first second third fourth : UInt8) :
    ((first.toUInt32 <<< 24) ||| (second.toUInt32 <<< 16) ||| (third.toUInt32 <<< 8) |||
      fourth.toUInt32).toNat = number [first, second, third, fourth] := by
  have := first.toNat_lt
  have := second.toNat_lt
  have := third.toNat_lt
  have := fourth.toNat_lt
  have joined (high low count : Nat) (small : low < 2 ^ count) :
      (high * 2 ^ count) ||| low = high * 2 ^ count + low := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt small]
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq,
    UInt32.reduceToNat, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    joined _ _ 24 (by omega),
    show first.toNat * 2 ^ 24 + second.toNat * 2 ^ 16 =
      (first.toNat * 2 ^ 8 + second.toNat) * 2 ^ 16 by omega, joined _ _ 16 (by omega),
    show (first.toNat * 2 ^ 8 + second.toNat) * 2 ^ 16 + third.toNat * 2 ^ 8 =
      ((first.toNat * 2 ^ 8 + second.toNat) * 2 ^ 8 + third.toNat) * 2 ^ 8 by omega,
    joined _ _ 8 (by omega)]
  simp only [number, List.foldl_cons, List.foldl_nil]
  omega

/-- The bytes of a block. -/
private def blockAt (bytes : List UInt8) (block : Nat) (position : Fin 64) : UInt8 :=
  bytes[64 * block + position.1]?.getD 0

private theorem windowAt_block (bytes : List UInt8) (block : Nat) : ∀ count ≤ 16,
    windowAt (blockAt bytes block) 0 count =
      number ((List.range (4 * count)).map fun i => bytes[64 * block + i]?.getD 0)
  | 0, _ => rfl
  | count + 1, inRange => by
    have small : count < 16 := inRange
    rw [windowAt, windowAt_block bytes block count (by omega), Nat.zero_add, scheduled,
      dite_eq_left small, wordAt, toNat_word, Nat.mul_add, List.range_add, List.map_append,
      number_append, show List.range (4 * 1) = [0, 1, 2, 3] from rfl]
    simp [blockAt]

/-- The state after a number of blocks of bytes. -/
private def State.blocks (bytes : List UInt8) (first : State) : Nat → State
  | 0 => first
  | count + 1 =>
    (first.blocks bytes count).plus ((first.blocks bytes count).rounds (blockAt bytes count) 64)

private theorem number_middle (first middle last : List UInt8) {count : Nat}
    (long : middle.length = count) :
    Nat.mod (number (first ++ middle ++ last) / 256 ^ last.length) (256 ^ count) =
      number middle := by
  subst long
  change number (first ++ middle ++ last) / 256 ^ last.length % 256 ^ middle.length = _
  have positive (count : Nat) : 0 < 256 ^ count := Nat.pow_pos (by decide)
  rw [number_append, Nat.mul_comm, Nat.mul_add_div (positive _),
    Nat.div_eq_of_lt (number_lt last), Nat.add_zero, number_append, Nat.mul_comm,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (number_lt middle)]

set_option exponentiation.threshold 512 in
/-- A block of bytes as the window of its schedule, cut from the natural of all the bytes. -/
private theorem window_cut (bytes : List UInt8) (block left : Nat)
    (size : bytes.length = 64 * (block + 1 + left)) :
    Nat.mod (Nat.shiftRight (number bytes) (Nat.mul 512 left)) (Nat.pow 2 512) =
      windowAt (blockAt bytes block) 0 16 := by
  have cut : bytes = bytes.take (64 * block) ++ ((List.range 64).map fun i =>
      bytes[64 * block + i]?.getD 0) ++ bytes.drop (64 * block + 64) := by
    apply List.ext_getElem?
    intro i
    simp only [List.append_assoc, List.getElem?_append, List.length_take, List.getElem?_take,
      List.length_map, List.length_range, List.getElem?_map, List.getElem?_drop]
    rw [Nat.min_eq_left (by omega)]
    split
    · rfl
    · split
      · rename_i before inside
        rw [List.getElem?_range inside, Option.map_some,
          show 64 * block + (i - 64 * block) = i by omega,
          List.getElem?_eq_getElem (by omega)]
        rfl
      · congr 1
        omega
  have rest : (bytes.drop (64 * block + 64)).length = 64 * left := by
    rw [List.length_drop]
    omega
  have shifted (value : Nat) :
      Nat.shiftRight value (Nat.mul 512 left) = value / 256 ^ (64 * left) := by
    change value >>> (512 * left) = _
    rw [Nat.shiftRight_eq_div_pow, show 512 * left = 8 * (64 * left) by omega, Nat.pow_mul 2 8]
  rw [windowAt_block bytes block 16 (Nat.le_refl _), shifted]
  have whole (count : Nat) : Nat.pow 2 (8 * count) = 256 ^ count := Nat.pow_mul 2 8 count
  rw [show (512 : Nat) = 8 * 64 from rfl, whole 64]
  conv => lhs; rw [cut]
  rw [← rest]
  exact number_middle _ _ _ (by simp)

private theorem packedBlocks_eq (bytes : List UInt8) (first : State) :
    ∀ left block : Nat, bytes.length = 64 * (block + left) →
      Following.at (packedBlocks left (number bytes)) (first.blocks bytes block) =
        packedWords.at (first.blocks bytes (block + left))
  | 0, _, _ => rfl
  | left + 1, block, size => by
    have round := packedRounds_eq (blockAt bytes block)
    simp only [Following.at, packedBlocks, evaluated_eq]
    rw [window_cut bytes block left (by omega), packedConstants_eq]
    refine (round _ (first.blocks bytes block) 64 0).trans ?_
    simp only [Following.at, Nat.zero_add, low_eq, ofNat_add, UInt32.ofNat_toNat]
    refine (packedBlocks_eq bytes first left (block + 1) (by omega)).trans ?_
    rw [Nat.add_right_comm]
    rfl

/-! ## The padding and the output -/

private theorem toList_pushes {α : Type} (positions : List α) (byte : α → UInt8)
    (bytes : ByteArray) :
    (positions.foldl (fun bytes position => bytes.push (byte position)) bytes).data.toList =
      bytes.data.toList ++ positions.map byte := by
  induction positions generalizing bytes with
  | nil => simp
  | cons position rest ih => rw [List.foldl_cons, ih]; simp

private theorem toList_pad (message : ByteArray) :
    (pad message).data.toList = message.data.toList ++ [(0x80 : UInt8)] ++
      List.replicate ((119 - message.size % 64) % 64) (0 : UInt8) ++
      (List.range' 0 8).map fun i => ((message.size * 8) >>> (8 * (7 - i))).toUInt8 := by
  simp only [pad, bind_pure_comp, map_pure, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, Id.run_pure, pure_bind]
  rw [toList_pushes, toList_pushes]
  simp [List.map_const']

private theorem number_zeros (count : Nat) : number (List.replicate count 0) = 0 := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, number_cons, ih]

private theorem number_size (bits : Nat) :
    number ((List.range' 0 8).map fun i => (bits >>> (8 * (7 - i))).toUInt8) = bits % 2 ^ 64 := by
  simp [List.range', number, Nat.shiftRight_eq_div_pow]
  omega

private theorem size_pad (message : ByteArray) :
    (pad message).data.toList.length =
      64 * ((message.size + (119 - message.size % 64) % 64 + 9) / 64) := by
  rw [toList_pad]
  simp
  omega

private theorem number_pad (message : ByteArray) :
    number (pad message).data.toList =
      Nat.add (Nat.shiftLeft (Nat.add (Nat.mul (number message.data.toList) 256) 128)
          (Nat.mul 8 (Nat.add ((119 - message.size % 64) % 64) 8)))
        (Nat.mod (Nat.mul message.size 8) (Nat.pow 2 64)) := by
  have shifted (value count : Nat) :
      Nat.shiftLeft value (Nat.mul 8 count) = value * 256 ^ count := by
    change value <<< (8 * count) = _
    rw [Nat.shiftLeft_eq, Nat.pow_mul 2 8]
  rw [toList_pad, number_append, number_append, number_append, number_size, number_zeros, shifted]
  change _ = (number message.data.toList * 256 + 128) * 256 ^ (_ + 8) + message.size * 8 % 2 ^ 64
  simp [Nat.pow_add, Nat.mul_assoc]
  rfl

private theorem ofVector_initial : State.ofVector initialState =
    ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
      0x5be0cd19⟩ := rfl

private theorem number_words (state : Vector UInt32 8) :
    number (state.toList.flatMap wordBytes) = packedWords.at (State.ofVector state) := by
  obtain ⟨⟨words⟩, size⟩ := state
  match words, size with
  | [a, b, c, d, e, f, g, h], _ =>
    change number (wordBytes a ++ (wordBytes b ++ (wordBytes c ++ (wordBytes d ++ (wordBytes e ++
      (wordBytes f ++ (wordBytes g ++ (wordBytes h ++ [])))))))) = _
    simp only [number_append, number_wordBytes, List.length_append,
      show ∀ word, (wordBytes word).length = 4 from fun _ => rfl, List.length_nil, number_nil]
    simp only [State.ofVector, Following.at, packedWords, List.foldl_cons, List.foldl_nil]
    change _ = (((((((a.toNat * 2 ^ 32 + b.toNat) * 2 ^ 32 + c.toNat) * 2 ^ 32 + d.toNat) * 2 ^ 32 +
      e.toNat) * 2 ^ 32 + f.toNat) * 2 ^ 32 + g.toNat) * 2 ^ 32 + h.toNat)
    omega

private theorem toList_written (words : List UInt32) (bytes : ByteArray) :
    (words.foldl (fun bytes word => (List.range' 0 4).foldl (fun bytes i =>
        bytes.push (word >>> (8 * (3 - i).toUInt32)).toUInt8) bytes) bytes).data.toList =
      bytes.data.toList ++ words.flatMap wordBytes := by
  induction words generalizing bytes with
  | nil => simp
  | cons word rest ih =>
    rw [List.foldl_cons, ih, toList_pushes, List.flatMap_cons, List.append_assoc]
    rfl

private theorem toList_hash (message : ByteArray) : ∃ state : Vector UInt32 8,
    (hash message).data.toList = state.toList.flatMap wordBytes ∧
      State.ofVector state = (State.ofVector initialState).blocks (pad message).data.toList
        ((pad message).size / 64) := by
  simp only [hash, bind_pure_comp, map_pure, Std.Legacy.Range.forIn'_eq_forIn'_range',
    List.forIn'_pure_yield_eq_foldl, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, Vector.forIn_pure_yield_eq_foldl, Id.run_pure, pure_bind,
    ← Vector.foldl_toList]
  refine ⟨_, toList_written _ _, ?_⟩
  have positions : List.range' 0 [:(pad message).size / 64].size =
      List.range' 0 ((pad message).size / 64) := by simp [Std.Legacy.Range.size]
  refine (foldl_attach (fun reached state => State.ofVector state =
    (State.ofVector initialState).blocks (pad message).data.toList reached)
      ((pad message).size / 64) 0 _ positions _ initialState rfl ?_).trans ?_
  · intro state ⟨block, member⟩ same
    have inRange := List.mem_range'_1.mp (positions ▸ member)
    dsimp only at same ⊢
    rw [ofVector_compress, same, State.blocks]
    have same : (fun j : Fin 64 => (pad message)[64 * block + j.1]'(by omega)) =
        blockAt (pad message).data.toList block := by
      funext j
      have inRange : 64 * block + j.1 < (pad message).data.toList.length := by
        rw [Array.length_toList]
        exact (show 64 * block + j.1 < (pad message).size by omega)
      rw [blockAt, List.getElem?_eq_getElem inRange]
      rfl
    rw [same]
  · rw [Nat.zero_add]

/-- **SHA-256 of packed bytes is SHA-256**: the natural of the 32 bytes of the hash. -/
public theorem packed_of (bytes : List UInt8) :
    packed (.of bytes) = number (hash ⟨bytes.toArray⟩).data.toList := by
  obtain ⟨state, written, reached⟩ := toList_hash ⟨bytes.toArray⟩
  have size := size_pad ⟨bytes.toArray⟩
  have padded := number_pad ⟨bytes.toArray⟩
  rw [written, number_words, reached, ofVector_initial]
  have long : (pad ⟨bytes.toArray⟩).size = (pad ⟨bytes.toArray⟩).data.toList.length :=
    (Array.length_toList ..).symm
  have length : ByteArray.size ⟨bytes.toArray⟩ = bytes.length := List.size_toArray ..
  rw [length] at size padded
  simp only [packed, Packed.of, evaluated_eq]
  have := packedBlocks_eq (pad ⟨bytes.toArray⟩).data.toList (State.ofVector initialState)
    ((pad ⟨bytes.toArray⟩).size / 64) 0 (by omega)
  rw [Nat.zero_add, long, size, Nat.mul_div_cancel_left _ (by decide), padded,
    ofVector_initial] at this
  rw [long, size, Nat.mul_div_cancel_left _ (by decide), ← this]
  rfl

end Quod.Datum.Sha256

/-! ## Digests as naturals -/

namespace Quod.Datum.Digest

public section

/-- The digest of bytes as a natural is what the kernel computes of the packed bytes. -/
theorem number_ofBytes (bytes : List UInt8) :
    (ofBytes bytes).number = Sha256.packed (.of bytes) := by
  rw [Sha256.packed_of]
  rfl

/-- Two digests with one natural are the same. -/
theorem number_injective : Function.Injective number := fun first second same =>
  ext (ByteArray.ext (Array.toList_inj.mp (Bytes.number_injective
    ((length_write first).trans (length_write second).symm) same)))

/-- Two sequences of bytes with one digest are the same, or they collide under SHA-256. -/
theorem eq_or_collide {first second : List UInt8} (same : ofBytes first = ofBytes second) :
    first = second ∨ Sha256.Collide first second :=
  (Classical.em (first = second)).imp_right fun other => ⟨other, congrArg bytes same⟩

end

end Quod.Datum.Digest
