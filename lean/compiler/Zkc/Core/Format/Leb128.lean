module

@[expose] public section

/-!
The shortest unsigned LEB128 form of a natural, in bytes: groups of seven bits, least
significant first, the high bit of a byte saying that another group follows, and no last group
of zero except for the number `0`. It is the encoding of numbers in a scheme's identity. It is
not the canonical layout's natural, which has a fixed width (`Format/Canonical.lean`).
-/

namespace Zkc.Core

/-- Write a natural in shortest-form unsigned LEB128 (7-bit groups, LSB first). -/
def writeNat (n : Nat) : List Nat :=
  if n < 128 then [n] else (n % 128 + 128) :: writeNat (n / 128)
termination_by n

/-- Read a shortest-form unsigned LEB128 natural. `first = false` forbids a terminating `0` group. -/
def readNatAux (first : Bool) : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: bs =>
      if b < 128 then
        if first = true ∨ 0 < b then some (b, bs) else none
      else if b < 256 then
        match readNatAux false bs with
        | some (hi, rest) => some ((b - 128) + 128 * hi, rest)
        | none => none
      else none

theorem writeNat_bytes (n : Nat) : ∀ b, b ∈ writeNat n → b < 256 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro b hb
      unfold writeNat at hb
      split at hb
      · next hlt =>
          simp only [List.mem_singleton] at hb
          omega
      · next hge =>
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · omega
          · exact ih (n / 128) (by omega) b hb

theorem readNatAux_writeNat (n : Nat) : ∀ (first : Bool) (rest : List Nat),
    (first = true ∨ 0 < n) →
    readNatAux first (writeNat n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro first rest hok
      unfold writeNat
      split
      · next hlt =>
          simp only [List.singleton_append, readNatAux, hlt, ↓reduceIte, hok]
      · next hge =>
          have hdiv_lt : n / 128 < n := by omega
          have hdiv_pos : 0 < n / 128 := by omega
          have hnot_low : ¬ (n % 128 + 128 < 128) := by omega
          have hbyte : n % 128 + 128 < 256 := by omega
          simp only [List.cons_append, readNatAux, hnot_low, ↓reduceIte, hbyte,
            ih (n / 128) hdiv_lt false rest (.inr hdiv_pos)]
          have hre : n % 128 + 128 - 128 + 128 * (n / 128) = n := by omega
          rw [hre]

theorem readNatAux_written : ∀ (bs : List Nat) (first : Bool) (n : Nat) (rest : List Nat),
    readNatAux first bs = some (n, rest) →
    (first = true ∨ 0 < n) ∧ bs = writeNat n ++ rest
  | [], _, _, _, h => by simp [readNatAux] at h
  | b :: bs, first, n, rest, h => by
      simp only [readNatAux] at h
      split at h
      · next hlt =>
          split at h
          · next hok =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨hok, ?_⟩
              unfold writeNat
              simp [hlt]
          · simp at h
      · next hge =>
          split at h
          · next hbyte =>
              cases hrec : readNatAux false bs with
              | none => simp [hrec] at h
              | some pair =>
                  obtain ⟨hi, tail⟩ := pair
                  simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨hpos, hbs⟩ := readNatAux_written bs false hi tail hrec
                  have hhi_pos : 0 < hi := by
                    rcases hpos with hfalse | hpos
                    · cases hfalse
                    · exact hpos
                  have hnot_small : ¬ (b - 128 + 128 * hi < 128) := by omega
                  refine ⟨.inr (by omega), ?_⟩
                  conv => rhs; rw [writeNat]
                  simp only [hnot_small, ↓reduceIte, List.cons_append]
                  have hmod : (b - 128 + 128 * hi) % 128 + 128 = b := by omega
                  have hdiv : (b - 128 + 128 * hi) / 128 = hi := by omega
                  rw [hmod, hdiv, hbs]
          · simp at h


/-- Read a natural in its shortest LEB128 form. -/
def readNat (bytes : List Nat) : Option (Nat × List Nat) := readNatAux true bytes

/-- What is written reads back, and leaves what follows. -/
theorem readNat_writeNat (n : Nat) (rest : List Nat) :
    readNat (writeNat n ++ rest) = some (n, rest) :=
  readNatAux_writeNat n true rest (.inl rfl)

end Zkc.Core
