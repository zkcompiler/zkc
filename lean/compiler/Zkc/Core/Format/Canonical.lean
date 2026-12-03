module

public import Zkc.Core.Format.Compose

@[expose] public section

/-!
The canonical format: the composition of formats over the canonical leaves, in bytes.

The canonical leaves are a natural below a bound in the fewest bytes that hold every number
below the bound, least significant first (`canonicalNatural`), and the model's codec for each
nominal type (`Codecs`). `canonicalFormat` is `Format.compose` at these leaves. So a Boolean
is one byte, an `index<n>` is the fewest bytes with `n ≤ 256^k` (a byte is one, `index<1>`
none), a `nat` and the length of a collection with no size are eight bytes and are written
only below `2^64`, a variant's tag is the fewest bytes for the number of its alternatives.

`canonicalFormat_lawful`: on the values that cross it reads back what it writes and reads only
what it writes; `canonicalFormat_bytes`: every unit that it writes is a byte.
-/

namespace Zkc.Core

/-! ## Fixed-width little-endian natural numbers -/

/-- The fewest bytes needed to represent every natural strictly below `bound`:
the least `k` with `bound ≤ 256 ^ k`. `byteWidth 0 = byteWidth 1 = 0`,
`byteWidth 2 = byteWidth 256 = 1`, `byteWidth (2 ^ 64) = 8`, `byteWidth (2 ^ 65) = 9`. -/
def byteWidth (bound : Nat) : Nat :=
  if bound ≤ 1 then 0 else 1 + byteWidth ((bound + 255) / 256)
termination_by bound

theorem lt_pow_byteWidth (bound : Nat) : ∀ {v : Nat}, v < bound → v < 256 ^ byteWidth bound := by
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
      intro v hv
      unfold byteWidth
      split
      · next hle =>
          have hv0 : v = 0 := by omega
          subst hv0
          decide
      · next hgt =>
          have hsub : (bound + 255) / 256 < bound := by omega
          have hdiv : v / 256 < (bound + 255) / 256 := by omega
          have hrec := ih ((bound + 255) / 256) hsub hdiv
          rw [Nat.add_comm 1, Nat.pow_succ']
          omega

/-- Write `value` in `width` little-endian bytes (`value % 256 ^ width`). -/
def writeFixed : Nat → Nat → List Nat
  | 0, _ => []
  | width + 1, value => (value % 256) :: writeFixed width (value / 256)

/-- Read `width` little-endian bytes, rejecting any entry `≥ 256` or premature end of input. -/
def readFixed : Nat → List Nat → Option (Nat × List Nat)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | width + 1, b :: bs =>
      if b < 256 then
        match readFixed width bs with
        | some (hi, rest) => some (b + 256 * hi, rest)
        | none => none
      else none

theorem writeFixed_bytes : ∀ (width value b : Nat), b ∈ writeFixed width value → b < 256
  | 0, _, _, h => nomatch h
  | width + 1, value, b, h => by
      simp only [writeFixed, List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · exact writeFixed_bytes width (value / 256) b h

theorem readFixed_writeFixed : ∀ (width value : Nat) (rest : List Nat),
    value < 256 ^ width →
    readFixed width (writeFixed width value ++ rest) = some (value, rest)
  | 0, value, rest, hlt => by
      have hv : value = 0 := by
        simp only [Nat.pow_zero] at hlt
        omega
      subst hv
      rfl
  | width + 1, value, rest, hlt => by
      have hdiv : value / 256 < 256 ^ width := by
        rw [Nat.pow_succ'] at hlt
        omega
      have hmod : value % 256 < 256 := by omega
      simp only [writeFixed, List.cons_append, readFixed, hmod, ↓reduceIte,
        readFixed_writeFixed width (value / 256) rest hdiv]
      have hre : value % 256 + 256 * (value / 256) = value := by omega
      rw [hre]

theorem readFixed_written : ∀ (width : Nat) (bs : List Nat) (value : Nat) (rest : List Nat),
    readFixed width bs = some (value, rest) →
    value < 256 ^ width ∧ bs = writeFixed width value ++ rest
  | 0, bs, value, rest, h => by
      simp only [readFixed, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by decide, rfl⟩
  | width + 1, [], _, _, h => by simp [readFixed] at h
  | width + 1, b :: bs, value, rest, h => by
      simp only [readFixed] at h
      split at h
      · next hb =>
          cases hrec : readFixed width bs with
          | none => simp [hrec] at h
          | some pair =>
              obtain ⟨hi, tail⟩ := pair
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hlt, hbs⟩ := readFixed_written width bs hi tail hrec
              refine ⟨?_, ?_⟩
              · rw [Nat.pow_succ']
                omega
              · simp only [writeFixed, List.cons_append]
                have hmod : (b + 256 * hi) % 256 = b := by omega
                have hdiv : (b + 256 * hi) / 256 = hi := by omega
                rw [hmod, hdiv, hbs]
      · simp at h

/-! ## The canonical leaves -/

/-- Why the canonical format refuses: a natural that does not fit its bound, or bytes that are
no encoding. -/
inductive CanonicalRefusal where
  | unfit
  | unread
deriving DecidableEq, Repr

/-- **The canonical natural below a bound**: the fewest bytes that hold every number below the
bound, least significant first. -/
def canonicalNatural (bound : Nat) : Format CanonicalRefusal Nat Nat where
  write value := .ok (writeFixed (byteWidth bound) value)
  read bytes :=
    match readFixed (byteWidth bound) bytes with
    | some (value, rest) => .ok (value, rest)
    | none => .error .unread

theorem canonicalNatural_readsBack (bound : Nat) :
    (canonicalNatural bound).ReadsBack (· < bound) := by
  intro value below
  refine ⟨_, rfl, fun rest => ?_⟩
  simp only [canonicalNatural,
    readFixed_writeFixed (byteWidth bound) value rest (lt_pow_byteWidth bound below)]

theorem canonicalNatural_onlyWritten (bound : Nat) :
    (canonicalNatural bound).OnlyWritten (· < 256 ^ byteWidth bound) := by
  intro bytes value rest got
  simp only [canonicalNatural] at got
  cases given : readFixed (byteWidth bound) bytes with
  | none => rw [given] at got; cases got
  | some p =>
      obtain ⟨read, after⟩ := p
      rw [given] at got
      cases got
      obtain ⟨below, same⟩ := readFixed_written (byteWidth bound) bytes value rest given
      exact ⟨below, _, rfl, same⟩

theorem canonicalNatural_bytes (bound : Nat) :
    (canonicalNatural bound).WritesUnits (· < 256) (· < bound) := by
  intro value bytes _ wrote
  cases wrote
  exact writeFixed_bytes (byteWidth bound) value

/-- **The codecs of a model**: the format in bytes of each nominal type's values, with its law
on the valid values. What a model gives for its values to be written and read; a model of
mathematical objects need not have them. -/
structure Codecs {V : Vocabulary} (M : Model V) where
  format : ∀ key, Format CanonicalRefusal Nat (M.Carrier key)
  lawful : ∀ key, (format key).Lawful (M.valid key)
  bytes : ∀ key, (format key).WritesUnits (· < 256) (M.valid key)

section
variable {V : Vocabulary} (M : Model V) (codecs : Codecs M)

/-- The canonical leaves at a model's codecs. -/
def canonicalLeaves : Format.Leaves CanonicalRefusal Nat M.toCarriers where
  natural := canonicalNatural
  nominal := codecs.format

/-- **The canonical format of a type**: the composition over the canonical leaves. -/
def canonicalFormat (τ : V.Ty) : Format CanonicalRefusal Nat (M.Val τ) :=
  Format.compose M.toCarriers (canonicalLeaves M codecs) .unfit .unread τ

/-- **The canonical format is lawful on the values that cross.** -/
theorem canonicalFormat_lawful (τ : V.Ty) :
    (canonicalFormat M codecs τ).Lawful (Ty.Crosses M.toCarriers τ) where
  readsBack :=
    Format.compose_readsBack τ
      (.of_all canonicalNatural_readsBack (fun key => (codecs.lawful key).readsBack) _)
  onlyWritten :=
    Format.compose_onlyWritten τ
      (.of_all canonicalNatural_onlyWritten (fun key => (codecs.lawful key).onlyWritten) _)

/-- **Every unit that the canonical format writes for a value that crosses is a byte.** -/
theorem canonicalFormat_bytes (τ : V.Ty) :
    (canonicalFormat M codecs τ).WritesUnits (· < 256) (Ty.Crosses M.toCarriers τ) :=
  (Format.compose_writes τ
    (.of_all
      (fun bound => Format.Writes.of (canonicalNatural_readsBack bound) (canonicalNatural_bytes bound))
      (fun key => Format.Writes.of (codecs.lawful key).readsBack (codecs.bytes key)) _)).units

end

end Zkc.Core
