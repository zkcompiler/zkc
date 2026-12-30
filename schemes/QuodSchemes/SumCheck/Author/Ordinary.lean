module

public import QuodSchemes.SumCheck.Author.Relations
import Batteries.Data.Nat.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# The relations of a circuit at ordinary gates

A gate of a claim has a kind and two places, and these may be any elements of the field. The
relations of `CircuitAt` and `Circuit` say what such a gate gives. An ordinary gate adds or
multiplies the values at two positions of the layer below. In a claim its kind is zero or one, and
its places are the corners of the two positions (`corner`, `OrdinaryGate.claimed`).

Of a circuit of such gates the relations say what a reader expects. That of `Circuit` says that the
outputs are the ones that the gates compute (`Circuit.related_ordinary`). That of `CircuitAt` says
at the corner of a position that the value is the output there (`CircuitAt.related_ordinary`).

The verifier does not ask whether a circuit is ordinary. Whoever wants one asks it of the claim:
where the kinds and the coordinates of the places are zeros and ones, the gates are those of an
ordinary circuit (`exists_ordinary`).
-/

namespace QuodSchemes.SumCheck.Author

@[expose] public section

variable {F : Type} [Field F] {w n : Nat}

/-- The corner of a position: its digits as elements of the field, the lowest first. -/
def corner (position : Fin (2 ^ w)) : Fin w → F := fun digit =>
  if (position : Nat).testBit digit then 1 else 0

/-- **At the corner of a position the extension of a list has the value there.** -/
theorem extension_corner (values : Fin (2 ^ w) → F) (position : Fin (2 ^ w)) :
    extension w values (corner position) = values position := by
  have same (other : Fin (2 ^ w)) :
      (∀ digit : Fin w, (other : Nat).testBit digit = (position : Nat).testBit digit) ↔
        other = position := by
    refine ⟨fun digits => Fin.ext (Nat.eq_of_testBit_eq fun digit => ?_), fun same _ => same ▸ rfl⟩
    rcases Nat.lt_or_ge digit w with low | high
    · exact digits ⟨digit, low⟩
    · have large := Nat.pow_le_pow_right Nat.zero_lt_two high
      rw [Nat.testBit_lt_two_pow (other.isLt.trans_le large),
        Nat.testBit_lt_two_pow (position.isLt.trans_le large)]
  have factor (other : Fin (2 ^ w)) (digit : Fin w) :
      (if (other : Nat).testBit digit then (corner position digit : F)
        else 1 - corner position digit) =
          if (other : Nat).testBit digit = (position : Nat).testBit digit then 1 else 0 := by
    rw [corner]
    cases (other : Nat).testBit digit <;> cases (position : Nat).testBit digit <;> simp
  simp only [extension, factor, Fintype.prod_boole, same, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A gate that adds or multiplies the values at two positions of the layer below it. -/
structure OrdinaryGate (w : Nat) where
  multiplies : Bool
  left : Fin (2 ^ w)
  right : Fin (2 ^ w)

/-- What the gate gives of the values below it. -/
def OrdinaryGate.value (gate : OrdinaryGate w) (below : Fin (2 ^ w) → F) : F :=
  if gate.multiplies then below gate.left * below gate.right else below gate.left + below gate.right

/-- The gate as a claim has it: the kind is one where it multiplies and zero where it adds, and the
places are the corners of its two positions. -/
def OrdinaryGate.claimed (gate : OrdinaryGate w) : F × (Fin w → F) × (Fin w → F) × Unit :=
  (if gate.multiplies then 1 else 0, corner gate.left, corner gate.right, ())

/-- What the layers of ordinary gates compute, one after the other from the inputs up. -/
def ordinaryOutputs (circuit : Fin n → Fin (2 ^ w) → OrdinaryGate w) (inputs : Fin (2 ^ w) → F) :
    Fin (2 ^ w) → F :=
  Fin.foldl n (fun values layer gate => (circuit layer gate).value values) inputs

/-- Ordinary gates of a claim compute what they give. -/
theorem outputs_ordinary (circuit : Fin n → Fin (2 ^ w) → OrdinaryGate w)
    (inputs : Fin (2 ^ w) → F) :
    outputs w n (fun layer gate => (circuit layer gate).claimed) inputs =
      ordinaryOutputs circuit inputs := by
  have layer (gates : Fin (2 ^ w) → OrdinaryGate w) (values : Fin (2 ^ w) → F) :
      gateValues w (fun gate => (gates gate).claimed) values =
        fun gate => (gates gate).value values :=
    funext fun gate => by
      simp only [gateValues, OrdinaryGate.claimed, OrdinaryGate.value, extension_corner]
      cases (gates gate).multiplies <;> simp
  simp only [outputs, ordinaryOutputs, layer]

/-- **At ordinary gates the relation of `Circuit` says that the outputs are the ones that the gates
compute of the inputs.** -/
theorem Circuit.related_ordinary (circuit : Fin n → Fin (2 ^ w) → OrdinaryGate w)
    (inputs claimed : Fin (2 ^ w) → F) :
    Circuit.Related w n (fun layer gate => (circuit layer gate).claimed, inputs, claimed, ()) () ↔
      ordinaryOutputs circuit inputs = claimed := by
  rw [Circuit.Related, outputs_ordinary]

/-- **At ordinary gates and at the corner of a position the relation of `CircuitAt` says that the
value is the output there.** -/
theorem CircuitAt.related_ordinary (circuit : Fin n → Fin (2 ^ w) → OrdinaryGate w)
    (inputs : Fin (2 ^ w) → F) (position : Fin (2 ^ w)) (claimed : F) :
    CircuitAt.Related w n
        (fun layer gate => (circuit layer gate).claimed, inputs, corner position, claimed, ()) () ↔
      ordinaryOutputs circuit inputs position = claimed := by
  rw [CircuitAt.Related, outputs_ordinary, extension_corner]

/-- A point of zeros and ones is the corner of a position. -/
theorem exists_corner {point : Fin w → F} (digits : ∀ digit, point digit = 0 ∨ point digit = 1) :
    ∃ position, corner position = point := by
  classical
  refine ⟨⟨Nat.ofBits fun digit => decide (point digit = 1), Nat.ofBits_lt_two_pow _⟩, ?_⟩
  funext digit
  rcases digits digit with is | is <;> simp [corner, Nat.testBit_ofBits_lt, is]

/-- **Gates whose kinds are zeros and ones, and whose places are points of zeros and ones, are those
of an ordinary circuit.** -/
theorem exists_ordinary {layers : Fin n → Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit}
    (kinds : ∀ layer gate, (layers layer gate).1 = 0 ∨ (layers layer gate).1 = 1)
    (lefts : ∀ layer gate digit,
      (layers layer gate).2.1 digit = 0 ∨ (layers layer gate).2.1 digit = 1)
    (rights : ∀ layer gate digit,
      (layers layer gate).2.2.1 digit = 0 ∨ (layers layer gate).2.2.1 digit = 1) :
    ∃ circuit : Fin n → Fin (2 ^ w) → OrdinaryGate w,
      (fun layer gate => (circuit layer gate).claimed) = layers := by
  have each (layer : Fin n) (gate : Fin (2 ^ w)) :
      ∃ ordinary : OrdinaryGate w, ordinary.claimed = layers layer gate := by
    obtain ⟨left, atLeft⟩ := exists_corner (lefts layer gate)
    obtain ⟨right, atRight⟩ := exists_corner (rights layer gate)
    rcases kinds layer gate with is | is
    · exact ⟨⟨false, left, right⟩, by simp [OrdinaryGate.claimed, atLeft, atRight, ← is]⟩
    · exact ⟨⟨true, left, right⟩, by simp [OrdinaryGate.claimed, atLeft, atRight, ← is]⟩
  choose circuit same using each
  exact ⟨circuit, funext fun layer => funext fun gate => same layer gate⟩

end

end QuodSchemes.SumCheck.Author
