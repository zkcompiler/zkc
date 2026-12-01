module

public import Zkc.Core.Program.Identity

@[expose] public section

/-!
Tags and key allocation for the lines of a scheme.

Each part of a scheme's declaration maps injectively to a `Key`, so distinct lines and distinct
parts of the same line never share frame keys.
-/

namespace Zkc.Core

/-- The part of a scheme's declaration that a layer is: the construction, the layout, the
derivation of the samples, the context, or one of the grinds or commitments, by its position
among them. -/
inductive LineTag where
  | construction
  | layout
  | samples
  | context
  | grind (index : Nat)
  | commitment (index : Nat)
deriving DecidableEq, Repr

/-- The part of a line that a key of the line is for: what the prover tells under, what the
verifier tells under, and the line's own stops. -/
inductive LinePart where
  | prover
  | verifier
  | line
deriving DecidableEq, Repr

/-- The number of a line's tag. -/
def LineTag.number : LineTag → Nat
  | .construction => 0
  | .layout => 1
  | .samples => 2
  | .context => 3
  | .grind index => 4 + 2 * index
  | .commitment index => 5 + 2 * index

/-- The number of a part. -/
def LinePart.number : LinePart → Nat
  | .prover => 0
  | .verifier => 1
  | .line => 2

/-- **The key of a part of a line**, from the line's tag: the key of the frame under which the
line puts what it adds (`Frame.line`). Two parts of one line, and the parts of two lines of
different tags, have different keys (`LineTag.key_injective`), so lines whose keys are made
by this function from different tags share none. A line's record does not hold its tag:
that a line's keys are made so is its author's. -/
def LineTag.key (tag : LineTag) (part : LinePart) : Key := ⟨3 * tag.number + part.number⟩

theorem LineTag.number_injective {a b : LineTag} (same : a.number = b.number) : a = b := by
  cases a <;> cases b <;> simp only [LineTag.number] at same <;>
    first
      | rfl
      | (exact absurd same (by omega))
      | (congr 1; omega)

theorem LinePart.number_lt (part : LinePart) : part.number < 3 := by
  cases part <;> decide

theorem LinePart.number_injective {a b : LinePart} (same : a.number = b.number) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd same (by decide))

/-- **The keys of the lines are apart**: one key is one part of one tag. -/
theorem LineTag.key_injective {tag tag' : LineTag} {part part' : LinePart}
    (same : tag.key part = tag'.key part') : tag = tag' ∧ part = part' := by
  have numbers : 3 * tag.number + part.number = 3 * tag'.number + part'.number :=
    congrArg Key.number same
  have := part.number_lt
  have := part'.number_lt
  exact ⟨LineTag.number_injective (by omega), LinePart.number_injective (by omega)⟩

end Zkc.Core
