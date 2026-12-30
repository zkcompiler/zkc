module

public import Quod.Datum.NatExpr
public import Quod.Bytes.Frame

/-!
# The canonical bytes of a natural that code computes

A constructor is written as its tag, then its fields in order. The tags are fixed: a
constructor that is added takes a new tag, and no tag is given a second meaning. An expression
is read back from its bytes (`NatExpr.read_write`).
-/

namespace Quod.Datum

open Bytes

@[expose] public section

/-- The pieces of a static expression. -/
def NatExpr.pieces : NatExpr → Pieces
  | .literal value => .natural 0 ++ .natural value
  | .parameter position => .natural 1 ++ .natural position
  | .index depth => .natural 2 ++ .natural depth
  | .add left right => .natural 3 ++ left.pieces ++ right.pieces
  | .sub left right => .natural 4 ++ left.pieces ++ right.pieces
  | .mul left right => .natural 5 ++ left.pieces ++ right.pieces
  | .div left right => .natural 6 ++ left.pieces ++ right.pieces
  | .pow base exponent => .natural 7 ++ base.pieces ++ exponent.pieces
  | .bitLength value => .natural 8 ++ value.pieces

/-- The canonical bytes of a static expression. -/
abbrev NatExpr.write (value : NatExpr) : List UInt8 := value.pieces.write

/-- A static expression that is nested at most `depth` deep. -/
def NatExpr.readWithin : (depth : Nat) → Reader NatExpr
  | 0 => throw .truncated
  | depth + 1 => do
    let both (make : NatExpr → NatExpr → NatExpr) : Reader NatExpr := do
      let left ← NatExpr.readWithin depth
      return make left (← NatExpr.readWithin depth)
    match ← natural with
    | 0 => .literal <$> natural
    | 1 => .parameter <$> natural
    | 2 => .index <$> natural
    | 3 => both .add
    | 4 => both .sub
    | 5 => both .mul
    | 6 => both .div
    | 7 => both .pow
    | 8 => .bitLength <$> NatExpr.readWithin depth
    | tag => throw (.unknownTag "static expression" tag)

/-- A static expression. An expression is nested less deep than it has bytes. -/
def NatExpr.read : Reader NatExpr := do
  NatExpr.readWithin (← get).length

end

public section

theorem NatExpr.write_ne_nil (value : NatExpr) : value.write ≠ [] := by
  cases value <;> simp [NatExpr.write, NatExpr.pieces, Pieces.writes, writeNatural_ne_nil]

/-- An expression is read back from its bytes at any depth that its bytes are within. -/
theorem NatExpr.readWithin_write :
    (value : NatExpr) → (depth : Nat) → value.pieces.write.length ≤ depth → ∀ rest,
      (NatExpr.readWithin depth).run (value.pieces.write ++ rest) = .ok (value, rest)
  | value, 0, within, _ =>
    absurd (List.length_pos_iff.mpr (NatExpr.write_ne_nil value)) (Nat.not_lt.mpr within)
  | .literal _, depth + 1, _, rest => by
    simp [NatExpr.readWithin, NatExpr.pieces, Pieces.writes, StateT.run_bind, natural_write,
      ok_bind]; rfl
  | .parameter _, depth + 1, _, rest => by
    simp [NatExpr.readWithin, NatExpr.pieces, Pieces.writes, StateT.run_bind, natural_write,
      ok_bind]; rfl
  | .index _, depth + 1, _, rest => by
    simp [NatExpr.readWithin, NatExpr.pieces, Pieces.writes, StateT.run_bind, natural_write,
      ok_bind]; rfl
  | .bitLength value, depth + 1, within, rest => by
    simp only [NatExpr.pieces, Pieces.writes, List.length_append] at within
    have := length_writeNatural_pos 8
    simp only [NatExpr.readWithin, NatExpr.pieces, Pieces.writes, StateT.run_bind,
      List.append_assoc, natural_write, ok_bind, StateT.run_map,
      NatExpr.readWithin_write value depth (by omega), map_ok]
  | .add left right, depth + 1, within, rest
  | .sub left right, depth + 1, within, rest
  | .mul left right, depth + 1, within, rest
  | .div left right, depth + 1, within, rest
  | .pow left right, depth + 1, within, rest => by
    simp only [NatExpr.pieces, Pieces.writes, List.length_append] at within
    have := length_writeNatural_pos 3; have := length_writeNatural_pos 4
    have := length_writeNatural_pos 5; have := length_writeNatural_pos 6
    have := length_writeNatural_pos 7
    simp only [NatExpr.readWithin, NatExpr.pieces, Pieces.writes, StateT.run_bind,
      List.append_assoc, natural_write, ok_bind, NatExpr.readWithin_write left depth (by omega),
      NatExpr.readWithin_write right depth (by omega)]
    rfl

/-- An expression is read back from its bytes, followed by any bytes. -/
theorem NatExpr.read_write : ReadsBack NatExpr.read NatExpr.write := by
  intro value rest
  simp only [NatExpr.read, StateT.run_bind, StateT.run_get]
  exact NatExpr.readWithin_write value _ (by simp) rest

theorem NatExpr.write_injective : Function.Injective NatExpr.write :=
  NatExpr.read_write.injective

end

end Quod.Datum
