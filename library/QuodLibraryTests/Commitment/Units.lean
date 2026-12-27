module

import QuodLibrary.Clear.Unit
import QuodLibrary.Flat.Unit
import QuodLibrary.HashTree.Unit
import QuodLibraryTests.Commitment.Datum

/-!
# The three commitments of the library at their uses

The tree and the flat hash take one number, the bytes of a digest, and digests of no bytes they do
not take. The payload in the clear takes no number. Each commits to the kinds that it serves: the
tree to vectors of a length that has a layout, the other two to every kind with no type parameter.
Its hashes are one service, where the vocabulary has them.

**One unit stands beside itself under two keys**, at two numbers of bytes: each use has hashes and a
class of queries of its own. Under one key the two are no vocabulary.
-/

namespace QuodLibraryTests.Commitment.Units

open Quod.Datum Demonstrandum QuodLibrary
open QuodLibraryTests.Commitment.Datum (vectorKind maskKind layerKind)

/-! ## The arguments that each takes -/

/-- Whether the tree, the flat hash and the payload in the clear take arguments, each in its record
and in its meaning. -/
def taken (arguments : List Nat) : List (Bool × Bool) :=
  [HashTree.unit, Flat.unit, Clear.unit].map fun unit =>
    ((unit.record.declares key% "rows" arguments 1).isSome,
      (unit.meaning ⟨key% "rows", unit.record.name, arguments, []⟩ 1).isSome)

example : [[32], [1]].map taken =
    List.replicate 2 [(true, true), (true, true), (false, false)] := by decide +kernel
example : taken [0] = List.replicate 3 (false, false) := by decide +kernel
example : taken [] = [(false, false), (false, false), (true, true)] := by decide +kernel
example : taken [32, 32] = List.replicate 3 (false, false) := by decide +kernel

/-! ## The kinds that each serves -/

/-- Whether each commits to a kind. -/
def committed (kind : KindDecl) : List Bool :=
  [HashTree.placed 32 kind.key, Flat.placed 32 kind.key, Clear.placed kind.key].map fun placed =>
    (placed.commits 0 [] [] kind).isSome

/-- Rows of `3 * m` entries, a length that has no layout. -/
def rows : KindDecl := vectorKind key% "rows" 1 ((Size.parameter 0).mul (.literal 3))

example : [maskKind, layerKind, rows].map committed =
    [[true, true, true], [true, true, true], [false, true, true]] := by decide +kernel
-- A kind with a type parameter.
example : committed { maskKind with statics := ⟨0, [.data]⟩ } = [false, false, false] := by
  decide +kernel

/-! ## Two uses side by side -/

/-- The names under which the services of units placed are counted, at an interpretation: none where
its vocabulary has not the operations of one. -/
def counted {v : Vocabulary} (I : Interpretation v) (placed : List PlacedUnit) :
    Option (List Key) :=
  (PlacedUnit.allServices I placed).map (·.map (·.install.service.charge))

/-- A tree of 32 bytes and one of 16 under another key, and a flat hash of 16 bytes. -/
def three : List PlacedUnit :=
  [HashTree.placed 32 key% "columns", HashTree.placed 16 key% "rows", Flat.placed 16 key% "mask"]

theorem together : PlacedUnit.Together [] three := .of_found (by decide +kernel)

/-- The interpretation of the library of the three. -/
abbrev I : Interpretation (PlacedUnit.vocabulary [] three) :=
  (PlacedUnit.library together).interpretation

example : counted I three =
    some [key% "columns.queries", key% "rows.queries", key% "mask.queries"] := by decide +kernel
-- Another width, and another key: the vocabulary has not the hashes.
example : counted I [HashTree.placed 16 key% "columns"] = none ∧
    counted I [Flat.placed 16 key% "rows"] = none := by decide +kernel

-- Under one key: the two trees declare each hash twice.
example : (PlacedUnit.together? []
    [HashTree.placed 32 key% "rows", HashTree.placed 16 key% "rows"]).isNone = true := by
  decide +kernel

end QuodLibraryTests.Commitment.Units
