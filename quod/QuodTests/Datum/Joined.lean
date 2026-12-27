module

import Quod.Datum.Check.Vocabulary
import Quod.Datum.Joined

/-!
# Tests of what units declare together

Two units declare a type and a function, and an operation and a function over the other's type.
Together they declare one vocabulary, which is checked and is the same in either order of the units.
What a unit declares over the declarations of another counts once: its fragment repeats them, and
only its own are taken. So it is with two units of an operation each. Two units that declare one key
have no vocabulary that is checked. Kinds stand beside the units in the order in which they are
given, and in another order than that of their keys they are refused.

Units stand together in either order. Each condition of it has a pair that meets the others: a unit
beside another of its name, one that says of the other's type what the other does not, one whose
fragment has not the type, the function or the operation that the unit declares, or has two
functions in another order, and one that declares a kind.
-/

namespace QuodTests.Datum.Joined

open Quod.Datum

def point : Ty := .primitive key% "point"

/-- A function at a key from two points to a point. -/
def binary (key : Key) : FunctionDecl := ⟨key, ⟨0, []⟩, [point, point], point, false, false⟩

/-- An operation from a point to bytes. -/
def hashed : OperationDecl := ⟨.declared key% "hashed", ⟨0, []⟩, [point], .bytes⟩

/-- A unit of a type and a function on it. -/
def group : UnitData :=
  let own : Vocabulary := ⟨[⟨key% "point", true⟩], [binary key% "add"], [], []⟩
  ⟨⟨key% "group", 1⟩, own, own⟩

/-- A unit over the type of the first: its fragment has the type, and it declares a function and an
operation of its own. The key of its function is below that of the first unit's. -/
def over : UnitData where
  name := ⟨key% "over", 1⟩
  fragment := ⟨[⟨key% "point", true⟩], [binary key% "ad"], [hashed], []⟩
  owned := ⟨[], [binary key% "ad"], [hashed], []⟩

example : UnitData.vocabulary [] [group, over] =
    ⟨[⟨key% "point", true⟩], [binary key% "ad", binary key% "add"], [hashed], []⟩ := by
  decide +kernel
example : (UnitData.vocabulary [] [group, over]).check = .ok () := by decide +kernel
-- The order of the units is not in it.
example : UnitData.vocabulary [] [over, group] = UnitData.vocabulary [] [group, over] := by
  decide +kernel
example : UnitData.vocabulary [] [] = ⟨[], [], [], []⟩ := rfl

/-- A unit of an operation on bytes under the unit's key. -/
def asking (key : Key) : UnitData :=
  let own : Vocabulary := ⟨[], [], [⟨.declared key, ⟨0, []⟩, [.bytes], .bytes⟩], []⟩
  ⟨⟨key, 1⟩, own, own⟩

-- Operations are ordered too: the unit of the higher key comes first here.
example : UnitData.together [] [asking key% "second", asking key% "first"] = true := by
  decide +kernel
example : UnitData.vocabulary [] [asking key% "second", asking key% "first"] =
    UnitData.vocabulary [] [asking key% "first", asking key% "second"] := by decide +kernel

/-- A kind of messages at a key: four points, read at a position. -/
def points (key : Key) : KindDecl :=
  ⟨key, ⟨0, []⟩, .sequence point (.literal 4), .bounded (.literal 4), point, Core.sequenceItem.key,
    ⟨[.literal 4], [point]⟩⟩

-- Kinds stand beside the units as they are given. Out of the order of their keys they are refused,
-- and so are one twice and one over a type that no unit declares.
example : (UnitData.vocabulary [points key% "left", points key% "right"] [group]).kinds =
    [points key% "left", points key% "right"] := rfl
example : UnitData.together [points key% "left", points key% "right"] [group] = true := by
  decide +kernel
example : UnitData.together [points key% "right", points key% "left"] [group] = false ∧
    UnitData.together [points key% "left", points key% "left"] [group] = false ∧
    UnitData.together [points key% "left"] [asking key% "first"] = false := by decide +kernel

/-- A unit that declares the function of the first again, over its type. -/
def again : UnitData where
  name := ⟨key% "again", 1⟩
  fragment := group.fragment
  owned := ⟨[], [binary key% "add"], [], []⟩

-- One key twice, in either order, and the second unit without the type of the first.
example : (UnitData.vocabulary [] [group, again]).check.toBool = false := by decide +kernel
example : (UnitData.vocabulary [] [again, group]).check.toBool = false := by decide +kernel
example : (UnitData.vocabulary [] [over]).check.toBool = false := by decide +kernel

/-! ## Units that stand together -/

example : UnitData.together [] [group, over] = true := by decide +kernel
example : UnitData.together [] [over, group] = true := by decide +kernel
example : UnitData.together [] [] = true := by decide +kernel
example : [[group, again], [again, group], [over]].map (UnitData.together []) =
    [false, false, false] := by decide +kernel

/-- A unit that is refused beside the first, though what the two declare together is what `over`
declares with it, and is checked. -/
def refused (unit : UnitData) : Bool :=
  UnitData.vocabulary [] [group, unit] == UnitData.vocabulary [] [group, over] &&
    !UnitData.together [] [group, unit] && !UnitData.together [] [unit, group]

example : refused over = false := by decide +kernel
-- Under the name of the first, at another version of it too.
example : refused { over with name := ⟨key% "group", 1⟩ } = true := by decide +kernel
example : refused { over with name := ⟨key% "group", 2⟩ } = true := by decide +kernel
-- Over a type of that key which has no coins.
example : refused { over with
    fragment := { over.fragment with types := [⟨key% "point", false⟩] } } = true := by
  decide +kernel
-- Over a function that no unit declares, and with a fragment that is no vocabulary by itself.
example : refused { over with
    fragment := { over.fragment with functions := [binary key% "ad", binary key% "ae"] } } =
    true := by decide +kernel
example : refused { over with fragment := { over.fragment with types := [] } } = true := by
  decide +kernel

/-- A unit over the type of the first and over a kind, which declares a type, a function and an
operation. -/
def each : UnitData where
  name := ⟨key% "each", 1⟩
  fragment := ⟨[⟨key% "side", false⟩, ⟨key% "point", true⟩], [binary key% "ad"], [hashed],
    [points key% "sent"]⟩
  owned := ⟨[⟨key% "side", false⟩], [binary key% "ad"], [hashed], []⟩

/-- Whether a unit stands beside the first and the kind. -/
def stands (unit : UnitData) : Bool := UnitData.together [points key% "sent"] [group, unit]

example : stands each = true := by decide +kernel
-- With what it declares of one of the three left out of its fragment it does not fit, though what
-- is left there is a vocabulary, and all of it is declared.
example : [{ each.fragment with types := [⟨key% "point", true⟩] },
    { each.fragment with functions := [] }, { each.fragment with operations := [] }].map
      (fun fragment => (passed fragment.check,
        (UnitData.vocabulary [points key% "sent"] [group, each]).holds fragment,
        stands { each with fragment })) =
    [(true, true, false), (true, true, false), (true, true, false)] := by decide +kernel
-- **A unit declares no kind**: neither the one that it is written over nor another one.
example : stands { each with owned := { each.owned with kinds := [points key% "sent"] } } =
    false := by decide +kernel
-- The kind that it is written over is the one that stands beside the units.
example : UnitData.together [] [group, each] = false ∧
    UnitData.together [{ points key% "sent" with
      payload := .sequence point (.literal 5), index := .bounded (.literal 5)
      readArgs := ⟨[.literal 5], [point]⟩ }] [group, each] = false := by decide +kernel

/-- The unit over the type of the first, with a second function of its own. -/
def pair (functions : List FunctionDecl) : UnitData where
  name := ⟨key% "pair", 1⟩
  fragment := ⟨[⟨key% "point", true⟩], [binary key% "ad", binary key% "ae"], [], []⟩
  owned := ⟨[], functions, [], []⟩

-- What it declares stands in its fragment in the order there, each once.
example : UnitData.together [] [group, pair [binary key% "ad", binary key% "ae"]] = true := by
  decide +kernel
example : UnitData.together [] [group, pair [binary key% "ae", binary key% "ad"]] = false := by
  decide +kernel

end QuodTests.Datum.Joined
