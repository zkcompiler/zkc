module

import Quod.Datum.Check.Vocabulary
import Quod.Datum.Joined

/-!
# Tests of what units declare together

Two units declare a type and a function, and an operation and a function over the other's type.
Together they declare one vocabulary, which is checked and is the same in either order of the units.
What a unit declares over the declarations of another counts once: its fragment repeats them, and
only its own are taken. So it is with two units of an operation and a kind each. Two units that
declare one key have no vocabulary that is checked.

Units stand together in either order. Each condition of it has a pair that meets the others: a unit
beside another of its name, one that says of the other's type what the other does not, and one whose
fragment has not the type, the function, the operation or the kind that the unit declares, or has
two functions in another order.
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

example : UnitData.vocabulary [group, over] =
    ⟨[⟨key% "point", true⟩], [binary key% "ad", binary key% "add"], [hashed], []⟩ := by
  decide +kernel
example : (UnitData.vocabulary [group, over]).check = .ok () := by decide +kernel
-- The order of the units is not in it.
example : UnitData.vocabulary [over, group] = UnitData.vocabulary [group, over] := by
  decide +kernel
example : UnitData.vocabulary [] = ⟨[], [], [], []⟩ := rfl

/-- A unit of an operation on bytes and a kind of messages, both under the unit's key. -/
def messages (key : Key) : UnitData :=
  let own : Vocabulary := ⟨[], [], [⟨.declared key, ⟨0, []⟩, [.bytes], .bytes⟩],
    [⟨key, ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
      Core.sequenceItem.key, ⟨[.literal 4], [.nat]⟩⟩]⟩
  ⟨⟨key, 1⟩, own, own⟩

-- Operations and kinds are ordered too: the unit of the higher key comes first here.
example : UnitData.together [messages key% "second", messages key% "first"] = true := by
  decide +kernel
example : UnitData.vocabulary [messages key% "second", messages key% "first"] =
    UnitData.vocabulary [messages key% "first", messages key% "second"] := by decide +kernel

/-- A unit that declares the function of the first again, over its type. -/
def again : UnitData where
  name := ⟨key% "again", 1⟩
  fragment := group.fragment
  owned := ⟨[], [binary key% "add"], [], []⟩

-- One key twice, in either order, and the second unit without the type of the first.
example : (UnitData.vocabulary [group, again]).check.toBool = false := by decide +kernel
example : (UnitData.vocabulary [again, group]).check.toBool = false := by decide +kernel
example : (UnitData.vocabulary [over]).check.toBool = false := by decide +kernel

/-! ## Units that stand together -/

example : UnitData.together [group, over] = true := by decide +kernel
example : UnitData.together [over, group] = true := by decide +kernel
example : UnitData.together [] = true := by decide +kernel
example : [[group, again], [again, group], [over]].map UnitData.together =
    [false, false, false] := by decide +kernel

/-- A unit that is refused beside the first, though what the two declare together is what `over`
declares with it, and is checked. -/
def refused (unit : UnitData) : Bool :=
  UnitData.vocabulary [group, unit] == UnitData.vocabulary [group, over] &&
    !UnitData.together [group, unit] && !UnitData.together [unit, group]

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

/-- A unit over the type of the first that declares a type, a function, an operation and a kind. -/
def each : UnitData where
  name := ⟨key% "each", 1⟩
  fragment := ⟨[⟨key% "side", false⟩, ⟨key% "point", true⟩], [binary key% "ad"], [hashed],
    (messages key% "sent").owned.kinds⟩
  owned := ⟨[⟨key% "side", false⟩], [binary key% "ad"], [hashed],
    (messages key% "sent").owned.kinds⟩

example : UnitData.together [group, each] = true := by decide +kernel
-- With what it declares of one of the four left out of its fragment it does not fit, though what is
-- left there is a vocabulary, and all of it is declared.
example : [{ each.fragment with types := [⟨key% "point", true⟩] },
    { each.fragment with functions := [] }, { each.fragment with operations := [] },
    { each.fragment with kinds := [] }].map (fun fragment =>
      (passed fragment.check, (UnitData.vocabulary [group, each]).holds fragment,
        UnitData.together [group, { each with fragment }])) =
    [(true, true, false), (true, true, false), (true, true, false), (true, true, false)] := by
  decide +kernel

/-- The unit over the type of the first, with a second function of its own. -/
def pair (functions : List FunctionDecl) : UnitData where
  name := ⟨key% "pair", 1⟩
  fragment := ⟨[⟨key% "point", true⟩], [binary key% "ad", binary key% "ae"], [], []⟩
  owned := ⟨[], functions, [], []⟩

-- What it declares stands in its fragment in the order there, each once.
example : UnitData.together [group, pair [binary key% "ad", binary key% "ae"]] = true := by
  decide +kernel
example : UnitData.together [group, pair [binary key% "ae", binary key% "ad"]] = false := by
  decide +kernel

end QuodTests.Datum.Joined
