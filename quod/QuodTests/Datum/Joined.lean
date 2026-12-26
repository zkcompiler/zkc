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

end QuodTests.Datum.Joined
