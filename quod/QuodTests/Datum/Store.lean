module

meta import Quod.Datum.Link
meta import QuodTests.Datum.Instance

/-!
A store of items and linked items, and the code in hand that `resolve` gives from it: a
linked check with a natural of its own, whose slot is filled by a linked query at that
natural.
-/

namespace QuodTests.Datum.Store

open Quod.Datum QuodTests.Datum.Instance

meta def named (name : String) : Digest := .of name.toUTF8

/-- The check, the batch's query, and their linked items: the query with nothing bound, and
the check with `m` of its own and its slot filled by the query at `m`. -/
meta def store : Store :=
  ⟨[(named "check", .definition check), (named "query", .definition batchQuery),
    (named "query linked", .linked ⟨named "query", 0, [], [], [], [], []⟩),
    (named "check linked",
      .linked ⟨named "check", 1, [batchOracle], [[queryCodeword]],
        [⟨named "query linked", [.parameter 0]⟩], [], []⟩)]⟩

-- The linked check in hand is an instance that fits, with the two naturals that a caller
-- sees: its own and the check's.
#guard ((store.resolve (named "check linked")).map fun code =>
  (code.linked, code.signature.naturals)) == some (true, 2)

-- A definition is no linked item, and a linked item whose filler the store lacks has no
-- code in hand.
#guard (store.resolve (named "check")).isNone
#guard ((⟨store.items.filter (·.1 != named "query linked")⟩ : Store).resolve
  (named "check linked")).isNone

end QuodTests.Datum.Store
