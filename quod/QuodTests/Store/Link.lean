module

meta import Quod.Store.Tag
meta import Quod.Datum.Scheme
meta import QuodTests.Datum.Instance

/-!
A store of items and linked items, and the code in hand that `resolve` gives from it: a
linked check with a natural of its own, whose slot is filled by a linked query at that
natural. Then what an item of a store reaches, and the tag of a scheme, which digests it.
-/

namespace QuodTests.Store.Link

open Quod.Datum QuodTests.Datum.Instance

meta def named (name : String) : Digest := .of "test" name.toUTF8.data.toList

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
#guard ((store.resolve withCodeword (named "check linked")).map fun code =>
  (code.linked withCodeword, code.signature.naturals)) == some (true, 2)

-- A definition is no linked item, and a linked item whose filler the store lacks has no
-- code in hand.
#guard (store.resolve withCodeword (named "check")).isNone
#guard ((⟨store.items.filter (·.1 != named "query linked")⟩ : Store).resolve withCodeword
  (named "check linked")).isNone

/-! ## What an item reaches -/

-- The linked check reaches itself, its item, and what fills its slot with the item of that.
#guard store.reach (named "check linked") ==
  some [named "check linked", named "check", named "query linked", named "query"]
-- A definition reaches itself alone, and a digest that the store lacks reaches nothing.
#guard store.reach (named "check") == some [named "check"]
#guard (store.reach (named "absent")).isNone
-- The order is not the store's.
#guard (⟨store.items.reverse⟩ : Store).reach (named "check linked") ==
  store.reach (named "check linked")
-- Where an item that is reached is missing, nothing is reached: the filler, or its item.
#guard ((⟨store.items.filter (·.1 != named "query linked")⟩ : Store).reach
  (named "check linked")).isNone
#guard ((⟨store.items.filter (·.1 != named "query")⟩ : Store).reach
  (named "check linked")).isNone

/-- A linked item of the check with fillers by name, as a slot's and as a package's. -/
meta def linking (slots packages : List String) : Item :=
  .linked ⟨named "check", 0, [], [], slots.map (⟨named ·, []⟩), packages.map (⟨named ·, []⟩), []⟩

/-- Linked items that name one another: `a` is filled by `b` and `c`, `b` by `d` and `c`,
`c` by `d`, and `d` by `a` again. -/
meta def tangled : Store :=
  ⟨[(named "check", .definition check), (named "a", linking ["b"] ["c"]),
    (named "b", linking ["d", "c"] []), (named "c", linking ["d"] []),
    (named "d", linking [] ["a"])]⟩

-- What an item names is visited before what follows the item, a slot's filler before a
-- package's; an item that is named twice, or that names what reaches it, is reached once.
#guard tangled.reach (named "a") ==
  some [named "a", named "check", named "b", named "d", named "c"]
#guard tangled.reach (named "c") ==
  some [named "c", named "check", named "d", named "a", named "b"]

/-! ## The tag of a scheme -/

/-- A scheme of the linked check at naturals. -/
meta def scheme (naturals : List Nat) : Scheme Digest :=
  ⟨named "check linked", named "check linked", none, naturals, []⟩

/-- The tag of that scheme in a store, in hexadecimal. -/
meta def tagIn (store : Store) (naturals : List Nat) : Option String :=
  ((scheme naturals).tag store withCodeword).map (·.hex)

#guard (tagIn store [4]).isSome
-- The tag digests the scheme's naturals,
#guard tagIn store [4] != tagIn store [5]
#guard tagIn store [4, 0] != tagIn store [4]
-- and everything that `verify` reaches: a store in which the slot is filled by a linked
-- item of a query under another digest gives another tag,
#guard tagIn ⟨store.items.map fun entry =>
    if entry.1 == named "query" then (named "another query", entry.2)
    else if entry.1 == named "query linked" then
      (entry.1, .linked ⟨named "another query", 0, [], [], [], [], []⟩)
    else entry⟩ [4] != tagIn store [4]
-- and nothing else: not the order of the store, not `prove`.
#guard tagIn ⟨store.items.reverse⟩ [4] == tagIn store [4]
#guard (({ scheme [4] with prove := named "check" } : Scheme Digest).tag
  store withCodeword).map (·.hex) == tagIn store [4]
-- A scheme with an item missing has no tag.
#guard (tagIn ⟨store.items.filter (·.1 != named "query")⟩ [4]).isNone

end QuodTests.Store.Link
