module

meta import Quod.Store.Link
meta import QuodTests.Datum.Check.Provider

/-!
A package that makes handles in a store: an item of its own, but no filler that code in hand
holds. The relay, which provides an operation of the same kind and makes no handle, is one.
-/

namespace QuodTests.Store.Provider

open Quod.Datum QuodTests.Datum.Check.Provider

meta def named (name : String) : Digest := .of "test" name.toUTF8.data.toList

/-- A package, a definition under it, and their linked items with nothing bound. -/
meta def storeOf (package : Package) (code : Def) : Store :=
  ⟨[(named "package", .package package), (named "code", .definition code),
    (named "package linked", .linked ⟨named "package", 0, [], [], [], [], []⟩),
    (named "code linked",
      .linked ⟨named "code", 0, [], [], [], [⟨named "package linked", []⟩], []⟩)]⟩

-- The provider is refused where it is bound, with the error of a provider's expression.
#guard match (storeOf counter user).link vocabulary (named "code linked") with
  | .error (.code item (.provider "handle")) => item == named "package linked"
  | _ => false
#guard ((storeOf counter user).resolve vocabulary (named "code linked")).isNone
-- The relay is bound, and the code in hand is checked code.
#guard ((storeOf relay asker).resolve vocabulary (named "code linked")).map
  (·.checked vocabulary) == some true

end QuodTests.Store.Provider
