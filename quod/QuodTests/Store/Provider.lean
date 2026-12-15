module

meta import Quod.Store.Link
meta import QuodTests.Datum.Check.Provider

/-!
A package that makes handles in a store: an item of its own, bound like any other, into checked
code in hand that makes handles. The relay, which provides an operation of the same kind and
makes no handle, is bound into checked code that makes none. A description whose slot the
code under the provider fills is not bound, with the error of a provider's expression; the
same description over the code under the relay is.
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

-- The provider is bound, and the code in hand that holds it is checked code, which makes
-- handles.
#guard ((storeOf counter user).resolve vocabulary (named "code linked")).map
  (fun code => code.checked vocabulary && !code.makesNoHandle) == some true
-- The relay is bound, and the code in hand that holds it is checked code, which makes none.
#guard ((storeOf relay asker).resolve vocabulary (named "code linked")).map
  (fun code => code.checked vocabulary && code.makesNoHandle) == some true

/-- The store of a package and a definition under it, with a description whose one slot the
linked definition fills. -/
meta def describedStore (package : Package) (code : Def) : Store :=
  ⟨(storeOf package code).items ++
    [(named "description", .description (describingWith code.signature)),
     (named "description linked",
       .linked ⟨named "description", 0, [], [], [⟨named "code linked", []⟩], [], []⟩)]⟩

-- The description over the code under the provider is refused where it is bound, with the
-- error of a provider's expression.
#guard match (describedStore counter user).linkDescription vocabulary
    (named "description linked") with
  | .error (.code item (.provider "handle")) => item == named "description linked"
  | _ => false
-- Over the code under the relay, it is bound, and it is a checked description.
#guard ((describedStore relay asker).resolveDescription vocabulary
  (named "description linked")).map (·.checked vocabulary) == some true

end QuodTests.Store.Provider
