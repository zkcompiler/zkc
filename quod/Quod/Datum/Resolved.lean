module

public import Quod.Datum.Def

/-!
# Code in hand

A definition and a package are open: their families and slots are parameters. Code in hand is
a definition or a package with its families given and with what fills its slots and packages
in hand in turn: a tree, with no digest in it. It is what a statement of the formal side
speaks of, since the meaning of code in hand is a function of it by structure alone.

A linked item (`Quod.Datum.Link`) is the same binding with the fillers named by digest: the
form that has canonical bytes and that a store holds. `Store.resolve` gives the one from the
other.
-/

namespace Quod.Datum

@[expose] public section

mutual

/-- A definition with its families and slots bound. -/
inductive Resolved where
  | mk (code : Def) (families : List Ty) (slots : List Resolved)
      (packages : List ResolvedPackage)

/-- A package with its families and slots bound. -/
inductive ResolvedPackage where
  | mk (code : Package) (families : List Ty) (slots : List Resolved)
      (packages : List ResolvedPackage)

end

end

end Quod.Datum
