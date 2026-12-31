module

public import PolyFun.PFunctor.Free.Cost
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateSeparating

/-!
# The substrate

The free monad on a signature of operations, its handlers and its fold, the bound of a cost over
the fold, the handlers with a state of their own and their composition, from the probability
library. This module defines nothing: every part of the meaning that speaks of a process imports
it and nothing else of the library, so an equation never loads probability. It imports no datum,
so what imports it for a process alone, as the theory of interactions may, knows no code. Values
and the law of instantiation speak of no process and import the datum alone.
-/
