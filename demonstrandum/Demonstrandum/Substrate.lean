module

public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.SimSemantics.Append
public import VCVio.OracleComp.SimSemantics.StateT.StateSeparating
public import Quod.Datum.Core
public import Quod.Datum.Def

/-!
# The substrate

The free monad on a signature of operations, its handlers and its fold, the handlers with a
state of their own and their composition, from the probability library, and the datum. This
module defines nothing: every part of the meaning that speaks of a process imports it and
nothing else of the library, so an equation never loads probability. Values and the law of
instantiation speak of no process and import the datum alone.
-/
