module

public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.SimSemantics.Append
public import Quod.Datum.Scheme
public import Quod.Datum.Project

/-!
# The substrate

The free monad on a signature of operations, its handlers and its fold, from the probability
library, and the datum. This module defines nothing: every part of the meaning imports it and
nothing else of the library, so an equation never loads probability.
-/
