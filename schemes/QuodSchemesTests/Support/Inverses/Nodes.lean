module

public import Demonstrandum.Source.Law.Owes.Nothing
public import Demonstrandum.Source.Law.Sound.Before
public import Demonstrandum.Source.Unsized.Callees
public import Demonstrandum.Source.Unsized.Larger
public import QuodLibrary.Arithmetic.Unsized
public import QuodSchemesTests.Support.Inverses.Datum

/-!
# The rules at the nodes of the protocols of the text `inverses`

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.

Each protocol is here as one that is called. Of one that calls others are the rules at its nodes,
with what they leave to an author.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.Inverses
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} (answers : QueryImpl (Asks I) Id)

/-! ## `Divides` -/

def Divides.exported : Exported v := ⟨Divides.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Divides.plain : Demonstrandum.Source.Round.isPlain Divides.linked = true :=
    by decide +kernel

theorem Divides.heard : opensHeard (Demonstrandum.Source.Round.publicView Divides.linked).body.steps
    = true := by decide +kernel

/-- What a caller takes of `Divides`. -/
theorem Divides.called (sizes : List Nat) (long : sizes.length = 0) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Divides.exported sizes claim :=
  .of_callableAt (Round.callableAt_of_plain Divides.exported long Divides.plain (decode I.carrier) _
      claim)

/-- `Divides` starts at no coin. -/
theorem Divides.hears (sizes : List Nat) (long : sizes.length = 0) (claim : Val I.carrier × Unit) :
    ((Divides.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  hears_of_plain (exported := Divides.exported) Divides.plain Divides.heard long claim

end

end QuodSchemesTests.Support.InversesRules
