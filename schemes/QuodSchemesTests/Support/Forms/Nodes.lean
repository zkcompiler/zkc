module

public import Demonstrandum.Source.Law.Owes.Nothing
public import Demonstrandum.Source.Law.Sound.Before
public import Demonstrandum.Source.Unsized.Callees
public import Demonstrandum.Source.Unsized.Larger
public import QuodLibrary.Arithmetic.Unsized
public import QuodSchemesTests.Support.Forms.Datum

/-!
# The rules at the nodes of the protocols of the text `forms`

`just data` writes this module from `forms.quod`, the text beside it, and nothing here is written by
hand.

Each protocol is here as one that is called. Of one that calls others are the rules at its nodes,
with what they leave to an author.
-/

namespace QuodSchemesTests.Support.FormsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.Forms
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} (answers : QueryImpl (Asks I) Id)

/-! ## `Answers` -/

def Answers.exported : Exported v := ⟨Answers.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Answers.plain : Demonstrandum.Source.Round.isPlain Answers.linked = true :=
    by decide +kernel

theorem Answers.heard : opensHeard (Demonstrandum.Source.Round.publicView Answers.linked).body.steps
    = true := by decide +kernel

/-- What a caller takes of `Answers`. -/
theorem Answers.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Answers.exported sizes claim :=
  .of_callableAt (Round.callableAt_of_plain Answers.exported long Answers.plain (decode I.carrier) _
      claim)

/-- `Answers` starts at no coin. -/
theorem Answers.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    ((Answers.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  hears_of_plain (exported := Answers.exported) Answers.plain Answers.heard long claim

/-! ## `Powers` -/

def Powers.exported : Exported v := ⟨Powers.linked, .of_holds Declared.holds (by decide +kernel)⟩

-- `Powers` has no rule here: it calls nothing and is no round.

/-! ## `Names` -/

def Names.exported : Exported v := ⟨Names.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Names.plain : Demonstrandum.Source.Round.isPlain Names.linked = true := by decide +kernel

theorem Names.heard : opensHeard (Demonstrandum.Source.Round.publicView Names.linked).body.steps =
    true := by decide +kernel

/-- What a caller takes of `Names`. -/
theorem Names.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Names.exported sizes claim :=
  .of_callableAt (Round.callableAt_of_plain Names.exported long Names.plain (decode I.carrier) _
      claim)

/-- `Names` starts at no coin. -/
theorem Names.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    ((Names.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  hears_of_plain (exported := Names.exported) Names.plain Names.heard long claim

end

end QuodSchemesTests.Support.FormsRules
