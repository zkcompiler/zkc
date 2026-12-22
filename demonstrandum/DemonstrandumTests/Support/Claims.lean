module

public import Demonstrandum.Source.Follows.Root

/-!
The start of a description of one verifier, for the tests of the rules of steps: the frame of the
claim and of what is kept, and the site of an export at the payloads heard.
-/

namespace DemonstrandumTests

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v}

/-- The frame of the start of a description of one verifier, whose witness is the empty tuple:
the group holds the claim and the witness, the reader the claim, and what is kept comes with the
claim. -/
def start {Kept : Type} : Frame I Kept (Val I.carrier × Kept) :=
  ⟨fun claim => [.tuple [], claim.1], fun claim => [claim.1], Prod.snd⟩

/-- A value on the wire and the table of the messages heard before it. -/
abbrev Entry (I : Interpretation v) (Salt Payload : OracleLabel → Type) :=
  Val I.carrier × Handles OracleLabel (Salted Salt Payload)

/-- The site of an export at the payloads heard. -/
abbrev siteAt {Plain : Type} {Salt Payload : OracleLabel → Type}
    (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
    (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (root : ResolvedDescription) (sizes : List Nat) :
    Site I (Heard Plain OracleLabel (Name OracleLabel))
      (Heard Plain OracleLabel (Salted Salt Payload))
      (Handles OracleLabel (Salted Salt Payload)) :=
  siteOf I read (payloadsHeard Plain Salt payloads) root sizes

end

end DemonstrandumTests
