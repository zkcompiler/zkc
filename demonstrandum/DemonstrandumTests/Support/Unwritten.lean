module

public import Demonstrandum.Semantics.Spec.Signature

/-!
The formats of an interpretation of the tests, for tests that read no format: a value is no
bytes, and a read and a coin give nothing. It is no format of a deployment, since two values
are written alike: a statement about a transcript line at such an interpretation says
nothing. One test reads them, as formats that read back no value
(`DemonstrandumTests.Source.Round.Handles.unread_fails`).
-/

open Demonstrandum

@[expose] public section

/-- Formats that write nothing and read nothing. -/
def DemonstrandumTests.unwritten (carrier : Carriers) : Formats carrier :=
  ⟨fun _ _ _ => .empty, fun _ _ _ => none⟩

end
