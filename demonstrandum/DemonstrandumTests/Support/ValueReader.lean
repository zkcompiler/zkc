module

public import Demonstrandum.Source.Follows.Messages
public import Demonstrandum.Bridge.Program.Reading
import Demonstrandum.Semantics.Checked.HandleValues
import Demonstrandum.Semantics.Value

/-!
A line of messages whose plain part is a value of the universe: `valueReader` reads a value that
holds no handle at the type asked, and an oracle message as the handle of its label by its name. It
hears handles and plain values (`valueReader_handles`, `valueReader_plain`).
-/

namespace DemonstrandumTests.ValueReader

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v)

/-- The reader of values: a value that holds no handle, or the handle of an oracle message, read at
the type asked. -/
def valueReader : Reader I (Heard (Val I.carrier) OracleLabel (Name OracleLabel)) :=
  fun type heard => (heardValue I heard).bind (decode I.carrier type)

theorem valueReader_handles : HearsHandles (valueReader I) := by
  intro label heard value found
  obtain ⟨said, heardAs, read⟩ := Option.bind_eq_some_iff.mp found
  have same : .handle label.kind label.naturals label.types
      (show Handle _ _ _ from value).name = said := Provenance.reencode _ _ _ read
  cases heard with
  | plain chunk =>
    subst same
    simp only [heardValue] at heardAs
    split at heardAs
    · cases heardAs
    · rename_i none
      cases heardAs
      exact absurd rfl none
  | oracle other name =>
    subst same
    obtain ⟨kind, naturals, types⟩ := label
    obtain ⟨kind', naturals', types'⟩ := other
    cases heardAs
    rfl

theorem valueReader_plain : HearsPlain (valueReader I) := by
  intro type heard value other found
  cases heard with
  | plain chunk => exact ⟨chunk, rfl⟩
  | oracle label name =>
    exact absurd (decode_handle type (by
      rw [show decode I.carrier type _ = some value from found]; rfl)) (other label)

/-- The reader of values reads an oracle message as the handle of its name. -/
theorem valueReader_reads (label : OracleLabel) (name : Nat) :
    valueReader I (handleOf label) (.oracle label name) =
      some (show Handle label.kind label.naturals label.types from ⟨name⟩) :=
  decode_encode I.carrier (handleOf label) (show Handle _ _ _ from ⟨name⟩)

end

end DemonstrandumTests.ValueReader
