module

public import DemonstrandumTests.Support.ValueReader
import Demonstrandum.Semantics.Value

/-!
# Readers that the conditions on a reader refuse

What a step that hears keeps is said at a reader that hears handles (`HearsHandles`) and one that
hears plain values (`HearsPlain`). Each condition refuses a reader. `trustingReader` does not ask
that a plain value hold no handle, so a handle that the other side writes in plain is read as one
and no message is behind it (`trusting_refused`). `countingReader` reads an oracle message as the
natural of its name, so a step that says it hears a natural takes a message into the table
(`counting_refused`).
-/

namespace DemonstrandumTests.Source.Follows.Readers

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.ValueReader

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v)

/-- A reader that takes a plain value at its word, a handle among them. -/
def trustingReader : Reader I (Heard (Val I.carrier) OracleLabel (Name OracleLabel)) :=
  fun type heard => match heard with
    | .plain value => decode I.carrier type value
    | .oracle label name =>
      decode I.carrier type (.handle label.kind label.naturals label.types name)

/-- **A reader that takes a handle written in plain does not hear handles.** -/
theorem trusting_refused (label : OracleLabel) : ¬ HearsHandles (trustingReader I) := by
  intro handles
  have read := handles label (.plain (.handle label.kind label.naturals label.types 0))
    (show Handle label.kind label.naturals label.types from ⟨0⟩)
    (decode_encode I.carrier (handleOf label) (show Handle _ _ _ from ⟨0⟩))
  cases read

/-- A reader that reads an oracle message as the natural of its name, and is otherwise the reader
of values. -/
def countingReader : Reader I (Heard (Val I.carrier) OracleLabel (Name OracleLabel)) :=
  fun type heard => match type, heard with
    | .nat, .oracle _ name => some (show Nat from name)
    | type, heard => valueReader I type heard

/-- **A reader that reads a natural from an oracle message does not hear plain values.** -/
theorem counting_refused (label : OracleLabel) : ¬ HearsPlain (countingReader I) := by
  intro plain
  obtain ⟨chunk, said⟩ := plain .nat (.oracle label 0) (show Nat from 0)
    (fun label same => by cases same) rfl
  cases said

end

end DemonstrandumTests.Source.Follows.Readers
