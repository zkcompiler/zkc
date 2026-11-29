import Zkc.Core.Scheme.Proof.UniqueOccs
import Zkc.Tests.Core.AttemptMarks

/-!
What a deployment adds to an occurrence: a line's frame, its slot, its keys, and the frame of an
attempt.

The protocol is the one of `AttemptMarks.lean`. From the empty path every occurrence of its
meaning is an occurrence of a program (`protocolMeaning_occsOfProgram`), so an occurrence under
the key of a line is none of them; it is at a slot of the program, and what a line adds is at
another slot though at the same site; two keys of a line tell their occurrences apart; a coin
under the frame of an attempt is still without every line.
-/

namespace Zkc.Core.AddedOccurrencesTests
open Zkc.Core Zkc.Core.Shapes Zkc.Core.AttemptMarksTests

/-- `protocolMeaning_occsOfProgram`, applied: from the empty path, no occurrence of the protocol
is an occurrence under the key of a line, whatever the key and the occurrence. -/
theorem line_occurrence_new (line : Key) (at_ : Occurrence) :
    Protocol.OccsIn plainModel (fun occ => at_.under (.line line) ≠ occ)
      (protocolMeaning plainModel program Member.head [] .nil) :=
  Protocol.occsIn_mono plainModel
    (fun _ made => Occurrence.under_ne_ofProgram rfl at_ made)
    (protocolMeaning_occsOfProgram plainModel program Member.head []
      (fun _ here => nomatch here) _)

/-- Every occurrence of the protocol is at a slot of the program and without every line: what a
table of a scheme by slot says of the program's sites is not said of what a line adds, and a
second line below a first finds what the first added without its own key. -/
theorem program_slots (key : Key) :
    Protocol.OccsIn plainModel (fun occ => occ.slot = Slot.ofSite occ.site ∧ occ.Without key)
      (protocolMeaning plainModel program Member.head [] .nil) :=
  Protocol.occsIn_mono plainModel
    (fun _ made => ⟨Occurrence.slot_ofProgram made, Occurrence.without_of_program made key⟩)
    (protocolMeaning_occsOfProgram plainModel program Member.head []
      (fun _ here => nomatch here) _)

/-- A seed under one key and a nonce under another, added at the request `⟨[], 2⟩`: at the
request's site, at two slots that are not the request's, and the nonce is without the seed's
key, so a line below with the seed's key finds it new. -/
theorem added_slots :
    let request : Occurrence := ⟨[], ⟨2⟩⟩
    let seed := request.under (.line ⟨900⟩)
    let nonce := request.under (.line ⟨901⟩)
    seed.site = request.site ∧ nonce.site = request.site ∧
      seed.slot ≠ Slot.ofSite request.site ∧ nonce.slot ≠ Slot.ofSite request.site ∧
      seed.slot ≠ nonce.slot ∧ nonce.Without ⟨900⟩ :=
  ⟨rfl, rfl, Occurrence.slot_under_line_ne _ _ _, Occurrence.slot_under_line_ne _ _ _, by decide,
    Occurrence.without_under_line (by decide) (by intro here; cases here)⟩

/-- Two keys of one line, as a line that adds a seed and a nonce at a coin uses them: under each
key the occurrences are told apart, and the two keys never meet. -/
theorem line_keys_apart {seed nonce : Key} (apart : seed ≠ nonce) :
    (∀ a b : Occurrence, a.under (.line seed) = b.under (.line seed) → a = b) ∧
      (∀ a b : Occurrence, a.under (.line nonce) = b.under (.line nonce) → a = b) ∧
      ∀ a b : Occurrence, a.under (.line seed) ≠ b.under (.line nonce) :=
  ⟨fun _ _ same => (Occurrence.under_inj same).2, fun _ _ same => (Occurrence.under_inj same).2,
    fun _ _ same => apart (Frame.line.inj (Occurrence.under_inj same).1)⟩

/-- An occurrence without the two keys is neither a seed nor a nonce: what the line asks of the
occurrences above it follows from their being without its keys. -/
theorem line_keys_new {seed nonce : Key} {at_ : Occurrence} (noSeed : at_.Without seed)
    (noNonce : at_.Without nonce) :
    (∀ a : Occurrence, at_ ≠ a.under (.line seed)) ∧
      (∀ a : Occurrence, at_ ≠ a.under (.line nonce)) :=
  ⟨fun a same => Occurrence.under_line_ne_of_without a noSeed same.symm,
    fun a same => Occurrence.under_line_ne_of_without a noNonce same.symm⟩

/-- A private coin under the frame of an attempt, as a retry marks it: it is no occurrence of a
program, and it is still without every line, so what a line adds is none of them either. -/
theorem attempt_coin_without (key : Key) (attempt : Key) (number : Nat) :
    ¬ ((⟨[], ⟨2⟩⟩ : Occurrence).under (.attempt attempt number)).OfProgram ∧
      ((⟨[], ⟨2⟩⟩ : Occurrence).under (.attempt attempt number)).Without key ∧
      ∀ a : Occurrence,
        a.under (.line key) ≠ (⟨[], ⟨2⟩⟩ : Occurrence).under (.attempt attempt number) := by
  have without : ((⟨[], ⟨2⟩⟩ : Occurrence).under (.attempt attempt number)).Without key :=
    Occurrence.without_under (fun same => by cases same) (fun here => by cases here)
  refine ⟨fun program => ?_, without, fun a => Occurrence.under_line_ne_of_without a without⟩
  have made := program (.attempt attempt number) List.mem_cons_self
  cases made

end Zkc.Core.AddedOccurrencesTests
