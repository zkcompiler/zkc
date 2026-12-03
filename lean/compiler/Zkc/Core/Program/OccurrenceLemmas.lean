module

public import Zkc.Core.Program.Identity

@[expose] public section

/-!
Slots, deployment frames, and lemmas on occurrences.

This module holds the deployment-level predicates, slot projections, and theorems about paths
and occurrences, kept separate from the base identity types in `Program/Identity.lean`.
-/

namespace Zkc.Core

/-- The applications of a path in two parts are those of the first, then those of the
second. -/
theorem Frame.applications_append : ∀ (first second : List Frame),
    Frame.applications (first ++ second) = Frame.applications first ++ Frame.applications second
  | [], _ => rfl
  | .application _ :: rest, second => by
    simp [Frame.applications, Frame.applications_append rest second]
  | .iteration _ _ :: rest, second => by
    simp [Frame.applications, Frame.applications_append rest second]
  | .attempt _ _ :: rest, second => by
    simp [Frame.applications, Frame.applications_append rest second]
  | .line _ :: rest, second => by
    simp [Frame.applications, Frame.applications_append rest second]

/-- The applications of a path with one more application: its key is added. -/
theorem Frame.applications_application (path : List Frame) (key : Key) :
    Frame.applications (path ++ [.application key]) = Frame.applications path ++ [key] := by
  rw [Frame.applications_append]; rfl

/-- An iteration's frame adds no application. -/
theorem Frame.applications_iteration (path : List Frame) (key : Key) (i : Nat) :
    Frame.applications (path ++ [.iteration key i]) = Frame.applications path := by
  rw [Frame.applications_append]; simp [Frame.applications]

/-- A path of a program: every frame of it is one that a program's meaning makes, an
application or an iteration. -/
abbrev Frame.AllOfProgram (path : List Frame) : Prop := ∀ frame ∈ path, frame.ofProgram = true

/-- An occurrence of a program: its path is a program's. -/
def Occurrence.OfProgram (at_ : Occurrence) : Prop := Frame.AllOfProgram at_.path

/-- Under two frames, or at two occurrences, the occurrences differ. -/
theorem Occurrence.under_inj {first second : Frame} {a b : Occurrence}
    (same : a.under first = b.under second) : first = second ∧ a = b := by
  obtain ⟨pathA, keyA⟩ := a
  obtain ⟨pathB, keyB⟩ := b
  simp only [Occurrence.under, Occurrence.mk.injEq, List.cons.injEq] at same
  exact ⟨same.1.1, by rw [same.1.2, same.2]⟩

/-- An occurrence under a frame of a deployment is no occurrence of a program. -/
theorem Occurrence.under_ne_ofProgram {frame : Frame} (put : frame.ofProgram = false)
    (a : Occurrence) {b : Occurrence} (program : b.OfProgram) : a.under frame ≠ b := by
  intro same
  have here := program frame (by rw [← same]; exact List.mem_cons_self)
  rw [put] at here
  cases here

/-- A path of frames of a program, then more of them, is one. -/
theorem Occurrence.ofProgram_of_append {root tail : List Frame} {at_ : Occurrence}
    (path : at_.path = root ++ tail) (ofRoot : Frame.AllOfProgram root)
    (ofTail : Frame.AllOfProgram tail) : at_.OfProgram := by
  intro frame here
  rw [path] at here
  rcases List.mem_append.mp here with here | here
  · exact ofRoot frame here
  · exact ofTail frame here

/-- Whether an occurrence is one that the line with the key `key` added: its path begins with
that line's frame. -/
def Occurrence.addedBy (key : Key) (at_ : Occurrence) : Bool :=
  match at_.path with
  | .line k :: _ => decide (k = key)
  | _ => false

/-- Whether an occurrence is one that a line added: its path begins with a line's frame. -/
def Occurrence.addedByLine (at_ : Occurrence) : Bool :=
  match at_.path with
  | .line _ :: _ => true
  | _ => false

/-- What a line adds under a key is added by a line. -/
theorem Occurrence.addedByLine_under (key : Key) (at_ : Occurrence) :
    (at_.under (.line key)).addedByLine = true := by
  simp [Occurrence.addedByLine, Occurrence.under]

/-- No occurrence of a program is added by a line. -/
theorem Occurrence.addedByLine_ofProgram {at_ : Occurrence} (program : at_.OfProgram) :
    at_.addedByLine = false := by
  obtain ⟨path, k⟩ := at_
  cases path with
  | nil => rfl
  | cons frame rest =>
      have made := program frame List.mem_cons_self
      cases frame <;> first | rfl | cases made

/-- What a line adds under its key is added by that line. -/
theorem Occurrence.addedBy_under (key : Key) (at_ : Occurrence) :
    (at_.under (.line key)).addedBy key = true := by
  simp [Occurrence.addedBy, Occurrence.under]

/-- No occurrence of a program is added by a line. -/
theorem Occurrence.addedBy_ofProgram (key : Key) {at_ : Occurrence} (program : at_.OfProgram) :
    at_.addedBy key = false := by
  obtain ⟨path, k⟩ := at_
  cases path with
  | nil => rfl
  | cons frame rest =>
      have made := program frame List.mem_cons_self
      cases frame <;> first | rfl | cases made

/-- The keys of the lines on a path, the outermost first. -/
def Frame.lines : List Frame → List Key
  | [] => []
  | .line key :: rest => key :: Frame.lines rest
  | .application _ :: rest => Frame.lines rest
  | .iteration _ _ :: rest => Frame.lines rest
  | .attempt _ _ :: rest => Frame.lines rest

/-- A slot of a deployed scheme: the static name of an event below the lines of the scheme. The
keys of the lines that added it, the outermost first, and the site of the event of the program
that it was added at; no key for an event of the program itself. A site of the program is the
slot with no key (`Slot.ofSite`), and what a line adds is at another slot
(`Occurrence.slot_under_line_ne`), so a table keyed by the slot tells the two apart where one
keyed by the site does not. The tables of a resolved scheme are keyed by it (`SlotTable`,
`Scheme/Resolve.lean`). -/
structure Slot where
  lines : List Key
  site : Site
deriving DecidableEq, Repr

/-- A site of the program, as a slot: no line added it. -/
def Slot.ofSite (site : Site) : Slot := ⟨[], site⟩

/-- The slot of an occurrence. -/
def Occurrence.slot (at_ : Occurrence) : Slot := ⟨Frame.lines at_.path, at_.site⟩

/-- The slot at which a line added the event of this slot: the slot without its first key. What
a line tells of a coin is at the coin's occurrence under the line's key, so the told value's
slot is the coin's with that key in front, and this is the coin's slot. -/
def Slot.addedAt (slot : Slot) : Slot := ⟨slot.lines.drop 1, slot.site⟩

/-- What a line adds at an occurrence was added at the occurrence's slot. -/
theorem Occurrence.slot_under_line_addedAt (key : Key) (at_ : Occurrence) :
    (at_.under (.line key)).slot.addedAt = at_.slot := rfl

/-- No frame of the line `key` is on the occurrence's path: the line `key` has not added it, and
it is not below anything that the line `key` added. It says nothing of what the line adds at
the occurrence: a coin of the program is without every line, and a line may add an event at
it. -/
def Occurrence.Without (key : Key) (at_ : Occurrence) : Prop := Frame.line key ∉ at_.path

/-- Under a frame of a deployment the site is the same: of an attempt because the coin is the
program's, of a line although what the line adds is another event. -/
theorem Occurrence.site_under {frame : Frame} (put : frame.ofProgram = false) (at_ : Occurrence) :
    (at_.under frame).site = at_.site := by
  cases frame with
  | application _ => cases put
  | iteration _ _ => cases put
  | attempt _ _ => rfl
  | line _ => rfl

/-- What a line adds is at the slot of the event that it was added at, with the line's key in
front. -/
theorem Occurrence.slot_under_line (key : Key) (at_ : Occurrence) :
    (at_.under (.line key)).slot = ⟨key :: at_.slot.lines, at_.slot.site⟩ := rfl

/-- **An occurrence above every line**: no line's frame is on its path. An occurrence of a
program is one, and so is a coin of a program under the frame of an attempt; what a line adds
is not. It is what a line reads of the occurrence of an event of the protocol above it: the
event's slot is its site's, and no line added it. -/
def Occurrence.Unlined (at_ : Occurrence) : Prop := Frame.lines at_.path = []

/-- An occurrence of a program is above every line. -/
theorem Occurrence.unlined_ofProgram {at_ : Occurrence} (program : at_.OfProgram) :
    at_.Unlined := by
  obtain ⟨path, key⟩ := at_
  show Frame.lines path = []
  induction path with
  | nil => rfl
  | cons frame rest ih =>
      have rest' := ih fun f here => program f (List.mem_cons_of_mem _ here)
      have first := program frame List.mem_cons_self
      cases frame with
      | application _ => exact rest'
      | iteration _ _ => exact rest'
      | attempt _ _ => cases first
      | line _ => cases first

/-- Under the frame of an attempt an occurrence above every line is above every line. -/
theorem Occurrence.Unlined.under_attempt {at_ : Occurrence} (unlined : at_.Unlined) (key : Key)
    (number : Nat) : (at_.under (.attempt key number)).Unlined :=
  unlined

/-- An occurrence above every line is at the slot of its site. -/
theorem Occurrence.Unlined.slot {at_ : Occurrence} (unlined : at_.Unlined) :
    at_.slot = Slot.ofSite at_.site := by
  show Slot.mk (Frame.lines at_.path) _ = Slot.mk [] _
  rw [unlined]

/-- No line added an occurrence above every line. -/
theorem Occurrence.Unlined.addedByLine {at_ : Occurrence} (unlined : at_.Unlined) :
    at_.addedByLine = false := by
  obtain ⟨path, key⟩ := at_
  cases path with
  | nil => rfl
  | cons frame rest => cases frame <;> first | rfl | cases unlined

/-- An occurrence of a program is at a slot of the program. -/
theorem Occurrence.slot_ofProgram {at_ : Occurrence} (program : at_.OfProgram) :
    at_.slot = Slot.ofSite at_.site :=
  (Occurrence.unlined_ofProgram program).slot

/-- What a line adds is at no slot of the program. -/
theorem Occurrence.slot_under_line_ne (key : Key) (at_ : Occurrence) (site : Site) :
    (at_.under (.line key)).slot ≠ Slot.ofSite site := by
  intro same
  have lines := congrArg Slot.lines same
  cases lines

/-- An occurrence of a program is without every line. -/
theorem Occurrence.without_of_program {at_ : Occurrence} (program : at_.OfProgram) (key : Key) :
    at_.Without key := by
  intro here
  have made := program _ here
  cases made

/-- What the line `key` adds is none of the occurrences without it. -/
theorem Occurrence.under_line_ne_of_without {key : Key} (a : Occurrence) {b : Occurrence}
    (without : b.Without key) : a.under (.line key) ≠ b := by
  intro same
  exact without (by rw [← same]; exact List.mem_cons_self)

/-- Under a frame that is not the line `key`'s, an occurrence without that line stays without
it: what another line adds, and a coin under the frame of an attempt. Below several lines and a
retry, each line finds the occurrences above it without its own keys. -/
theorem Occurrence.without_under {key : Key} {frame : Frame} (apart : frame ≠ .line key)
    {at_ : Occurrence} (without : at_.Without key) : (at_.under frame).Without key := by
  intro here
  rcases List.mem_cons.mp here with same | here
  · exact apart same.symm
  · exact without here

/-- What another line adds at an occurrence without the line `key` is without it too. -/
theorem Occurrence.without_under_line {key other : Key} (apart : other ≠ key) {at_ : Occurrence}
    (without : at_.Without key) : (at_.under (.line other)).Without key :=
  Occurrence.without_under (fun same => apart (Frame.line.inj same)) without

end Zkc.Core
