module

@[expose] public section

/-!
Identity: keys, roles, labels, occurrences, sites, slots, places, the tags of a scheme's lines,
reasons.

A key identifies a definition, an event or a block; a number is a position and nothing else.
An occurrence is where an event happened in a run: the path of applications, iterations and
attempts that reached it, then its key.
-/

namespace Zkc.Core

/-- That the equality of naturals as a truth value is equality, from its decision. Names, roles
and the numbers of keys are naturals, and lemmas about `==` on them ask for this fact. Since
Lean 4.36 instance search finds it through the order of naturals, in a way that depends on
`Classical.choice`; the core takes the one that depends on no axiom. It is scoped: it applies
inside `Zkc.Core` and its namespaces and to nobody who only imports the core. -/
scoped instance (priority := high) lawfulEqualityOfNaturals : LawfulBEq Nat := instLawfulBEq

/-- The key of a definition or of an instruction: of the event, the block, the loop, the
choice, the guard or the application that the instruction is. The producer gives it. The meaning
of an interactive protocol does not depend on which keys are chosen; the identity of a deployed
scheme and its transcript do. What must hold of keys: the instructions of a definition's body
have different keys, except that the blocks of one stepped loop repeat them, each under its
number; the keys of the definitions of a program are different. -/
structure Key where
  number : Nat
deriving DecidableEq, Repr, Hashable

/-- The name of a value in a program by names: a number. A definition binds each of its names at
one place. -/
abbrev Name := Nat

abbrev Role := Nat

/-- The roles that hold a value: strictly increasing, so that equal sets are equal. Every
operation below keeps the order. -/
abbrev Holders := List Role

namespace Holders

def insert (r : Role) : Holders → Holders
  | [] => [r]
  | h :: rest => if r < h then r :: h :: rest else if r = h then h :: rest else h :: insert r rest

def ofList (roles : List Role) : Holders := roles.foldr insert []

def map (ρ : Role → Role) (holders : Holders) : Holders := ofList (List.map ρ holders)

end Holders

/-- One step of the path to an event. An iteration is reached by the key of its loop and its
number, so that it is not confused with an application or with another loop. An attempt is
the key of the attempt and its number: the retry of a deployed role puts it in front of every
private coin that the role owns in the body of that attempt, so that a coin asked again in a
later attempt is asked at another occurrence. Nothing between roles is under it, and neither
is a request to a service. A line is the key under which a line of a scheme adds an event of its
own at an event of the level above it, a value that it tells or a coin that it asks: the line
puts the frame in front of that event's path, so that what it adds is at no occurrence of the
program and at no occurrence that another key adds. A line that adds several events at one
event has a key for each. -/
inductive Frame where
  | application (key : Key)
  | iteration (loop : Key) (number : Nat)
  | attempt (key : Key) (number : Nat)
  | line (key : Key)
deriving DecidableEq, Repr

/-- A frame that the meaning of a program makes: an application or an iteration. The frame of an
attempt is put in front of a path by a deployment that retries the attempt, and the frame of a
line by a line of a scheme. -/
def Frame.ofProgram : Frame → Bool
  | .application _ => true
  | .iteration _ _ => true
  | .attempt _ _ => false
  | .line _ => false

/-- What names an instruction, a field of the record of a run, or a block: a key, or the key
of a loop and the number of one of its iterations, which a block of a stepped loop is and
whose frame is `Frame.iteration loop number`. -/
inductive Label where
  | key (key : Key)
  | step (loop : Key) (number : Nat)
deriving DecidableEq, Repr

structure Occurrence where
  path : List Frame
  key : Key
deriving DecidableEq, Repr

/-- A site: the keys of the applications that reach an instruction from the entry, then its
key. Under a loop or in the blocks of a stepped loop it stands for every occurrence. -/
structure Site where
  through : List Key
  key : Key
deriving DecidableEq, Repr

/-- A place in a program: the key of the definition, the blocks around the instruction (each
the key of its loop and its number, the outermost first), the key of the instruction, and the
role when it is about a role program. A place names one instruction of a definition. -/
structure Place where
  definition : Key
  blocks : List (Key × Nat)
  instruction : Option Key
  role : Option Role
deriving DecidableEq, Repr

/-- The keys of the applications on a path; iterations, attempts and lines are dropped. -/
def Frame.applications : List Frame → List Key
  | [] => []
  | .application key :: rest => key :: Frame.applications rest
  | .iteration _ _ :: rest => Frame.applications rest
  | .attempt _ _ :: rest => Frame.applications rest
  | .line _ :: rest => Frame.applications rest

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

/-- The site of an occurrence: of the event of the program that it is, or that it was added at.
The frame of an attempt is dropped because a coin under it is still the program's coin, asked
again. The frame of a line is dropped too, so what a line adds has the site of the event that it
was added at (`Occurrence.site_under`); what tells the two apart is the slot
(`Occurrence.slot`). -/
def Occurrence.site (at_ : Occurrence) : Site := ⟨Frame.applications at_.path, at_.key⟩

/-- The occurrence under a frame that a deployment puts in front of its path: the attempt of a
retry in front of a private coin of the attempt's body, the key of a line in front of what the
line adds. -/
def Occurrence.under (frame : Frame) (at_ : Occurrence) : Occurrence :=
  ⟨frame :: at_.path, at_.key⟩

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

/-- An occurrence of a program is at a slot of the program. -/
theorem Occurrence.slot_ofProgram {at_ : Occurrence} (program : at_.OfProgram) :
    at_.slot = Slot.ofSite at_.site := by
  obtain ⟨path, key⟩ := at_
  have none_ : ∀ (path : List Frame), (∀ frame ∈ path, frame.ofProgram = true) →
      Frame.lines path = [] := by
    intro path
    induction path with
    | nil => intro _; rfl
    | cons frame rest ih =>
        intro all
        have rest' := ih fun f here => all f (List.mem_cons_of_mem _ here)
        have first := all frame List.mem_cons_self
        cases frame with
        | application _ => exact rest'
        | iteration _ _ => exact rest'
        | attempt _ _ => cases first
        | line _ => cases first
  show Slot.mk (Frame.lines path) _ = Slot.mk [] _
  rw [none_ path program]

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

/-- The number of the attempt that an occurrence is in: that of the first frame of an attempt
on its path, `0` with none. -/
def Occurrence.attempt (at_ : Occurrence) : Nat :=
  go at_.path
where
  go : List Frame → Nat
    | [] => 0
    | .attempt _ number :: _ => number
    | _ :: rest => go rest

/-- The part of a scheme's declaration that a layer is: the construction, the layout, the
derivation of the samples, the context, or one of the grinds or commitments, by its position
among them. -/
inductive LineTag where
  | construction
  | layout
  | samples
  | context
  | grind (index : Nat)
  | commitment (index : Nat)
deriving DecidableEq, Repr

/-- The part of a line that a key of the line is for: what the prover tells under, what the
verifier tells under, and the line's own stops. -/
inductive LinePart where
  | prover
  | verifier
  | line
deriving DecidableEq, Repr

/-- The number of a line's tag. -/
def LineTag.number : LineTag → Nat
  | .construction => 0
  | .layout => 1
  | .samples => 2
  | .context => 3
  | .grind index => 4 + 2 * index
  | .commitment index => 5 + 2 * index

/-- The number of a part. -/
def LinePart.number : LinePart → Nat
  | .prover => 0
  | .verifier => 1
  | .line => 2

/-- **The key of a part of a line**, from the line's tag: the key of the frame under which the
line puts what it adds (`Frame.line`). Two parts of one line, and the parts of two lines of
different tags, have different keys (`LineTag.key_injective`), so lines whose keys are made
by this function from different tags share none. A line's record does not hold its tag:
that a line's keys are made so is its author's. -/
def LineTag.key (tag : LineTag) (part : LinePart) : Key := ⟨3 * tag.number + part.number⟩

theorem LineTag.number_injective {a b : LineTag} (same : a.number = b.number) : a = b := by
  cases a <;> cases b <;> simp only [LineTag.number] at same <;>
    first
      | rfl
      | (exact absurd same (by omega))
      | (congr 1; omega)

theorem LinePart.number_lt (part : LinePart) : part.number < 3 := by
  cases part <;> decide

theorem LinePart.number_injective {a b : LinePart} (same : a.number = b.number) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd same (by decide))

/-- **The keys of the lines are apart**: one key is one part of one tag. -/
theorem LineTag.key_injective {tag tag' : LineTag} {part part' : LinePart}
    (same : tag.key part = tag'.key part') : tag = tag' ∧ part = part' := by
  have numbers : 3 * tag.number + part.number = 3 * tag'.number + part'.number :=
    congrArg Key.number same
  have := part.number_lt
  have := part'.number_lt
  exact ⟨LineTag.number_injective (by omega), LinePart.number_injective (by omega)⟩

/-- The reasons that a program names. -/
inductive Reason where
  | reject
  | abort
  | exhausted
  | refused
deriving DecidableEq, Repr

/-- How a process stops: with a reason at the occurrence of a guard or of an attempt, or
outside the domain of an operation. An admitted program never stops `undefined`. -/
inductive Stop where
  | declared (why : Reason) (at_ : Occurrence)
  | undefined
deriving DecidableEq, Repr

/-- Whether a stop is the reason `abort`. -/
def Stop.isAbort : Stop → Bool
  | .declared .abort _ => true
  | _ => false

end Zkc.Core
