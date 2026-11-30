module


@[expose] public section

/-!
Identity: keys, roles, labels, occurrences, sites, places, reasons.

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

/-- The site of an occurrence. -/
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
