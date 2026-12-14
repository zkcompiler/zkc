module

public import Quod.Description.Linked

/-!
# The program of a role, restricted to what it reaches

Projection gives each group of roles and the decision a definition whose slots are all the
slots of the description, followed by one slot for each call of a child protocol, and code in
hand fills them all (`ResolvedDescription.program?`). So the verifier's program holds the
prover's private code, though it never calls it: an edit of the prover's private code changes
the verifier and the decision as data, and whatever is said of them by name.

The program of a role is the projected program restricted to what it reaches. A body reaches
the slots that it calls and the packages that it runs a body under, in branches, loops and
searches too. The restriction keeps, at every level of the tree, the slots and packages that
the body reaches, in their order, with their fillers; it renames the positions in the body to
the positions among those kept; and it restricts each kept filler in turn. An interface names
the parameters of interfaces and not slots, so it is not renamed. A position that is not a
slot of the definition stays one that is none: it is renamed past the last slot kept.

So an edit of a slot that a role does not reach leaves that role's program equal as data,
and an edit of what it reaches changes it. A slot is kept by position and not by its signature,
so a filler that is reached twice is kept once.

The law that the restricted program has the meaning of the program that it restricts, for
checked code in hand, is `Demonstrandum.meaning_restrict`.
-/

namespace Quod.Datum

@[expose] public section

/-! ## What a body reaches -/

/-- The positions of the slots and of the packages that code reaches, in the order of the
code; a position may be there twice. -/
structure Reached where
  slots : List Nat
  packages : List Nat

/-- Nothing reached. -/
def Reached.none : Reached := ⟨[], []⟩

/-- What two pieces of code reach together. -/
def Reached.append (first second : Reached) : Reached :=
  ⟨first.slots ++ second.slots, first.packages ++ second.packages⟩

mutual

/-- What a statement reaches: the slot of a call, the package of a body run under one, and
what the code inside a branch, a loop, a search and a run reaches. -/
def Statement.reached : Statement → Reached
  | .call _ slot _ _ => ⟨[slot], []⟩
  | .branch _ _ _ arms => Body.reachedAll arms
  | .loop _ _ _ _ _ _ body => body.reached
  | .search _ _ _ _ _ _ body => body.reached
  | .run _ body package _ _ _ => Reached.append ⟨[], [package]⟩ body.reached
  | .compute .. | .op .. | .exit _ => Reached.none
termination_by structural statement => statement

/-- What a body reaches: what its statements reach. -/
def Body.reached : Body → Reached
  | .mk statements _ => Statement.reachedAll statements
termination_by structural body => body

/-- What statements reach, in order. -/
def Statement.reachedAll : List Statement → Reached
  | [] => Reached.none
  | statement :: rest => Reached.append statement.reached (Statement.reachedAll rest)
termination_by structural statements => statements

/-- What bodies reach, in order. -/
def Body.reachedAll : List Body → Reached
  | [] => Reached.none
  | body :: rest => Reached.append body.reached (Body.reachedAll rest)
termination_by structural bodies => bodies

end

/-- What the bodies of a package's operations reach. -/
def Package.reached (package : Package) : Reached :=
  Body.reachedAll (package.operations.map (·.2))

/-! ## Renaming the positions of slots and packages -/

mutual

/-- A statement with the position of each slot that it calls and of each package that it runs
a body under sent through `slot` and `package`, inside its code too. -/
def Statement.renameCallees (slot package : Nat → Nat) : Statement → Statement
  | .call type index naturals arguments => .call type (slot index) naturals arguments
  | .branch type form subject arms =>
    .branch type form subject (Body.renameCalleesAll slot package arms)
  | .loop type bound state initial over item body =>
    .loop type bound state initial over item (body.renameCallees slot package)
  | .search type bound state initial over result body =>
    .search type bound state initial over result (body.renameCallees slot package)
  | .run type body index naturals arguments state =>
    .run type (body.renameCallees slot package) (package index) naturals arguments state
  | .compute type value => .compute type value
  | .op type key statics arguments => .op type key statics arguments
  | .exit which => .exit which
termination_by structural statement => statement

/-- A body with its statements renamed. -/
def Body.renameCallees (slot package : Nat → Nat) : Body → Body
  | .mk statements result => .mk (Statement.renameCalleesAll slot package statements) result
termination_by structural body => body

/-- Statements renamed, in order. -/
def Statement.renameCalleesAll (slot package : Nat → Nat) : List Statement → List Statement
  | [] => []
  | statement :: rest =>
    statement.renameCallees slot package :: Statement.renameCalleesAll slot package rest
termination_by structural statements => statements

/-- Bodies renamed, in order. -/
def Body.renameCalleesAll (slot package : Nat → Nat) : List Body → List Body
  | [] => []
  | body :: rest => body.renameCallees slot package :: Body.renameCalleesAll slot package rest
termination_by structural bodies => bodies

end

/-! ## What is kept -/

/-- The positions below `count` that are reached, in order and each once. -/
def keptPositions (count : Nat) (reached : List Nat) : List Nat :=
  (List.range count).filter reached.contains

/-- The items at the kept positions, in their order. -/
def pickPositions {α : Type} (kept : List Nat) (items : List α) : List α :=
  kept.filterMap (items[·]?)

/-- The slots of a definition that its body reaches. -/
def Def.keptSlots (code : Def) : List Nat :=
  keptPositions code.slots.length code.body.reached.slots

/-- The packages of a definition that its body reaches. -/
def Def.keptPackages (code : Def) : List Nat :=
  keptPositions code.packages.length code.body.reached.packages

/-- A definition restricted to what its body reaches: the slots and packages kept, and the
body with each position renamed to its position among those kept. -/
def Def.restrict (code : Def) : Def :=
  { code with
    slots := pickPositions code.keptSlots code.slots
    packages := pickPositions code.keptPackages code.packages
    body := code.body.renameCallees (code.keptSlots.idxOf ·) (code.keptPackages.idxOf ·) }

/-- The slots of a package that the bodies of its operations reach. -/
def Package.keptSlots (code : Package) : List Nat :=
  keptPositions code.slots.length code.reached.slots

/-- The packages of a package that the bodies of its operations reach. -/
def Package.keptPackages (code : Package) : List Nat :=
  keptPositions code.packages.length code.reached.packages

/-- A package restricted to what the bodies of its operations reach. -/
def Package.restrict (code : Package) : Package :=
  { code with
    slots := pickPositions code.keptSlots code.slots
    packages := pickPositions code.keptPackages code.packages
    operations := code.operations.map fun entry =>
      (entry.1, entry.2.renameCallees (code.keptSlots.idxOf ·) (code.keptPackages.idxOf ·)) }

mutual

/-- Code in hand restricted to what it reaches, at every level: the definition restricted, and
the fillers that it keeps, each restricted in turn, at their leading naturals. -/
def Resolved.restrict : Resolved → Resolved
  | .mk code naturals families interfaces slots packages =>
    .mk code.restrict naturals families interfaces
      (pickPositions code.keptSlots (restrictAll slots))
      (pickPositions code.keptPackages (restrictPackages packages))

/-- A package in hand restricted to what it reaches, at every level. -/
def ResolvedPackage.restrict : ResolvedPackage → ResolvedPackage
  | .mk code naturals families interfaces slots packages =>
    .mk code.restrict naturals families interfaces
      (pickPositions code.keptSlots (restrictAll slots))
      (pickPositions code.keptPackages (restrictPackages packages))

/-- The fillers of slots, each restricted, at their leading naturals. -/
def restrictAll : List (Resolved × List Size) → List (Resolved × List Size)
  | [] => []
  | (filler, leading) :: rest => (filler.restrict, leading) :: restrictAll rest

/-- The fillers of packages, each restricted, at their leading naturals. -/
def restrictPackages : List (ResolvedPackage × List Size) → List (ResolvedPackage × List Size)
  | [] => []
  | (filler, leading) :: rest => (filler.restrict, leading) :: restrictPackages rest

end

/-- The program of a group of roles or the decision at a request: the program that projection
gives, restricted to what it reaches. -/
def ResolvedDescription.roleProgram? (v : Vocabulary) (request : Request)
    (d : ResolvedDescription) : Option Resolved :=
  (d.program? v request).map Resolved.restrict

/-! ## Laws -/

/-- A role's program is the projected program, restricted. -/
theorem ResolvedDescription.roleProgram_spec {v : Vocabulary} {request : Request}
    {d : ResolvedDescription} {r : Resolved} :
    d.roleProgram? v request = some r ↔
      ∃ full, d.program? v request = some full ∧ r = full.restrict := by
  unfold roleProgram?
  constructor
  · intro found
    obtain ⟨full, projected, restricted⟩ := Option.map_eq_some_iff.mp found
    exact ⟨full, projected, restricted.symm⟩
  · rintro ⟨full, projected, rfl⟩
    rw [projected]
    rfl

/-- The restriction keeps the signature of code in hand: it is read off the definition's
signature, naturals, families and interfaces, which it keeps. -/
theorem Resolved.signature_restrict (code : Resolved) :
    code.restrict.signature = code.signature := by
  cases code
  rfl

/-- The restriction keeps the signature of a package in hand, and so what it provides. -/
theorem ResolvedPackage.signature_restrict (code : ResolvedPackage) :
    code.restrict.signature = code.signature := by
  cases code
  simp only [ResolvedPackage.restrict, ResolvedPackage.signature, Package.restrict,
    Package.signature, List.map_map]
  rfl

end

end Quod.Datum
