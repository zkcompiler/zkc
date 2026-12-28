module

public import Quod.Datum.Least
public import Quod.Description.Linked

/-!
# The program of a role, restricted to what it reaches

Projection gives each group of roles and the decision a definition whose slots are all the
slots of the description, followed by one slot for each call of a child protocol, and code in
hand fills them all (`ResolvedDescription.program?`). Its header declares whatever the description's
does. So the verifier's program holds the prover's private code and the functions that only this
code calls, though it reaches neither: an edit of the prover's private code changes the verifier
and the decision as data, and whatever is said of them by name.

The program of a role is the projected program restricted to what it reaches. A body reaches
the slots that it calls and the packages that it runs a body under, in branches, loops and
searches too. The restriction keeps, at every level of the tree, the slots and packages that
the body reaches, in their order, with their fillers; it renames the positions in the body to
the positions among those kept; it restricts each kept filler in turn; and of the vocabulary in
each header it keeps the declarations that the item then mentions, and no other (`Def.least`). An
interface names the parameters of interfaces and not slots, so it is not renamed. A position that is
not a slot of the definition stays one that is none: it is renamed past the last slot kept.

So an edit of a slot that a role does not reach leaves that role's program equal as data, and an
edit of what it reaches changes it. A function that only the private code of another role calls is
declared in the header of the description and not in the role's program. A slot is kept by position
and not by its signature, so a filler that is reached twice is kept once.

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

/-- A definition restricted to what its body reaches: the slots and packages kept, the body with
each position renamed to its position among those kept, and in the header what these and the
signature mention. -/
def Def.restrict (code : Def) : Def :=
  Def.least { code with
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
  Package.least { code with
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

/-- Restriction keeps the signature of code in hand. -/
theorem Resolved.restrict_signature : (code : Resolved) →
    code.restrict.signature = code.signature
  | .mk .. => rfl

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

/-- A vocabulary decides whether projection gives a program of a role, and nothing of the program:
two vocabularies at which it gives one give the same. -/
theorem ResolvedDescription.roleProgram_unique {v w : Vocabulary} {request : Request}
    {d : ResolvedDescription} {one other : Resolved} (here : d.roleProgram? v request = some one)
    (there : d.roleProgram? w request = some other) : one = other := by
  obtain ⟨_, first, rfl⟩ := roleProgram_spec.mp here
  obtain ⟨_, second, rfl⟩ := roleProgram_spec.mp there
  rw [Except.ok.inj ((program_spec.mp first).1.symm.trans (program_spec.mp second).1)]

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
    Package.least, Package.signature, List.map_map]
  rfl

/-! ## The restriction makes no handle where the code makes none -/

mutual

/-- Renaming the callees of a statement keeps whether it makes a handle. -/
theorem Statement.makesNoHandle_renameCallees (slot package : Nat → Nat) :
    (statement : Statement) →
      (statement.renameCallees slot package).makesNoHandle = statement.makesNoHandle
  | .call .. | .compute .. | .op .. | .exit _ => rfl
  | .branch _ _ _ arms => by
    rw [Statement.renameCallees, Statement.makesNoHandle, Statement.makesNoHandle,
      Body.makesNoHandleAll_renameCalleesAll slot package arms]
  | .loop _ _ _ _ _ _ body | .search _ _ _ _ _ _ body | .run _ body .. => by
    rw [Statement.renameCallees, Statement.makesNoHandle, Statement.makesNoHandle,
      Body.makesNoHandle_renameCallees slot package body]
termination_by structural statement => statement

/-- Renaming the callees of a body keeps whether it makes a handle. -/
theorem Body.makesNoHandle_renameCallees (slot package : Nat → Nat) :
    (body : Body) → (body.renameCallees slot package).makesNoHandle = body.makesNoHandle
  | .mk statements _ => by
    rw [Body.renameCallees, Body.makesNoHandle, Body.makesNoHandle,
      Statement.makesNoHandleAll_renameCalleesAll slot package statements]
termination_by structural body => body

theorem Statement.makesNoHandleAll_renameCalleesAll (slot package : Nat → Nat) :
    (statements : List Statement) →
      Statement.makesNoHandleAll (Statement.renameCalleesAll slot package statements) =
        Statement.makesNoHandleAll statements
  | [] => rfl
  | statement :: rest => by
    rw [Statement.renameCalleesAll, Statement.makesNoHandleAll, Statement.makesNoHandleAll,
      Statement.makesNoHandle_renameCallees slot package statement,
      Statement.makesNoHandleAll_renameCalleesAll slot package rest]
termination_by structural statements => statements

theorem Body.makesNoHandleAll_renameCalleesAll (slot package : Nat → Nat) :
    (bodies : List Body) →
      Body.makesNoHandleAll (Body.renameCalleesAll slot package bodies) =
        Body.makesNoHandleAll bodies
  | [] => rfl
  | body :: rest => by
    rw [Body.renameCalleesAll, Body.makesNoHandleAll, Body.makesNoHandleAll,
      Body.makesNoHandle_renameCallees slot package body,
      Body.makesNoHandleAll_renameCalleesAll slot package rest]
termination_by structural bodies => bodies

end

/-- A package restricted makes a handle where the package does. -/
theorem Package.makesNoHandle_restrict (code : Package) :
    code.restrict.makesNoHandle = code.makesNoHandle := by
  simp only [Package.makesNoHandle, Package.restrict, Package.least, List.all_map,
    Function.comp_def, Body.makesNoHandle_renameCallees]

/-- An item at a kept position is an item of the list. -/
theorem mem_of_mem_pickPositions {α : Type} {kept : List Nat} {items : List α} {item : α}
    (member : item ∈ pickPositions kept items) : item ∈ items := by
  simp only [pickPositions, List.mem_filterMap] at member
  obtain ⟨_, _, found⟩ := member
  exact List.mem_of_getElem? found

mutual

/-- **Code in hand restricted makes no handle where the code makes none**: the restriction
renames positions, keeps fillers and restricts them, and writes no expression. -/
theorem Resolved.makesNoHandle_restrict :
    (code : Resolved) → code.makesNoHandle = true → code.restrict.makesNoHandle = true
  | .mk code _ _ _ slots packages, plain => by
    simp only [Resolved.makesNoHandle, Bool.and_eq_true] at plain
    obtain ⟨⟨body, slotsPlain⟩, packagesPlain⟩ := plain
    simp only [Resolved.restrict, Resolved.makesNoHandle, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Def.restrict]
      exact (Body.makesNoHandle_renameCallees _ _ _).trans body
    · exact fillersMakeNoHandle_iff.mpr fun _ member =>
        fillersMakeNoHandle_iff.mp (fillersMakeNoHandle_restrictAll slots slotsPlain) _
          (mem_of_mem_pickPositions member)
    · exact packagesMakeNoHandle_iff.mpr fun _ member =>
        packagesMakeNoHandle_iff.mp (packagesMakeNoHandle_restrictPackages packages packagesPlain)
          _ (mem_of_mem_pickPositions member)
termination_by structural code => code

/-- A package in hand restricted makes no handle where the package makes none. -/
theorem ResolvedPackage.makesNoHandle_restrict :
    (code : ResolvedPackage) → code.makesNoHandle = true → code.restrict.makesNoHandle = true
  | .mk code _ _ _ slots packages, plain => by
    simp only [ResolvedPackage.makesNoHandle, Bool.and_eq_true] at plain
    obtain ⟨⟨operations, slotsPlain⟩, packagesPlain⟩ := plain
    simp only [ResolvedPackage.restrict, ResolvedPackage.makesNoHandle, Bool.and_eq_true]
    refine ⟨⟨(Package.makesNoHandle_restrict code).trans operations, ?_⟩, ?_⟩
    · exact fillersMakeNoHandle_iff.mpr fun _ member =>
        fillersMakeNoHandle_iff.mp (fillersMakeNoHandle_restrictAll slots slotsPlain) _
          (mem_of_mem_pickPositions member)
    · exact packagesMakeNoHandle_iff.mpr fun _ member =>
        packagesMakeNoHandle_iff.mp (packagesMakeNoHandle_restrictPackages packages packagesPlain)
          _ (mem_of_mem_pickPositions member)
termination_by structural code => code

theorem fillersMakeNoHandle_restrictAll : (fillers : List (Resolved × List Size)) →
    fillersMakeNoHandle fillers = true → fillersMakeNoHandle (restrictAll fillers) = true
  | [], _ => rfl
  | (filler, _) :: rest, plain => by
    simp only [fillersMakeNoHandle, Bool.and_eq_true] at plain
    simp only [restrictAll, fillersMakeNoHandle, Bool.and_eq_true]
    exact ⟨filler.makesNoHandle_restrict plain.1, fillersMakeNoHandle_restrictAll rest plain.2⟩
termination_by structural fillers => fillers

theorem packagesMakeNoHandle_restrictPackages : (fillers : List (ResolvedPackage × List Size)) →
    packagesMakeNoHandle fillers = true →
      packagesMakeNoHandle (restrictPackages fillers) = true
  | [], _ => rfl
  | (filler, _) :: rest, plain => by
    simp only [packagesMakeNoHandle, Bool.and_eq_true] at plain
    simp only [restrictPackages, packagesMakeNoHandle, Bool.and_eq_true]
    exact ⟨filler.makesNoHandle_restrict plain.1,
      packagesMakeNoHandle_restrictPackages rest plain.2⟩
termination_by structural fillers => fillers

end

end

end Quod.Datum
