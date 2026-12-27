module

public import Lean.Elab.Command
public import Lean.Elab.Term
public meta import Lean.Elab.Command
public meta import Lean.Elab.Term
public meta import Lean.Meta.WHNF
public meta import Lean.OriginalConstKind
public meta import Lean.Util.CollectAxioms
public meta import DemonstrandumTests.Support.RestsOn
public import Demonstrandum.Statement.Published

/-!
# The theorems that are published

A theorem is published where its statement is `Demonstrandum.Sound` or `Demonstrandum.Complete`,
under no premise and for no variable. `#published_theorems` reports those of the modules under a
root, whatever their names are, and `published_theorems%` is the list of them for a program. Both
ask the environment after a build and read no source.

One that a reader could not take as it stands is refused, with the reason: it is at another
catalogue than the one that is given, a digest in it is no numeral of 32 bytes that shows its
value, its name has a character that is no visible one of ASCII, which the line of a release cannot
carry, or it rests on an axiom that is not one of the three of the library, the mark of a hole among
them.

What is declared under the root, has one of the two forms in its type and is no theorem of it is
refused as well: a statement with a premise or with two forms in it, one that names a form through a
definition or a structure, whichever library has that, and what is no theorem. So is what is stated
over a definition whose body is not seen here, whatever else it says, since that body may name a
form.

**What is not seen.** A theorem that names neither form, over bodies that are all seen here, is
neither listed nor refused: one about an instance in hand (`Quod.Datum.Instance.Sound`,
`Quod.Datum.Instance.Complete`), which a scheme proves before it publishes, and one that writes out
what a form says. Nor is what a module keeps to itself, such as a private theorem, which no other
module can name. So the list says which theorems are published, and not that no other theorem speaks
of their instances.
-/

open Lean Elab

namespace DemonstrandumTests.Support

public meta section

/-- A published theorem: its name, the digest of the instance that it is about, and the digest of
the prover where it is about one, which is where it says completeness. -/
structure Published where
  name : String
  whole : Nat
  prover : Option Nat
  deriving Lean.ToExpr

/-- A number of 32 bytes as it is written: `0x` and 64 digits. -/
def shownDigest (number : Nat) : String :=
  let short := String.ofList (Nat.toDigits 16 number)
  "0x".pushn '0' (64 - short.length) ++ short

/-- The line of a theorem: its form, its name and the digests that it names. -/
def Published.line (stated : Published) : String :=
  match stated.prover with
  | none => s!"sound {stated.name} {shownDigest stated.whole}"
  | some prover => s!"complete {stated.name} {shownDigest stated.whole} {shownDigest prover}"

/-- The number that a digest in a statement shows, where it is a numeral and that is its value. A
numeral of more than 32 bytes has another one: the remainder. -/
def shownNumber (digest : Expr) : MetaM (Option Nat) := do
  let some shown := digest.nat? | return none
  let value ← (Meta.evalNat (← Meta.whnfD (← Meta.mkAppM ``Fin.val #[digest]))).run
  return if value = some shown then some shown else none

/-! ## What a statement says by what it names -/

/-- The names by which a declaration says something to those that name it: those in its type and in
the body of a definition, and the constructors of an inductive type. A theorem says nothing to them,
since what names it has a proof there. There is no answer where the body is not seen here, of a
definition that its module does not publish and of an opaque one. -/
def saysBy (environment : Environment) (info : ConstantInfo) : Option (Array Name) :=
  match info with
  | .defnInfo definition => some (info.type.getUsedConstants ++ definition.value.getUsedConstants)
  | .inductInfo type => some (info.type.getUsedConstants ++ type.ctors)
  | .ctorInfo _ | .recInfo _ => some info.type.getUsedConstants
  | _ => if wasOriginallyTheorem environment info.name then some #[] else none

/-- What some statements are over: what they name, and what that names in turn by `saysBy`. The
declarations of the packages that this one requires say nothing here, since they can name nothing of
it. -/
structure Over where
  /-- For each declaration, those that name it by `saysBy`. -/
  namedBy : Std.HashMap Name (Array Name)
  /-- The declarations of which no body is seen here. -/
  unseen : Array Name

/-- What the statements are over that name the given declarations. -/
def over (environment : Environment) (names : Array Name) : Over := Id.run do
  let mut namedBy : Std.HashMap Name (Array Name) := {}
  let mut unseen : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  let mut pending := names.toList
  repeat
    let name :: rest := pending | break
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if let some index := environment.getModuleIdxFor? name then
      if packages.any (·.isPrefixOf environment.header.moduleNames[index.toNat]!) then continue
    let some info := environment.find? name | continue
    match saysBy environment info with
    | none => unseen := unseen.push name
    | some names =>
      for one in names do namedBy := namedBy.insert one ((namedBy.getD one #[]).push name)
      pending := names.toList ++ pending
  return { namedBy, unseen }

/-- Some declarations with all that say something by one of them, or by one that does. -/
def Over.through (found : Over) (names : Array Name) : Std.HashSet Name := Id.run do
  let mut reached : Std.HashSet Name := .ofArray names
  let mut pending := names.toList
  repeat
    let name :: rest := pending | break
    pending := rest
    for other in found.namedBy.getD name #[] do
      unless reached.contains other do
        reached := reached.insert other
        pending := other :: pending
  return reached

/-! ## The list -/

/-- The published theorems of the modules under a root at a catalogue, in the order of the letters
of their names, where they rest on no axiom but the given ones. All that are refused are refused at
once. -/
def publishedUnder (root catalogue : Name)
    (axioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]) :
    MetaM (List Published) := do
  let environment ← getEnv
  let mut declared : Array ConstantInfo := #[]
  for module in environment.header.moduleNames, data in environment.header.moduleData do
    unless root.isPrefixOf module do continue
    declared := declared ++ data.constNames.filterMap environment.find?
  if declared.isEmpty then throwError "no declaration in a module under {root}"
  let below := over environment (declared.flatMap (·.type.getUsedConstants))
  let forms := below.through #[``Demonstrandum.Sound, ``Demonstrandum.Complete]
  let hidden := below.through below.unseen
  let mut found : Array Published := #[]
  let mut wrong : Array MessageData := #[]
  for info in declared do
    let name := info.name
    let named := info.type.getUsedConstants
    if named.any hidden.contains then
      wrong := wrong.push m!"{name} is stated over {(over environment named).unseen}, of which no \
        body is seen here"
    let some form := named.find? forms.contains | continue
    let statement := info.type.consumeMData
    let complete := statement.isAppOf ``Demonstrandum.Complete
    -- A theorem of another module is in the environment with no proof, as an axiom is.
    unless wasOriginallyTheorem environment name &&
        (complete || statement.isAppOf ``Demonstrandum.Sound) do
      wrong := wrong.push m!"{name} says a published form through {form} and is no theorem of it"
      continue
    unless name.toString.all fun char => '!' ≤ char && char ≤ '~' do
      wrong := wrong.push m!"{name} has a character in its name that is no visible one of ASCII"
    let given := statement.getAppArgs
    unless given[0]!.isConstOf catalogue do
      wrong := wrong.push m!"{name} is stated at the catalogue {given[0]!}"
    for used in ← collectAxioms name do
      unless axioms.contains used do
        wrong := wrong.push m!"{name} rests on the axiom {used}"
    let digests := if complete then #[given[1]!, given[2]!] else #[given[1]!]
    let mut numbers : Array Nat := #[]
    for digest in digests do
      match ← shownNumber digest with
      | some number => numbers := numbers.push number
      | none => wrong := wrong.push m!"{name} has a digest that is no numeral of 32 bytes"
    if let some whole := numbers[0]? then
      found := found.push ⟨name.toString, whole, numbers[1]?⟩
  unless wrong.isEmpty do
    let lines ← wrong.mapM fun line => return (← addMessageContextFull line, ← line.toString)
    throwError MessageData.joinSep ((lines.qsort (·.2 < ·.2)).map (·.1)).toList "\n"
  return (found.qsort (·.name < ·.name)).toList

/-- The published theorems of the modules under a root at a catalogue (`List Published`). -/
elab "published_theorems% " root:ident " at " catalogue:ident : term => do
  let catalogue ← realizeGlobalConstNoOverloadWithInfo catalogue
  return toExpr (← publishedUnder root.getId catalogue)

/-- The digest of the instance in the statement of a published theorem, as a numeral, with a number
added to it. -/
def digestOf (stated : Ident) (more : Nat) : TermElabM Expr := do
  let name ← realizeGlobalConstNoOverloadWithInfo stated
  let statement := (← getConstInfo name).type.consumeMData
  unless statement.isAppOf ``Demonstrandum.Sound || statement.isAppOf ``Demonstrandum.Complete do
    throwError m!"{name} is no published theorem"
  let digest := statement.getAppArgs[1]!
  let some shown := digest.nat? | throwError m!"{name} names no digest by a numeral"
  Meta.mkNumeral (← Meta.inferType digest) (shown + more)

/-- The digest of the instance in the statement of a published theorem, as a numeral. So a test of
another statement about that instance has no digest to be written again. -/
elab "digest_of% " stated:ident : term => digestOf stated 0

/-- The same with a number added to the numeral. -/
elab "digest_of% " stated:ident " + " more:num : term => digestOf stated more.getNat

/-- Reports the published theorems of the modules under a root at a catalogue, one after another in
the order of their names, each by its form, its name and the digests that it names. -/
elab "#published_theorems " root:ident " at " catalogue:ident : command => do
  let found ← Command.liftTermElabM do
    let catalogue ← realizeGlobalConstNoOverloadWithInfo catalogue
    publishedUnder root.getId catalogue
  logInfo (MessageData.joinSep (found.map fun stated => m!"{stated.line}") "\n")

/-- The names of the published theorems of the modules under a root at a catalogue, all of them. A
root under which nothing is published is refused: so a command that asks something of each of them
asks it of one at least. -/
def publishedNames (root catalogue : Ident) : TermElabM (Array Name) := do
  let found ← publishedUnder root.getId (← realizeGlobalConstNoOverloadWithInfo catalogue)
  if found.isEmpty then throwError "nothing is published under {root.getId}"
  return (found.map (·.name.toName)).toArray

/-- Asks of the published theorems of the modules under a root at a catalogue, all of them, what
`#shares_only` asks of the theorems that it is given: what they share with what a declaration is
made of stands under the declarations that are given first. -/
elab "#published_share_only " shared:ident* " with " maker:ident " in " root:ident " at "
    catalogue:ident : command => Command.liftTermElabM do
  let names ← publishedNames root catalogue
  sharesOnly (← shared.mapM (realizeGlobalConstNoOverloadWithInfo ·))
    (← realizeGlobalConstNoOverloadWithInfo maker) names

/-- Reports the places of code under the published theorems of the modules under a root at a
catalogue, all of them (`placesOfCode`). -/
elab "#published_places_of_code " root:ident " at " catalogue:ident : command =>
  Command.liftTermElabM do logInfo m!"{← placesOfCode (← publishedNames root catalogue)}"

end

end DemonstrandumTests.Support
