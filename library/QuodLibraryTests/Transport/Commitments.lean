module

import Demonstrandum.Statement.Catalogue.Verifier
import Quod.Datum.Check.Total
import QuodLibrary.Catalogue
import QuodLibraryTests.Support.VectorStage

/-!
# A deployment with two commitments

A deployment over a line that commits to two kinds with two units of the library: to a vector of
naturals, which the stage of the tests asks (`QuodLibraryTests.VectorStage`), with the flat hash,
and to a column of elements of the arithmetic's field with a tree. The kinds are of this module, and
the library has nothing for them. The type of the column is one that another unit of the deployment
supplies.

Each commitment gives one use, in order, at the code that its own unit gives for its kind. The code
of the column is made with the field's type, and without it the tree has no code that serves the
column. The verifier that the deployment makes is checked code that cannot stop, and it asks the
hash of the line and the hashes of both units, each under the key of its use. No deployment over the
same line carries it that leaves one commitment out, gives each kind the unit of the other, or takes
a tree of other digests (`carried_by`).
-/

namespace QuodLibraryTests.Transport.Commitments

open Quod.Datum Demonstrandum QuodLibrary
open QuodLibraryTests.VectorStage (vectorOf hearerAt decisionAt transcriptAt)

/-! ## The deployment -/

/-- The type of the arithmetic's field. -/
def field : TypeDecl := ⟨key% "field", true⟩

/-- A column: four elements of the field, asked at a position. -/
def column : KindDecl where
  key := key% "columns"
  statics := ⟨0, []⟩
  payload := .sequence (.primitive field.key) (.literal 4)
  index := .bounded (.literal 4)
  answer := .primitive field.key
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 4], [.primitive field.key]⟩

/-- The hash that the deployment names for each unit that leaves one open. -/
def hash : List Implementation := [.named key% "sha2-256.mgf1"]

/-- The line with slots of two bytes, a unit of commitments at digests of a number of bytes for the
vector and for the column, and the unit of the field modulo 7. -/
def line : UnitUse := ⟨key% "line", Transport.record.name, [2], hash⟩
def vectorBy (unit : UnitRecord) (width : Nat) : CommitmentUse :=
  ⟨vectorOf 3, unit.name, [width], hash⟩
def columnBy (unit : UnitRecord) (width : Nat) : CommitmentUse :=
  ⟨column, unit.name, [width], hash⟩
def over (commitments : List CommitmentUse) : DeploymentChoices :=
  ⟨0, .line [7] line, commitments, [⟨field.key, Arithmetic.record.name, [7, 1], []⟩]⟩

/-- The deployment: the flat hash for the vector and the tree for the column. -/
def choices : DeploymentChoices := over [vectorBy Flat.record 32, columnBy HashTree.record 32]

/-- What its units declare together beside its kinds. -/
def whole : Vocabulary := ((catalogue.assembly choices 1).get (by decide +kernel)).1

-- Its kinds are those that its commitments hold.
example : whole.kinds = [vectorOf 3, column] := by decide +kernel

/-- The same deployment without the field. -/
def fieldless : DeploymentChoices := { choices with uses := [] }

-- Without the unit that supplies the type of the column it means nothing.
example : (catalogue.assembly fieldless 1).isSome = false := by decide +kernel

/-! ## Its commitments -/

/-- **Each commitment gives its kind, checked by the code of its own unit**, the column's with the
type of the field. -/
theorem uses_eq : (catalogue.uses whole choices 1).map (·.map fun use =>
      (use.kind, some use.code.check)) =
    some [(vectorOf 3, ((Flat.placed 32 key% "vector").commits 0 [] [] (vectorOf 3)).map (·.check)),
      (column, ((HashTree.placed 32 column.key).commits 0 [field] [] column).map (·.check))] := by
  decide +kernel

-- With no type the tree has a code for the column, and it does not serve the kind.
example : [[], [field]].map (fun types =>
    ((HashTree.placed 32 column.key).commits 0 types [] column).map (·.serves whole column)) =
      [some false, some true] := by decide +kernel

example {uses : List Use} (found : catalogue.uses whole choices 1 = some uses) :
    uses.map (·.kind) = [vectorOf 3, column] :=
  Catalogue.kinds_of_uses found

/-! ## Its verifier -/

/-- A program of the stage under a header that declares its kind and nothing else. -/
def underKind : Resolved → Resolved
  | .mk code naturals families interfaces slots packages =>
    .mk { code with vocabulary := ⟨[], [], [], [vectorOf 3]⟩ } naturals families interfaces slots
      packages

/-- The hearer and the decision of the stage, which asks the vector twice. -/
def programs : Programs :=
  ⟨0, Core.unit, transcriptAt 3, Core.unit, underKind (hearerAt 3), underKind (decisionAt 3 2)⟩

/-- The verifier that the deployment makes of them. -/
def made : Resolved := (catalogue.verifier choices 1 programs).get (by decide +kernel)

theorem made_checked : made.checked whole = true ∧ made.stopFree = true := by decide +kernel

-- It asks the hash of the line and the hashes of both units.
example : made.signature.interface.keys = [(Transport.hash 2 1).key,
    (Flat.payloadHash key% "vector" 32).key, (HashTree.leafHash column.key 32).key,
    (HashTree.nodeHash column.key 32).key] := by decide +kernel

/-- The deployment carries it. -/
theorem carried : catalogue.carries choices 1 made = true :=
  Catalogue.carries_iff.mpr ⟨programs, (Option.some_get _).symm⟩

/-- **A deployment over the same line that carries it has the same purpose and format, and checks
its commitments by the same programs.** -/
theorem carried_by {other : DeploymentChoices} {purpose : List UInt8}
    (over : other.carrier = .line purpose line) (carries : catalogue.carries other 1 made = true) :
    purpose = [7] ∧ other.format = 0 ∧ catalogue.checks other 1 = catalogue.checks choices 1 :=
  Catalogue.carries_told over rfl carries carried

/-- What the checks of the deployment with some commitments take and ask, and what they declare. -/
def headers (commitments : List CommitmentUse) : Option (List (Signature × Vocabulary)) :=
  (catalogue.checks (over commitments) 1).map
    (·.map fun check => (check.signature, check.source.vocabulary))

/-- One of the two left out, the units exchanged, and a tree of other digests. -/
def others : List (List CommitmentUse) :=
  [[vectorBy Flat.record 32], [columnBy HashTree.record 32],
    [vectorBy HashTree.record 32, columnBy Flat.record 32],
    [vectorBy Flat.record 32, columnBy HashTree.record 16]]

-- Each of them has checks that take, ask or declare something else. The tree of other digests is
-- told by its declarations alone: a check takes the digests as they are said, whose type has a key
-- and not the count of their bytes.
theorem apart : ∀ commitments ∈ others, headers commitments ≠ headers choices.commitments := by
  decide +kernel

example : (catalogue.checks (over [vectorBy Flat.record 32, columnBy HashTree.record 16]) 1).map
      (·.map (·.signature)) =
    (catalogue.checks choices 1).map (·.map (·.signature)) := by decide +kernel

example {commitments : List CommitmentUse} (among : commitments ∈ others) :
    catalogue.carries (over commitments) 1 made = false :=
  Bool.eq_false_iff.mpr fun carries => apart commitments among <| by
    rw [headers, (carried_by rfl carries).2.2]
    rfl

end QuodLibraryTests.Transport.Commitments
