module

import Demonstrandum.Bridge.World.Units
import DemonstrandumTests.Support.Catalogue
import DemonstrandumTests.Support.Unwritten

/-! The law of a unit's function in a library: a library of one unit with one function applies it
through its interpretation as the unit's meaning calls it, at every argument. The shadowing that
the law reads past: a key that a unit's list holds twice is found at its first entry, and two
units that declare one key give no meaning, so no library holds them. The control: a key of the
core is answered by the core, so the law is stated at a key of no core function.

The law of units that stand together: beside the unit of the function stands one that is written
over it, and the two own what they declare together. With another result of that function, or under
the name of the first, they do neither. Its control: units that stand together own no vocabulary
with one declaration more.

The units of a deployment that has a meaning stand together. The control is of the other way: units
that stand together, of which one has a service that is not found, give no meaning. A deployment with
a commitment means a vocabulary with the kind that the commitment holds, and it means nothing where
the function that reads the kind gives another type. -/

namespace DemonstrandumTests.Bridge.World.Units

open Demonstrandum Quod.Datum

/-- The negation of a Boolean. -/
def flip : FunctionDecl := ⟨key% "units.flip", ⟨0, []⟩, [.bool], .bool, false, false⟩

def vocabulary : Vocabulary := ⟨[], [flip], [], []⟩

def declarations : UnitData := ⟨⟨key% "units", 1⟩, vocabulary, vocabulary⟩

def carrier : Carriers := fun _ => Unit

def negation : FunctionMeaning carrier flip := .total fun _ (bit, ()) => !bit

def entry : UnitSpec carrier where
  declarations := declarations
  functions := (negation, ())

def library : Library vocabulary where
  checked := rfl
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  units := [entry]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

theorem valid : Ownership.valid vocabulary library.declarations = true := by decide +kernel

-- The law: through the interpretation, the function is the unit's meaning, at every argument.
theorem applies (arguments : List (Val carrier)) :
    library.interpretation.apply flip.key ⟨[], []⟩ arguments =
      negation.call ⟨[], []⟩ arguments :=
  library.apply_of_valid valid (List.mem_singleton_self _) (key := flip.key)
    (found := ⟨flip, negation⟩) rfl (by decide) _ _

example (bit : Bool) :
    library.interpretation.apply flip.key ⟨[], []⟩ [.bool bit] = .ok (.bool !bit) :=
  (applies _).trans rfl

-- A key that a unit's list holds twice is found at its first entry.
example : FunctionMeanings.find (carrier := carrier) [flip, flip]
    (negation, (.total fun _ (bit, ()) => bit : FunctionMeaning carrier flip), ()) flip.key =
      some ⟨flip, negation⟩ := rfl

-- Two units that declare one key give it no meaning.
example : FunctionMeanings.ofUnits [entry.meanings, entry.meanings] [flip] = none := rfl

-- The control: a key of the core is a key of a core function, which the core answers first.
example : Core.formatRead.key ∈ typedCore.map (·.key) := by decide

/-! ## Units that stand together -/

/-- The unit of the function, and one under a name that declares nothing and is written over the
function with a result. -/
def pair (name : Key) (result : Ty) : List UnitData :=
  [declarations, ⟨⟨name, 1⟩, ⟨[], [{ flip with result }], [], []⟩, ⟨[], [], [], []⟩⟩]

/-- Whether they own the vocabulary that they declare together, which has the function alone. -/
def owns (name : Key) (result : Ty) : Bool := Ownership.valid vocabulary (pair name result)

example (name : Key) (result : Ty) : owns name result = UnitData.together [] (pair name result) :=
  Ownership.valid_vocabulary [] (pair name result)
example : owns key% "other" .bool = true := by decide +kernel
example : owns key% "other" .nat = false := by decide +kernel
example : owns key% "units" .bool = false := by decide +kernel

example : UnitData.together [] [declarations] = true ∧
    Ownership.valid ⟨[], [flip, { flip with key := key% "units.keep" }], [], []⟩ [declarations] =
      false := by decide +kernel

/-! ## A deployment that has a meaning -/

/-- A deployment that uses a unit which declares nothing, under each of some keys. -/
def used (keys : List Key) : DeploymentChoices :=
  ⟨0, .transcript, [], keys.map fun key => ⟨key, Support.Catalogue.nothing.name, [], []⟩⟩

/-- Whether the units that closing finds at the uses under some keys stand together; none where it
finds no unit of one. -/
def stands (keys : List Key) : Option Bool :=
  ((used keys).found Support.Catalogue.right.records 1).map (UnitData.together [] <| ·.map (·.2))

/-- Whether that deployment has a meaning. -/
def means (keys : List Key) : Bool := (Support.Catalogue.right.assembly (used keys) 1).isSome

-- With one use it has a meaning, so its units stand together.
theorem one_means : means [key% "one"] = true := by decide +kernel
example : stands [key% "one"] = some true := by
  obtain ⟨⟨_, _⟩, given⟩ := Option.isSome_iff_exists.mp one_means
  have finds : (used [key% "one"]).found Support.Catalogue.right.records 1 =
    some [(Support.Catalogue.record, Support.Catalogue.nothing)] := rfl
  rw [stands, finds]
  exact congrArg some (Catalogue.together_of_assembly given finds)
-- With two uses they do not, since the unit declares under one name at both, and the deployment has
-- no meaning.
example : stands [key% "one", key% "two"] = some false ∧
    means [key% "one", key% "two"] = false := by decide +kernel

/-- Four naturals, read at a position. -/
def row : KindDecl :=
  ⟨key% "row", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
    Core.sequenceItem.key, ⟨[.literal 4], [.nat]⟩⟩

/-- The kinds of what a deployment means that commits to a kind with the unit that declares
nothing. -/
def committing (kind : KindDecl) : Option (List KindDecl) :=
  (Support.Catalogue.right.assembly
    ⟨0, .transcript, [⟨kind, Support.Catalogue.nothing.name, [], []⟩], []⟩ 1).map (·.1.kinds)

example : committing row = some [row] ∧ committing { row with answer := .bytes } = none := by
  decide +kernel

/-- The unit with a service that is found in no vocabulary. -/
def unserved : CatalogueUnit where
  record := Support.Catalogue.record
  meaning _ _ := some { Support.Catalogue.supplied with services := fun _ => none }
  lawful := by
    rintro _ _ _ ⟨⟩
    exact {
      declared := rfl
      counted := by rintro _ _ _ ⟨⟩
      provided := by rintro _ _ _ ⟨⟩
      apart := by rintro _ _ _ ⟨⟩ }

-- What that unit declares stands together by itself, and a deployment that uses it has no meaning.
example : UnitData.together [] [Support.Catalogue.nothing] = true ∧
    (Catalogue.assembly [unserved] (used [key% "one"]) 1).isSome = false := by decide +kernel

end DemonstrandumTests.Bridge.World.Units
