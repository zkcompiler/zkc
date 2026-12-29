module

import QuodSchemes.EqualRatio.Services
import QuodSchemes.EqualRatio.Installation

/-!
A matching list of names and a well-typed interface do not establish
which code will run. Both of these replacements have the same names as
the approved installation. Neither is in the set of models that the registry denotes at the
request.
-/

namespace QuodSchemesTests.EqualRatio.Substitution

open Demonstrandum Quod.Datum OracleSpec OracleComp QuodSchemes.EqualRatio
open QuodLibrary.Arithmetic (carrier field function)
open QuodLibrary.Hash (challenge Asked)

variable (F : Type) [Field F] [DecidableEq F]

/-- The arithmetic unit with a product that is zero at every two elements. -/
private def annihilating : UnitSpec (carrier F) where
  declarations := QuodLibrary.Arithmetic.declarations
  functions :=
    let own := (QuodLibrary.Arithmetic.entry F).functions
    (own.1, own.2.1, own.2.2.1, (.total fun _ _ => (0 : F) :
      FunctionMeaning (carrier F) (function (key% "field.mul") [field, field] field)), own.2.2.2.2)

private def otherLibrary : Library vocabulary where
  checked := rfl
  carrier := carrier F
  inhabited := QuodLibrary.Arithmetic.inhabited F
  units := [annihilating F, QuodLibrary.Hash.entry (carrier F)]
  readers := ReadersAligned.empty rfl
  equal := QuodLibrary.Arithmetic.equal F
  formats := typedOnly F
  supplied := rfl

variable [SampleableType F]

private def counterfeit : Assembly vocabulary where
  library := otherLibrary F
  sampling := ⟨(sampling F).primitive⟩
  services := [@QuodLibrary.Hash.oracle vocabulary (otherLibrary F).interpretation rfl cache oracle
    (inferInstance : DecidableEq F) (inferInstance : SampleableType F)]

/-- Whether the relation at a model reads no witness: a claim related to one witness is related
to every witness. -/
private def ignoresWitness (m : Model vocabulary) : Prop :=
  ∀ g h u v x y : m.interpretation.carrier (key% "field"),
    relates m.interpretation SameRatio.linked []
        [.tuple [.primitive (key% "field") g, .primitive (key% "field") h,
          .primitive (key% "field") u, .primitive (key% "field") v], .primitive (key% "field") x] →
      relates m.interpretation SameRatio.linked []
        [.tuple [.primitive (key% "field") g, .primitive (key% "field") h,
          .primitive (key% "field") u, .primitive (key% "field") v], .primitive (key% "field") y]

example : (counterfeit F).valid = true ∧ (counterfeit F).names = request := ⟨rfl, rfl⟩

private theorem relation_changed : (counterfeit F).model ≠ model F := by
  have ignores : ignoresWitness (counterfeit F).model := fun _ _ _ _ _ _ held => held
  intro same
  rw [same] at ignores
  have related := (relates_iff F 1 1 0 0 0).mpr ⟨by simp, by simp⟩
  have bad := (relates_iff F 1 1 0 0 1).mp
    (ignores (1 : F) (1 : F) (0 : F) (0 : F) (0 : F) (1 : F) related)
  simp at bad

-- A fresh draw on each request also has the correct challenge type.
private def forgetful : Ideal (interpretation F) :=
  ⟨(challengeService F).service,
    (port F).lens.world () ⟨fun _ => liftM ($ᵗ F : ProbComp F)⟩⟩

private def fresh : Model vocabulary := { model F with ideals := [forgetful F] }

example : (fresh F).asked = (model F).asked ∧
    (fresh F).ideals.map (·.service) = (model F).ideals.map (·.service) := ⟨rfl, rfl⟩

private def stateless (m : Model vocabulary) : Prop :=
  Subsingleton (Ideal.together m.ideals).State

private theorem cache_changed : fresh F ≠ model F := by
  have empty : stateless (fresh F) := inferInstanceAs (Subsingleton (Unit × Unit))
  intro same
  rw [same] at empty
  let initial : (Asked F →ₒ F).QueryCache := ⟨fun _ => none⟩
  let filled : (Asked F →ₒ F).QueryCache := ⟨fun _ => some (0 : F)⟩
  have eq : (initial, ()) = (filled, ()) := @Subsingleton.elim _ empty _ _
  have wrong : (none : Option F) = some 0 := congrArg
    (fun state => state.1 ((0, 0, 0, 0), (0, 0))) eq
  contradiction

variable [Fintype F]

-- The registry denotes the assembly's one model at the approved request, so neither model is
-- in the set that a goal is stated over, at either exported position.
example (models : Set (Model vocabulary))
    (found : (assembly F).registry.denotes (.ofNames request) = some models) :
    (counterfeit F).model ∉ models ∧ fresh F ∉ models := by
  obtain rfl := Option.some.inj ((denotes F).symm.trans found)
  exact ⟨relation_changed F, cache_changed F⟩

end QuodSchemesTests.EqualRatio.Substitution
