module

import QuodSchemes.EqualRatio.Services

/-!
A matching list of names and a well-typed interface do not establish
which code will run. Both of these replacements have the same names as
the approved installation. Neither can be the result at a goal.
-/

namespace QuodSchemesTests.EqualRatio.Substitution

open Demonstrandum Quod.Datum OracleSpec OracleComp QuodSchemes.EqualRatio
open QuodLibrary.Arithmetic (carrier field function)
open QuodLibrary.Hash (challenge Asked)

variable (F : Type) [Field F] [DecidableEq F]

private def indiscriminate : UnitSpec (carrier F) where
  declarations := QuodLibrary.Arithmetic.declarations
  functions :=
    ((interpretation F).functions.1,
     (.total fun _ _ => true :
       FunctionMeaning (carrier F) (function (key% "field.eq") [field, field] .bool)),
     (interpretation F).functions.2.2)

private def otherLibrary : Library vocabulary where
  checked := rfl
  carrier := carrier F
  inhabited := QuodLibrary.Arithmetic.inhabited F
  units := [indiscriminate F, QuodLibrary.Hash.entry (carrier F)]
  readers := ReadersAligned.empty rfl
  formats := typedOnly F
  supplied := rfl

variable [SampleableType F]

private def counterfeit : Assembly vocabulary where
  library := otherLibrary F
  sampling := ⟨(sampling F).primitive⟩
  services := [@QuodLibrary.Hash.oracle vocabulary (otherLibrary F).interpretation rfl cache oracle
    (inferInstance : DecidableEq F) (inferInstance : SampleableType F)]

private def acceptsAll (m : Model vocabulary) : Prop :=
  ∀ g h u v x : m.interpretation.carrier (key% "field"),
    relates m.interpretation linkedRelation []
      [.tuple [.primitive (key% "field") g, .primitive (key% "field") h,
        .primitive (key% "field") u, .primitive (key% "field") v], .primitive (key% "field") x]

example : (counterfeit F).valid = true ∧ (counterfeit F).names = request := ⟨rfl, rfl⟩

private theorem relation_changed : (counterfeit F).model ≠ model F := by
  have accepts : acceptsAll (counterfeit F).model := fun _ _ _ _ _ => rfl
  intro same
  rw [same] at accepts
  have bad := (relates_iff F 0 0 1 1 0).mp (accepts (0 : F) (0 : F) (1 : F) (1 : F) (0 : F))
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

-- Refusal is at the two exported positions, even with the correct request.
example (position : Fin (scheme (Fintype.card F)).goals.length) :
    (assembly F).select request (scheme (Fintype.card F)) position ≠
      some (counterfeit F).model :=
  fun chosen => relation_changed F (Assembly.select_iff.mp chosen).2.2.1

example (position : Fin (scheme (Fintype.card F)).goals.length) :
    (assembly F).select request (scheme (Fintype.card F)) position ≠ some (fresh F) :=
  fun chosen => cache_changed F (Assembly.select_iff.mp chosen).2.2.1

end QuodSchemesTests.EqualRatio.Substitution
