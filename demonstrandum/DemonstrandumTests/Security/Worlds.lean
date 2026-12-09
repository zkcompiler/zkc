module

import Demonstrandum.Security.Spec.World

/-! Worlds over the signature of an interface. -/

namespace DemonstrandumTests.Security.Worlds

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-- A closed computation of a type with no value does not exist. -/
theorem probComp_of_empty {α : Type} (empty : α → False) (computation : ProbComp α) : False := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact empty value
  | query_bind _ _ step => exact step 0

/-- An operation whose reply is a natural below its static parameter. -/
def challenge : OperationDecl := ⟨.declared ⟨"challenge"⟩, ⟨1, []⟩, [], .bounded (.parameter 0)⟩

/-- PROBE: with the static parameter zero the reply has no value. Does the node meet its
declaration, so that a world of the interface cannot exist? -/
theorem no_world (I : Interpretation) (world : World I (within [challenge])) : False :=
  probComp_of_empty (fun result => (result.1 : Fin 0).elim0)
    ((world.handler ⟨⟨challenge, ⟨[0], []⟩, ()⟩,
      ⟨List.mem_singleton.mpr rfl, ⟨rfl, rfl, fun
        | _, _, declared, _, _ => by simp [challenge] at declared⟩⟩⟩).run world.initial)

end DemonstrandumTests.Security.Worlds
