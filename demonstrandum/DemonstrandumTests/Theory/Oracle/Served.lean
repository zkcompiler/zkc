module

public import Demonstrandum.Theory.Oracle.Served
import DemonstrandumTests.Support.KernelRfl

/-!
The interaction at the labels that a deployment serves, on two labels, `true` served and `false`
not.

An interaction that hears one handle at the served label and rejects a handle at the other
serves only the served label (`oneHandle_servesOnly`), and keeps serving only it through a bind
and a reading, so restricting it loses nothing: its
hearing is the restricted one read back (`NamedInteraction.served_hearing`). The control: an
interaction that hears a handle at either label does not serve only the served label, and its
restriction is not itself: a handle at the other label, which it hears, is a rejection read
back. The decision of the restriction refuses a query at the label that is not served, and asks
a query at the served label of the handle there.
-/

namespace DemonstrandumTests.Theory.Oracle.Served

open Demonstrandum OracleSpec OracleComp

/-- The label `true` is served, and `false` is not. -/
abbrev serves : Bool → Prop := fun label => label = true

/-- What is heard: a unit, or a handle at a label and a name. -/
abbrev Message := Heard Unit Bool (Name Bool)

/-- A hearing that hears one handle at the served label, and rejects a plain value and a handle
at the other label. -/
def oneHandle : Hearing Message Unit (fun _ => Unit) Nat :=
  .hear fun
    | .oracle true name => .done name
    | _ => .reject

/-- A hearing that hears one handle at either label. -/
def anyHandle : Hearing Message Unit (fun _ => Unit) Nat :=
  .hear fun
    | .oracle _ name => .done name
    | .plain _ => .reject

/-- The first hearing serves only the served label. -/
theorem oneHandle_servesOnly : oneHandle.ServesOnly serves := by
  intro message
  refine ⟨fun ⟨label, name, heard, unserved⟩ => ?_, ?_⟩
  · subst heard
    cases label
    · rfl
    · exact absurd rfl unserved
  · rcases message with _ | ⟨_ | _, _⟩ <;> trivial

/-- The second does not: it hears a handle at the label that is not served. -/
theorem anyHandle_not_servesOnly : ¬ anyHandle.ServesOnly serves := fun only =>
  nomatch (only (.oracle false 0)).1 ⟨false, 0, rfl, Bool.false_ne_true⟩

-- A hearing that rejects a set of messages, and then another that does, rejects it; so does
-- a reading of other values that reads a message of the set from a value of another set.
example : (oneHandle.bind fun name => if name = 0 then oneHandle else .reject).ServesOnly
    serves :=
  Hearing.refuses_bind (fun name => by split <;> first | exact oneHandle_servesOnly | trivial)
    oneHandle_servesOnly
example : (oneHandle.reading fun (handled : Option Nat) =>
    handled.map (Heard.oracle false)).Refuses fun handled => handled.isSome :=
  Hearing.refuses_reading (fun _ _ _ found => by
    rw [Option.map_eq_some_iff] at found
    obtain ⟨name, _, rfl⟩ := found
    exact ⟨false, name, rfl, Bool.false_ne_true⟩) oneHandle_servesOnly

/-- An interaction at names with a hearing, whose decision asks the handle of the name zero at
a label and accepts. -/
def asking (hearing : Hearing Message Unit (fun _ => Unit) Nat) (label : Bool) :
    NamedInteraction Unit Bool Unit (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) Unit Nat
      Unit where
  hearing := fun _ => hearing
  decision := fun _ _ =>
    OptionT.lift (liftM ((Queries Bool (Name Bool) (fun _ => Unit) (fun _ => Unit)).query
      ⟨label, 0, ()⟩))

-- Restricting the first loses nothing.
example : (((asking oneHandle true).served serves).hearing ()).reading (Heard.toServed serves) =
    (asking oneHandle true).hearing () :=
  (asking oneHandle true).served_hearing serves () oneHandle_servesOnly

-- Restricting the second does: a handle at the label that is not served, which it hears, is a
-- rejection read back.
example : ((asking anyHandle true).hearing ()).advance [.heard (.oracle false 0)] =
    some (.done 0) := rfl
example : ((((asking anyHandle true).served serves).hearing ()).reading
    (Heard.toServed (Handle := Name Bool) serves)).advance [.heard (.oracle false 0)] =
    some .reject := by kernel_rfl

/-- The handle of the payload `()` at the served label, with no salt. -/
abbrev servedHandles : Handles (Served serves) (Salted (fun _ => Unit) fun _ => Unit) :=
  [⟨⟨true, rfl⟩, ((), ())⟩]

-- The decision of the restriction asks a query at the served label of the handle there, and
-- refuses a query at the label that is not served, whatever the handles.
example : (((asking oneHandle true).served serves).ideal (fun _ => Unit)
    (fun _ _ _ => ())).accepts () (0, servedHandles) () := rfl
example : ¬ (((asking oneHandle false).served serves).ideal (fun _ => Unit)
    (fun _ _ _ => ())).accepts () (0, servedHandles) () := by
  intro accepted
  nomatch accepted

end DemonstrandumTests.Theory.Oracle.Served
