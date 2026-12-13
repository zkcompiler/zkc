module

import Demonstrandum.Semantics.JointRun
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import Quod.Store.Programs
import QuodTests.Description.Calls

/-!
# A listener asks the sender

The public output copies the message. Each role keeps its own input. The first
participant in the link is the last role in the description. Use distinct addresses
and repeat a selector to test the ordering of both arguments and results.
-/

namespace DemonstrandumTests.Semantics.JointRun

open Quod.Datum QuodTests.Description.Calls Demonstrandum OracleSpec

section Batch

variable {v : Vocabulary} {store : Store} {entry : Digest} {d : ResolvedDescription}
  {first second joint : Resolved} {left right : List Nat}

-- A client can also inspect the two parts of an individual emission.
example (request : Request) (code : Resolved) :
    Store.Reads v d [request] [code] ↔ d.program? v request = some code := by
  simp only [Store.Reads, and_true, ResolvedDescription.program_spec]

-- Assemble a joint run using only the public batch specification.
example (I : Interpretation v)
    (success : store.programsFor v entry (fun _ =>
      [.live left, .live right, .live (left ++ right)]) = some (d, [first, second, joint]))
    (apart : ∀ i ∈ left, i ∉ right)
    (sizes : List Nat) (count : sizes.length = d.contract.decision.naturals)
    (addresses : List Nat) (layout : addresses.length = d.source.signature.roles.length)
    (distinct : addresses.Nodup) (claim : Val I.carrier) (witnesses : List (Val I.carrier))
    (arity : witnesses.length = d.source.signature.roles.length) : JointRun I := by
  obtain ⟨_, _, valid, selected⟩ := Store.programsFor_iff.mp success
  exact {
    protocol := d, checked := valid, left, right, disjoint := apart
    first, second, joint
    atFirst := (selected.atPosition 0).symm
    atSecond := (selected.atPosition 1).symm
    atJoint := (selected.atPosition 2).symm
    sizes, count, addresses, layout, distinct, claim, witnesses, arity }

end Batch

def model : Interpretation words where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => inferInstance
  formats := DemonstrandumTests.unwritten _
  functions := ()

abbrev Value := Val model.carrier

def protocol : Description := { child true with
  signature := ⟨0, [sender, receiver true], .bool, .bool, message, quiet⟩
  body := .mk [.send 0 .bool 1] [0, 2, 1] }

def root : ResolvedDescription := .mk protocol 0 [] [] [] [] []

def scene (a b : Bool) : JointRun model where
  protocol := root
  checked := by kernel_rfl
  left := [1, 1]
  right := [0]
  disjoint := by decide
  first := (root.program? words (.live [1, 1])).get (by kernel_rfl)
  second := (root.program? words (.live [0])).get (by kernel_rfl)
  joint := (root.program? words (.live [1, 1, 0])).get (by kernel_rfl)
  atFirst := (Option.some_get _).symm
  atSecond := (Option.some_get _).symm
  atJoint := (Option.some_get _).symm
  sizes := []
  count := rfl
  addresses := [21, 8]
  layout := rfl
  distinct := by decide
  claim := .bool false
  witnesses := [.bool a, .bool b]
  arity := rfl

def say (b : Bool) : Operation model := ⟨Core.send, [], [.bool], rfl, (b, ())⟩
def answer (a : Bool) (bits : List Bool) : Value :=
  .tuple [.tuple [.bool a], .bool a, .tuple (bits.map Val.bool)]

theorem apart (a b : Bool) :
    (scene a b).separate =
      (perform (say a) >>= fun _ => pure (answer a [b], answer a [a])) := by
  kernel_rfl

theorem together (a b : Bool) :
    (scene a b).together = (perform (say a) >>= fun _ => pure (answer a [a, b])) := by
  kernel_rfl

theorem scheduled (a b : Bool) :
    Schedule (fun _ _ => False) id (scene a b).Common (scene a b).separate
      (scene a b).together := by
  rw [apart, together]
  apply Schedule.step
  intro _
  apply Schedule.done
  exact ⟨.tuple [.bool a], .bool a, [.bool a, .bool b], rfl, rfl, rfl, rfl⟩

example {m : Type → Type} [Monad m] [LawfulMonad m] (world : QueryImpl (operations model) m)
    (a b : Bool) (read : Option (Value × Value) → m Bool) (fail : Ending → m Bool) :
    Schedule.observe world id (scene a b).separate
      (fun pair => read (JointRun.publicPart pair.1)) fail =
    Schedule.observe world id (scene a b).together
      (fun one => read (JointRun.publicPart one)) fail :=
  ((scene a b).compare_public world (fun _ _ => False.elim) (scheduled a b) read fail).1

-- Even with a different claim, this decision reads the message.
example (claim a : Bool) :
    meaning model ((root.program? words .decide).get (by kernel_rfl)) []
      [.bool claim, .tuple [.bool a]] = pure (.bool a) := by kernel_rfl

end DemonstrandumTests.Semantics.JointRun
