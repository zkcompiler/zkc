module

import Demonstrandum.Semantics.JointRun
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten

/-!
# Two calls of one child

The parent calls the child for role one and then role zero. In the separate
run role zero asks first. Comparing the private results in formal order therefore
requires an exchange, even though each child comparison alone needs none.
-/

namespace DemonstrandumTests.Semantics.Schedule

open Quod.Datum Demonstrandum OracleSpec OracleComp

def tick : OperationDecl := ⟨.declared key% "toggle", ⟨0, []⟩, [], .bool⟩
def words : Vocabulary := ⟨[], [], [tick], []⟩
def model : Interpretation words where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => inferInstance
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  functions := ()

def quiet : Interface := ⟨[], []⟩
def worker : Role := ⟨false, Core.unit, .bool, ⟨[tick.key], []⟩, [], []⟩
def child : Description where
  vocabulary := words
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := ⟨0, [worker], Core.unit, Core.unit, Core.unit, quiet⟩
  body := .mk [.perform 0 .bool tick.key ⟨[], []⟩ []] [2, 0]

def parent : Description := { child with
  protocols := [child.signature]
  signature := ⟨0, [worker, worker], Core.unit, Core.unit, .tuple [Core.unit, Core.unit], quiet⟩
  body := .mk [
    .invoke 0 [] [1] 2 [0] Core.unit [.bool] Core.unit,
    .invoke 0 [] [0] 1 [4] Core.unit [.bool] Core.unit] [1, 0, 3] }

def root : ResolvedDescription := .mk parent 0 [] [] [] [] [(.mk child 0 [] [] [] [] [], [])]

abbrev Value := Val model.carrier
def empty : Value := .tuple []
def ask : Operation model := ⟨tick, [], [], rfl, ()⟩
def result (bs : List Bool) : Value :=
  .tuple [.tuple [empty, empty], empty, .tuple (bs.map Val.bool)]

def scene : JointRun model where
  protocol := root
  checked := by kernel_rfl
  left := [0]
  right := [1]
  disjoint := by decide
  first := (root.program? words (.live [0])).get (by kernel_rfl)
  second := (root.program? words (.live [1])).get (by kernel_rfl)
  joint := (root.program? words (.live [0, 1])).get (by kernel_rfl)
  atFirst := (Option.some_get _).symm
  atSecond := (Option.some_get _).symm
  atJoint := (Option.some_get _).symm
  sizes := []
  count := rfl
  addresses := [0, 1]
  layout := rfl
  distinct := by decide
  claim := empty
  witnesses := [empty, empty]
  arity := rfl

theorem apart :
    scene.separate = (perform ask >>= fun x =>
      perform ask >>= fun y => pure (result [x], result [y])) := by kernel_rfl

theorem joined :
    scene.together = (perform ask >>= fun y =>
      perform ask >>= fun x => pure (result [x, y])) := by kernel_rfl

def swaps (a b : Operation model) : Prop := a = ask ∧ b = ask

theorem scheduled : Schedule swaps id scene.Common scene.separate scene.together := by
  rw [apart, joined]
  refine .before (.exchange ask ask ⟨rfl, rfl⟩
    (fun x y => pure (result [x], result [y]))) ?_
  apply Schedule.step
  intro y
  apply Schedule.step
  intro x
  apply Schedule.done
  exact ⟨.tuple [empty, empty], empty, [.bool x, .bool y], rfl, rfl, rfl, rfl⟩

-- Repeating the same request in a stateless deterministic world is harmless.
example (world : QueryImpl (operations model) Id) :
    ∀ a b, swaps a b → Schedule.Commutes world a b := by
  rintro _ _ ⟨rfl, rfl⟩
  rfl

-- The final state is the same after both orders. The answers change owners.
noncomputable def toggle : QueryImpl (operations model) (StateT Bool Id) :=
  ⟨fun op s =>
    let answer := if same : op.reply = .bool then cast (congrArg (El model.carrier) same.symm) s
      else Classical.choice (nonempty_of_hasValue model op.reply op.hasReply)
    (answer, !s)⟩

example : ¬ Schedule.Commutes toggle ask ask := by
  intro h
  have bad := congrFun h false
  change ((false, true), false) = ((true, false), false) at bad
  contradiction

noncomputable def observed {α : Type} (p : Process model α) (s : Bool) :=
  ((simulateQ (withExits toggle) p).run.run s : Except Ending α × Bool)

example (s : Bool) :
    observed scene.separate s = (.ok (result [s], result [!s]), s) ∧
    observed scene.together s = (.ok (result [!s, s]), s) := by
  rw [apart, joined]
  cases s <;> constructor <;> kernel_rfl

end DemonstrandumTests.Semantics.Schedule
