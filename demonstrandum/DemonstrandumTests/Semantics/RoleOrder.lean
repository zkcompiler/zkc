module

import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Schedule
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Spec.Eval
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import Quod.Description.Check

/-!
A checked description broadcasts one bit. The roles perform their own tests through
two slots. Role two goes first in the description. In a deployment of separate roles,
role one can stop before role two rejects: with a stateless handler and agreement on every
acceptance, the two runs still end differently, one with no verdict and one with a rejection.
-/

namespace DemonstrandumTests.Semantics.RoleOrder

open Demonstrandum Quod.Datum OracleSpec OracleComp

def words : Vocabulary := ⟨[], [], [], []⟩
def unit : Ty := .tuple []

def testBit (which : Exit) : Def where
  vocabulary := words
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], unit, ⟨[], []⟩⟩
  body := .mk [.branch unit .boolean 0 [ending which unit, .mk [.compute unit (.tuple [])] 0]] 0

def player : Role := ⟨false, .bool, unit, ⟨[], []⟩, [Core.send.key], []⟩
def judge : Role := ⟨true, unit, unit, ⟨[], []⟩, [], []⟩

def protocol : Description where
  vocabulary := words
  families := []
  interfaces := []
  slots := [(testBit .reject).signature, (testBit .stop).signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [player, judge, judge]
    claim := unit
    output := unit
    transcript := .tuple [.bool]
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .send 0 .bool 2,
    .own 2 (.call unit 0 [] [0]),
    .own 1 (.call unit 1 [] [1]),
    .shared (.compute unit (.tuple []))] [0, 0, 0, 0]

def policy (which : Exit) : Resolved := .mk (testBit which) 0 [] [] [] []

def buildFor (d : Description) (group : Option (List Nat)) : Option Resolved := do
  let code ← (match group with
    | none => decision d
    | some roles => project d roles).toOption
  return .mk code 0 [] [] [(policy .reject, []), (policy .stop, [])] []

def build := buildFor protocol

def views : List (Option (List Nat)) :=
  [none, some [], some [0], some [1], some [2], some [0, 1], some [0, 2], some [1, 2],
    some [0, 1, 2]]

-- Check even the groupings omitted by the description check.
def admitted (d : Description) : Bool :=
  passed d.check && d.publicCoin && views.all (fun group =>
    (buildFor d group).any fun code => code.checked words && code.linked words)

theorem checked : admitted protocol := by decide +kernel

def model : Interpretation words where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => inferInstance
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  functions := ()

abbrev Value := Val model.carrier
def nothing : Value := .tuple []

def play (b : Bool) : Process model Value :=
  meaning model ((build (some [0])).get (by decide +kernel)) [0, 1, 2] [nothing, .bool b]

def first : Process model Value :=
  meaning model ((build (some [1])).get (by decide +kernel)) [0, 1, 2] [nothing, nothing]

def second : Process model Value :=
  meaning model ((build (some [2])).get (by decide +kernel)) [0, 1, 2] [nothing, nothing]

def both : Process model Value :=
  meaning model ((build (some [1, 2])).get (by decide +kernel)) [0, 1, 2] [nothing, nothing, nothing]

def result (b : Bool) (n : Nat) : Value :=
  .tuple [.tuple [.bool b], nothing, .tuple (List.replicate n nothing)]

-- The common decision sees the transcript. The private tests belong to the roles.
example (b : Bool) : meaning model ((build none).get (by decide +kernel)) [] [nothing, .tuple [.bool b]] =
    pure nothing := by kernel_rfl

abbrev Handler := QueryImpl (operations model) Id

example : Nonempty Handler :=
  ⟨⟨fun op => Classical.choice (nonempty_of_hasValue model op.reply op.hasReply)⟩⟩

variable (world : Handler)

def observe {α : Type} (job : Process model α) : Except Ending α :=
  (simulateQ (withExits world) job).run

def apart (b : Bool) := observe world (run [0] (play b) [([1], first), ([2], second)])
def together (b : Bool) := observe world (run [0] (play b) [([1, 2], both)])

theorem exits :
    apart world false = .error .stop ∧ together world false = .error .reject := by
  constructor <;> kernel_rfl

-- Even allowing every exchange cannot justify the same exit labels here.
example (allowed : Operation model → Operation model → Prop) :
    ¬ Schedule allowed id (fun _ _ => True)
      (run [0] (play false) [([1], first), ([2], second)])
      (run [0] (play false) [([1, 2], both)]) := by
  intro steps
  let answers : Handler :=
    ⟨fun op => Classical.choice (nonempty_of_hasValue model op.reply op.hasReply)⟩
  have same := Schedule.observe_eq (γ := Bool) answers (fun _ _ _ => by rfl) steps
    (fun _ => true) (fun _ => true)
    (fun e => verdict (.error e : Except Ending Unit) != some false)
    (fun _ _ _ => rfl)
  have impossible : true = false :=
    Eq.trans (by kernel_rfl) (same.trans (by kernel_rfl))
  -- Not `contradiction`, which reduces every hypothesis, the programs in `same` among them.
  exact Bool.noConfusion impossible

theorem success :
    apart world true = .ok (result true 1, [result true 1, result true 1]) ∧
    together world true = .ok (result true 1, [result true 2]) := by
  constructor <;> kernel_rfl

-- The order of the sides matters even at a fixed partition.
example : observe world (run [0] (play false) [([2], second), ([1], first)]) =
    .error .reject := by kernel_rfl

-- Run all three roles in a single program, in the order of the description.
example : observe world (meaning model ((build (some [0, 1, 2])).get (by decide +kernel)) [0, 1, 2]
    [nothing, .bool false, nothing, nothing]) = .error .reject := by kernel_rfl

theorem agreement (b : Bool) :
    accepts (apart world b) = accepts (together world b) := by
  cases b
  · rw [(exits world).1, (exits world).2]
    rfl
  · rw [(success world).1, (success world).2]
    rfl

-- The two runs agree on acceptance and differ in their verdicts: apart there is none, together
-- there is a rejection.
example : verdict (apart world false) = none ∧ verdict (together world false) = some false := by
  rw [(exits world).1, (exits world).2]
  exact ⟨rfl, rfl⟩

/-! ## Which information determines the combined verdict?

Exchanging the two local tests leaves every single-role program, the decision
and the signature unchanged. Even inspecting the entire code of those projections
cannot recover the order in which the combined program attempts the tests. -/

def stopFirst : Description :=
  { protocol with
    body := .mk [
      .send 0 .bool 2,
      .own 1 (.call unit 1 [] [0]),
      .own 2 (.call unit 0 [] [1]),
      .shared (.compute unit (.tuple []))] [0, 0, 0, 0] }

theorem stopFirstChecked : admitted stopFirst := by decide +kernel

def separate (d : Description) : DescriptionSignature × List (Option Resolved) :=
  (d.signature, [none, some [0], some [1], some [2]].map (buildFor d))

theorem samePrograms : separate protocol = separate stopFirst := by kernel_rfl

def joint (program : Resolved) :=
  observe world (meaning model program [0, 1, 2] [nothing, .bool false, nothing, nothing])

theorem noRecovery :
    ¬ ∃ combine : DescriptionSignature × List (Option Resolved) → Option Bool,
      ∀ d, admitted d → d.signature = protocol.signature → ∀ program,
        buildFor d (some [0, 1, 2]) = some program →
        combine (separate d) = verdict (joint world program) := by
  rintro ⟨combine, agrees⟩
  have rejects : combine (separate protocol) = some false :=
    (agrees protocol checked rfl ((build (some [0, 1, 2])).get (by decide +kernel))
      (by kernel_rfl)).trans (by kernel_rfl)
  have stops : combine (separate stopFirst) = none :=
    (agrees stopFirst stopFirstChecked rfl
      ((buildFor stopFirst (some [0, 1, 2])).get (by decide +kernel)) (by kernel_rfl)).trans
      (by kernel_rfl)
  rw [samePrograms, stops] at rejects
  contradiction

end DemonstrandumTests.Semantics.RoleOrder
