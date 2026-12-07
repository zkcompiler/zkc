import Zkc.Tests.Core.Deployment.Fixtures
import Zkc.Core.Scheme.AbortsInside
import Zkc.Kernel.Normal

/-!
The meaning of a role conforms to the shape of its protocol, and what follows from decisions
on the shape, at protocols of the tests.

The protocols: an attempt of the role `0` whose body aborts at the number `0`, as a callee
(`retriedCallee`); that callee applied, then a loop (`appliedThenLoop`); the callee applied
with its roles exchanged (`appliedExchanged`); the attempt in an arm of a choice
(`inChoice`); the attempt in a block, before a block with an event (`inBlock`). For every role
the meaning conforms to the shape (`conforms_*`), and for the role that owns the attempt it
begins the attempt once with every abort inside its body (`abortsInside_*`), by
`roleMeaning_abortsInside` with its three decisions on the shape and its decision on the
program's functions evaluated: the meanings stay sealed.

Controls: the decisions refuse an attempt in a loop, an abort after the attempt's end, a role
that does not own the attempt, the caller's role that the exchange takes the attempt from, and
an attempt that two roles own (the decision on the functions has its control in the native
suite, the row `closed.aborting_fn`);
and conformance is not vacuous in either direction: an effect does not conform to the empty
shape, and a process that returns does not conform where the shape has the role's message.
-/

namespace Zkc.Core.Tests.Deployment.Conformance

open Zkc.Core Zkc.Core.Tests.Deployment

set_option maxRecDepth 16000

/-- An attempt of the role `0` whose body asks a coin and aborts at the number `0`
(`key = 230`). -/
def retriedCallee : Definition deployVocab :=
  .protocol ⟨230⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨409⟩ [0] [] (.mk [50] [
        .op ⟨410⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
        .op ⟨414⟩ [20] (.compute [0] (.literal .nat [0])) [],
        .op ⟨415⟩ [21] (.compute [0] (.owned .natEqual [] [])) [50, 20],
        .op ⟨416⟩ [22] (.compute [0] (.owned .boolNot [] [])) [21],
        .guard ⟨417⟩ [0] 22 .abort] [])] [])

/-- The callee applied at its own roles, then a loop of two coins that the role `0` hears
(`key = 231`). -/
def appliedThenLoop : Definition deployVocab :=
  .protocol ⟨231⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨600⟩ [] (.apply ⟨230⟩ [0, 1]) [0, 1],
      .loop ⟨809⟩ [0, 1] (.fixed 2) [] [] (.mk [80] [
        .op ⟨813⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) []] [])] [])

/-- The callee applied with its roles exchanged: the caller's role `1` plays the callee's role
`0` and owns its attempt (`key = 235`). -/
def appliedExchanged : Definition deployVocab :=
  .protocol ⟨235⟩ 2 [⟨dScalar, [1]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [.op ⟨600⟩ [] (.apply ⟨230⟩ [1, 0]) [0, 1]] [])

/-- The attempt in one arm of a choice (`key = 232`). -/
def inChoice : Definition deployVocab :=
  .protocol ⟨232⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .op ⟨508⟩ [30] (.compute [0, 1] (.row .same)) [1, 1],
      .choose ⟨509⟩ [0, 1] 30 []
        (.mk [] [
          .attempt ⟨409⟩ [0] [] (.mk [50] [
            .op ⟨410⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
            .op ⟨414⟩ [20] (.compute [0] (.literal .nat [0])) [],
            .op ⟨415⟩ [21] (.compute [0] (.owned .natEqual [] [])) [50, 20],
            .op ⟨416⟩ [22] (.compute [0] (.owned .boolNot [] [])) [21],
            .guard ⟨417⟩ [0] 22 .abort] [])] [])
        (.mk [] [] [])] [])

/-- The attempt in a block, before a block with a coin that the role `0` hears
(`key = 236`). -/
def inBlock : Definition deployVocab :=
  .protocol ⟨236⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .block ⟨700⟩ 0 [] (.mk [] [
        .attempt ⟨409⟩ [0] [] (.mk [50] [
          .op ⟨410⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
          .op ⟨414⟩ [20] (.compute [0] (.literal .nat [0])) [],
          .op ⟨415⟩ [21] (.compute [0] (.owned .natEqual [] [])) [50, 20],
          .op ⟨416⟩ [22] (.compute [0] (.owned .boolNot [] [])) [21],
          .guard ⟨417⟩ [0] 22 .abort] [])] []),
      .block ⟨700⟩ 1 [] (.mk [] [
        .op ⟨713⟩ [5] (.event (.given (.coin .scalar) 1 [0]) dScalar) []] [])] [])

/-- Control: the attempt in a loop (`key = 233`). -/
def inLoop : Definition deployVocab :=
  .protocol ⟨233⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .loop ⟨809⟩ [0, 1] (.fixed 2) [] [] (.mk [80] [
        .attempt ⟨409⟩ [0] [] (.mk [50] [
          .op ⟨410⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) [],
          .op ⟨414⟩ [20] (.compute [0] (.literal .nat [0])) [],
          .op ⟨415⟩ [21] (.compute [0] (.owned .natEqual [] [])) [50, 20],
          .op ⟨416⟩ [22] (.compute [0] (.owned .boolNot [] [])) [21],
          .guard ⟨417⟩ [0] 22 .abort] [])] [])] [])

/-- Control: an abort after the attempt's end (`key = 234`). -/
def abortAfter : Definition deployVocab :=
  .protocol ⟨234⟩ 2 [⟨dScalar, [0]⟩, ⟨dPoint, [0, 1]⟩] []
    (.mk [0, 1] [
      .attempt ⟨409⟩ [0] [] (.mk [50] [
        .op ⟨410⟩ [2] (.event (.given (.coin .scalar) 0 []) dScalar) []] []),
      .op ⟨414⟩ [20] (.compute [0] (.literal .bool [0])) [],
      .guard ⟨417⟩ [0] 20 .abort] [])

noncomputable section

kernel_ok thenLoopAdmitted : Admitted deployVocab :=
  admit ⟨[retriedCallee, appliedThenLoop]⟩ noAssociation
kernel_ok exchangedAdmitted : Admitted deployVocab :=
  admit ⟨[retriedCallee, appliedExchanged]⟩ noAssociation
kernel_ok inChoiceAdmitted : Admitted deployVocab := admit ⟨[inChoice]⟩ noAssociation
kernel_ok inBlockAdmitted : Admitted deployVocab := admit ⟨[inBlock]⟩ noAssociation
kernel_ok inLoopAdmitted : Admitted deployVocab := admit ⟨[inLoop]⟩ noAssociation
kernel_ok abortAfterAdmitted : Admitted deployVocab := admit ⟨[abortAfter]⟩ noAssociation

/-- The shape of the last protocol of an admitted program. -/
def lastShape (a : Admitted deployVocab) : Shape deployVocab :=
  match a.program.headers.protocols with
  | h :: _ => h.shape
  | [] => .nil

/-! ## Conformance, for every role -/

/-- Through an application, then a loop. -/
theorem conforms_thenLoop (r : Role) (args) :
    Shape.Conforms deployModel NotAbort (lastShape thenLoopAdmitted) r id []
      (fun q => ∃ v, q = .done v)
      (roleMeaning deployModel thenLoopAdmitted.program Member.head r [] args) :=
  roleMeaning_conforms thenLoopAdmitted.program Member.head r [] args NotAbort
    (Defs.fnTable_stopsIn_noAbort _ (by decide +kernel))

/-- Through a choice. -/
theorem conforms_inChoice (r : Role) (args) :
    Shape.Conforms deployModel NotAbort (lastShape inChoiceAdmitted) r id []
      (fun q => ∃ v, q = .done v)
      (roleMeaning deployModel inChoiceAdmitted.program Member.head r [] args) :=
  roleMeaning_conforms inChoiceAdmitted.program Member.head r [] args NotAbort
    (Defs.fnTable_stopsIn_noAbort _ (by decide +kernel))

/-- Through two blocks. -/
theorem conforms_inBlock (r : Role) (args) :
    Shape.Conforms deployModel NotAbort (lastShape inBlockAdmitted) r id []
      (fun q => ∃ v, q = .done v)
      (roleMeaning deployModel inBlockAdmitted.program Member.head r [] args) :=
  roleMeaning_conforms inBlockAdmitted.program Member.head r [] args NotAbort
    (Defs.fnTable_stopsIn_noAbort _ (by decide +kernel))

/-! ## The attempt begins once and every abort is inside its body -/

/-- An attempt reached through an application, before a loop. -/
theorem abortsInside_thenLoop (args) :
    Program.AbortsInside deployModel ⟨[⟨600⟩], ⟨409⟩⟩
      (roleMeaning deployModel thenLoopAdmitted.program Member.head 0 [] args) :=
  roleMeaning_abortsInside thenLoopAdmitted.program Member.head 0 args _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An attempt reached through an application that exchanges the roles: the caller's role `1`
owns it. -/
theorem abortsInside_exchanged (args) :
    Program.AbortsInside deployModel ⟨[⟨600⟩], ⟨409⟩⟩
      (roleMeaning deployModel exchangedAdmitted.program Member.head 1 [] args) :=
  roleMeaning_abortsInside exchangedAdmitted.program Member.head 1 args _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An attempt in an arm of a choice. -/
theorem abortsInside_inChoice (args) :
    Program.AbortsInside deployModel ⟨[], ⟨409⟩⟩
      (roleMeaning deployModel inChoiceAdmitted.program Member.head 0 [] args) :=
  roleMeaning_abortsInside inChoiceAdmitted.program Member.head 0 args _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An attempt in a block, before another block. -/
theorem abortsInside_inBlock (args) :
    Program.AbortsInside deployModel ⟨[], ⟨409⟩⟩
      (roleMeaning deployModel inBlockAdmitted.program Member.head 0 [] args) :=
  roleMeaning_abortsInside inBlockAdmitted.program Member.head 0 args _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Controls: the decisions refuse -/

/-- The attempt in a loop is reached twice. -/
theorem inLoop_not_once : (lastShape inLoopAdmitted).atMostOnce ⟨[], ⟨409⟩⟩ [] = false := by
  decide +kernel

/-- An abort after the attempt's end is outside it. -/
theorem abortAfter_outside :
    (lastShape abortAfterAdmitted).abortsOutsideTarget ⟨[], ⟨409⟩⟩ [] false ≠ [] := by
  decide +kernel

/-- The role `1` does not own the attempt of the callee's role `0` under an application at
the callee's own roles. -/
theorem thenLoop_other_role :
    (lastShape thenLoopAdmitted).ownsAt 1 ⟨[⟨600⟩], ⟨409⟩⟩ [] = false := by
  decide +kernel

/-- Under the application that exchanges the roles, the caller's role `0` does not own it. -/
theorem exchanged_other_role :
    (lastShape exchangedAdmitted).ownsAt 0 ⟨[⟨600⟩], ⟨409⟩⟩ [] = false := by
  decide +kernel

/-- A role does not own alone an attempt that two roles own. No typed protocol has such an
attempt (an attempt of the protocol dialect has one owner), so this is about the decision on a
shape written by hand. -/
theorem shared_attempt_not_owned :
    (Shape.attempt ⟨409⟩ [0, 1] .nil .nil : Shape deployVocab).ownsAt 0 ⟨[], ⟨409⟩⟩ [] = false := by
  decide

/-- Conformance is not vacuous: a process with an effect where the shape has none does not
conform to the empty shape. -/
theorem nil_refuses_an_effect (op : ROp deployModel)
    (k : (RSig deployModel).Reply op → Program deployModel Unit) :
    ¬ Shape.Conforms deployModel NotAbort (.nil : Shape deployVocab) 0 id []
      (fun q => ∃ v, q = .done v) (.call op k) := by
  rw [Shape.Conforms]
  rintro (⟨_, h, _⟩ | ⟨_, h⟩) <;> cases h

/-- And the other way: a process that returns does not conform to a shape in which the role
gives a message. -/
theorem an_effect_refuses_a_return (key : Key) (τ : deployVocab.Ty) (v : Unit) :
    ¬ Shape.Conforms deployModel NotAbort
      (.event key (.flow .message 0 [1]) [τ] τ .nil : Shape deployVocab) 0 id []
      (fun q => ∃ v, q = .done v) (.done v) := by
  rw [Shape.Conforms, ite_eq_left rfl]
  rintro (⟨_, h, _⟩ | ⟨_, _, h, _⟩) <;> cases h

end

end Zkc.Core.Tests.Deployment.Conformance
