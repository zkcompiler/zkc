module

public import QuodLibraryTests.Transport.Opening.Scheme
public import QuodLibraryTests.HashTree.Shares
public import DemonstrandumTests.Support.KernelRfl

/-! The verifier of the stage written for one use of the kind. At a use, `receive` hears a
commitment, draws a position below three and hears two occurrences, and gives them as the view
(`view`); `finish` checks both occurrences at the commitment and the position by the code's check
(`verifyCode`); and `verify` is the line's verifier with these programs, whose meaning is that of
the verifier in hand that `lineInstance` gives (`same`). The uses `tree` and `clear` are those of
`Run` (`tree_use`, `clear_use`), the programs are checked code at each (`tree_receive`,
`tree_finish`, `tree_checked`, `clear_receive`, `clear_finish`, `clear_checked`), and `receive`
performs only the coin and `receive` (`only`). -/

@[expose] public section

/-! ## A checked specialization for a single sent vector and two occurrences -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (lineVerifier lineInstance linePackage naturalsCode)

/-- The type of a position: a natural below three. -/
abbrev position : Ty := .bounded (.literal 3)

/-- The view at a use: a commitment, a position and two occurrences. -/
def view (u : Use) : Ty := .tuple [u.code.com, position, u.occurrence, u.occurrence]

/-- The hearing at a use: of the empty tuple, it receives a commitment, draws a position, receives
two occurrences and gives the view of them. -/
def receive (u : Use) : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], view u, ⟨[Core.coin.key, Core.receive.key], []⟩⟩
        body := .mk [
          .op u.code.com Core.receive.key ⟨[], [u.code.com]⟩ [],
          .op position Core.coin.key ⟨[], [position]⟩ [],
          .op u.occurrence Core.receive.key ⟨[], [u.occurrence]⟩ [],
          .op u.occurrence Core.receive.key ⟨[], [u.occurrence]⟩ [],
          .compute (view u) (.tuple [3,2,1,0])] 0 } 0 [] [] [] []

/-- The code of the decision at a use and a view `heard`: with the empty tuple as the setup, it
calls the slot 0 at the setup, the commitment, the position and the answer and the evidence of each
occurrence, and gives the setup where both calls give true and rejects otherwise. -/
def verifyCode (u : Use) {V : Type} (heard : V) : Binders.Code V :=
  .compute Core.unit (.tuple []) fun setup =>
  .compute u.code.com (.project heard 0) fun c =>
  .compute position (.project heard 1) fun p =>
  .compute u.occurrence (.project heard 2) fun a =>
  .compute u.kind.answer (.project a 0) fun x =>
  .compute u.code.evidence (.project a 1) fun e =>
  .call .bool 0 [] [setup, c, p, x, e] fun first =>
  .compute u.occurrence (.project heard 3) fun b =>
  .compute u.kind.answer (.project b 0) fun y =>
  .compute u.code.evidence (.project b 1) fun f =>
  .call .bool 0 [] [setup, c, p, y, f] fun second =>
  .compute .bool (.function Core.boolAnd.key ⟨[], []⟩ [first,second]) fun both =>
  .branch Core.unit both (rejected Core.unit) (.ret setup) .ret

/-- The decision at a use: of the empty tuple and a view, `verifyCode` at the view, with the code's
check in its one slot. -/
def finish (u : Use) : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := [u.code.checkSlot u.kind]
        packages := []
        signature := ⟨0, [Core.unit, view u], Core.unit, u.code.check.signature.interface⟩
        body := (verifyCode u (V := Nat) 1).body 2 } 0 [] [] [(u.code.check, [])] []

/-- The keys of what the code's check at a use may ask. -/
def asks (u : Use) := u.code.check.signature.interface.keys

/-- The line's verifier at the root of `Run`, the profile 0, the width 1 and the capacity 1, its
interface bound to local operations, with `receive`, `finish` and the code of the naturals in its
slots and the line's package; at no naturals, the families of the empty tuple, the view and the
empty tuple, and the keys `asks`. -/
def verify (u : Use) : Resolved :=
  .mk { (lineVerifier Run.root 0 1 1) with interfaces := [.localOnly] }
    0 [Core.unit, view u, Core.unit] [asks u]
    [(receive u, []), (finish u, []), (.mk (naturalsCode 0 1 1 0) 0 [] [] [] [], [])]
    [(.mk (linePackage 1 1) 0 [] [] [] [], [])]

/-- The verifier in hand that `lineInstance` gives at the root of `Run`, the profile 0, the width 1
and the capacity 1, with the hearing `receive` and the decision `finish`, at no naturals, the
families of the empty tuple, the view and the empty tuple, and the keys `asks`. -/
def lineForm (u : Use) :=
  lineInstance Run.root 0 1 1 (receive u) (finish u) 0 [Core.unit, view u, Core.unit] (asks u)

/-- The meaning of `verify` at a use is the meaning of the verifier in hand that `lineInstance`
gives. -/
theorem same (u : Use) : meaning J (verify u) = meaning J (lineForm u) := by kernel_rfl

/-- The use of the tree's code at the stage's kind, at the profile 0, the width 1 and the layout
`Tree.sizes`. -/
def tree : Use := ⟨Run.kind, HashTree.code Run.kind.key 0 1 [] Run.kind Tree.sizes⟩
/-- The use of the payload in the clear at the stage's kind. -/
def clear : Use := ⟨Run.kind, Clear.code [] [] Run.kind⟩

/-- The uses of the tree in `Run` are `tree`. -/
theorem tree_use : Run.uses = [tree] := rfl
/-- The uses of the payload in the clear in `Run` are `clear`. -/
theorem clear_use : Run.clear = [clear] := rfl

/-- The hearing at `tree` is checked code at the vocabulary of the stage, read only by a
statement. -/
theorem tree_receive : (receive tree).checked (jointAt 3) true = true := by decide +kernel
/-- The hearing at `clear` is checked code at the vocabulary of the stage, read only by a
statement. -/
theorem clear_receive : (receive clear).checked (jointAt 3) true = true := by decide +kernel
/-- The decision at `tree` is checked code at the vocabulary of the stage, read only by a
statement. -/
theorem tree_finish : (finish tree).checked (jointAt 3) true = true := by decide +kernel
/-- The decision at `clear` is checked code at the vocabulary of the stage, read only by a
statement. -/
theorem clear_finish : (finish clear).checked (jointAt 3) true = true := by decide +kernel
/-- The verifier at `tree` is checked code at the vocabulary of the stage, read only by a
statement. -/
theorem tree_checked : (verify tree).checked (jointAt 3) true = true := by decide +kernel
/-- The verifier at `clear` is checked code at the vocabulary of the stage, read only by a
statement. -/
theorem clear_checked : (verify clear).checked (jointAt 3) true = true := by decide +kernel

/-- Where the hearing at a use is checked code read only by a statement, its meaning at any claim
performs only the coin and `receive`. -/
theorem only {u : Use} (checked : (receive u).checked (jointAt 3) true = true)
    (s : Val J.carrier) :
    Effects.Only [Core.coin.key, Core.receive.key] (meaning J (receive u) [] [s]) :=
  Effects.of_checked J true (receive u) checked [] [s]

end QuodLibraryTests.Commitment.Premises.Finite

end
