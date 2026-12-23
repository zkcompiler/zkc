module

public import QuodLibraryTests.Transport.Opening.Typed
public import QuodLibraryTests.Transport.Opening.Stage
public import QuodLibraryTests.Transport.Opening.SourceStage
public import QuodLibraryTests.HashTree.Shares
public import DemonstrandumTests.Support.KernelRfl

/-! The verifier of the stage written for one use of the kind. At a use, `receive` hears a
commitment, draws a position below three and hears two occurrences, and gives them as the view
(`view`); `finish` checks both occurrences at the commitment and the position by the code's check
(`verifyCode`); and `verify` is the line's verifier with these programs, whose meaning is that of
the verifier in hand that `lineInstance` gives (`same`). The uses `tree` and `clear` are those of
`Run` (`tree_use`, `clear_use`), the programs are checked code at each (`tree_receive`,
`tree_finish`, `tree_checked`, `clear_receive`, `clear_finish`, `clear_checked`), and `receive`
performs only the coin and `receive` (`only`). At every submission, `ok` holds exactly where a
witness is related to the claim by `relation` (`related`), and the relation gives false at the
vector of zeros (`other_witness`). The
schemes `usingTree` and `usingClear` choose the tree and the payload in the clear at the kind
(`chosen`, `withTree`, `withClear`), with soundness at `treeError` and at zero. -/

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

/-! ## A one-stage scheme for each specialized verifier -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.VectorStage (vectorAt)

/-- The relation: of the empty tuple and a vector of three, whether the vector is 5, 9, 4. -/
def relation : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt 3], .bool, ⟨[], []⟩⟩
        body := .mk [
          .compute .nat (.natural (.literal 5)),
          .compute .nat (.natural (.literal 9)),
          .compute .nat (.natural (.literal 4)),
          .compute (vectorAt 3) (.sequence [2,1,0]),
          .compute .bool (.function Core.dataEq.key ⟨[], [vectorAt 3]⟩ [4,0])] 0 }
    0 [] [] [] []

/-- What the verifier is given: the bytes of a tag, a claim of the stage and the bytes of a
proof. -/
abbrev Submitted := ElAll J.carrier [.bytes, claim, .bytes]

/-- At every submission, `ok` holds of the tagged claim read from it exactly where a witness is
related to its claim by `relation`. -/
theorem related (submitted : Submitted) :
    ok (read submitted).1 ↔ ∃ w : El J.carrier witness, relates J relation []
      [encode J.carrier claim submitted.2.1, encode J.carrier witness w] := by
  refine ⟨fun _ => ⟨known, ?_⟩, fun _ => trivial⟩
  unfold relates
  kernel_rfl

/-- The relation gives false at the claim and the vector of zeros. -/
theorem other_witness :
    meaning J relation [] [stated, encode J.carrier witness (show Vector from fun _ => 0)] =
      pure (.bool false) := by kernel_rfl

/-- The deployment over the line at the purpose 7, the format 0, the width 1 and the capacity 1,
with a provider and a hash chosen for the kind. -/
def chosen (provider hash : Key) : Deployment :=
  ⟨.line [7] ⟨0,1,1⟩, [⟨Tag, provider, hash⟩]⟩

/-- The deployment with the provider `tree` and the hash `chargeTree`. -/
def withTree := chosen (key% "tree") chargeTree
/-- The deployment with the provider `clear` and the hash `none`. -/
def withClear := chosen (key% "clear") (key% "none")

/-- The constant error `n`: the ratio of `n` to one. -/
def constant (n : Nat) : Quod.Datum.Error := .ratio (.literal n) (.literal 1)

/-- The error at the tree: `paid * (3 * paid + noted) / 256`, where `paid` is the count of
`chargeTree` plus 6 and `noted` is the count of `chargeLine` times 3, plus 2. -/
def treeError : Quod.Datum.Error :=
  let paid := Quod.Datum.Error.add (.count chargeTree) (constant 6)
  let noted := Quod.Datum.Error.add (.mul (.count chargeLine) (constant 3)) (constant 2)
  .mul (.mul paid (.add (.mul (constant 3) paid) noted)) (.ratio (.literal 1) (.literal 256))

/-- The checked scheme of the one stage `SourceStage.linked`, the relation `relation`, a deployment
and no naturals, with the goal of soundness at an error, with no construction and no reduction. -/
def scheme (d : Deployment) (error : Quod.Datum.Error) : CheckedScheme :=
  ⟨[SourceStage.linked], relation, d, [], [⟨Property.soundness, none, [], error⟩]⟩

/-- The scheme at `withTree` and `treeError`. -/
abbrev usingTree := scheme withTree treeError
/-- The scheme at `withClear` and the error zero. -/
abbrev usingClear := scheme withClear (constant 0)

end QuodLibraryTests.Commitment.Premises.Finite

end
