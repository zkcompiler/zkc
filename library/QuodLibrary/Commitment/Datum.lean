module

public import Quod.Datum.Commitment

/-!
# The two packages that keep the commitments of a deployment

One package serves every kind of a deployment on each side: the verifier's (`checkingPackage`) at
the list of its uses (`Use`), and the prover's (`committingPackage`) at these uses with what a
prover runs of each (`CommittingUse`). Each holds, for every handle, the value of its use's kind:
the verifier's package holds the commitment heard, and the prover's the payload and what is kept of
it. At a query the verifier's package hears one occurrence, the answer and its evidence, calls the
check of the use's commitment on it and on the commitment held, and answers only where it holds
(`Use.queryCode`); the prover's commits to a payload, says the commitment
(`CommittingUse.sendCode`), and at a query says the answer and its evidence
(`CommittingUse.answerCode`). Slot `i` of the verifier's package is the check of use `i`; slots
`2 i` and `2 i + 1` of the prover's are the commit and the present of use `i`. The one parameter of
each is the setups of the uses (`setupsType`). No body has a statement for a handle or an opening,
and no number of handles or openings is written anywhere.

SKELETON: real.
-/

namespace QuodLibrary.Commitment

open Quod.Datum

@[expose] public section

/-- The interface that asks nothing. -/
def noKeys : Interface := ⟨[], []⟩

/-- **The one parameter of each package**: the setup values of the uses, in the order of the uses.
They arrive with the claim, and the wrapper hands them on (`setupsSlot`). -/
def setupsType (uses : List Use) : Ty := .tuple (uses.map (·.code.setup))

/-! ## The verifier's package -/

/-- The commitment heard through the line is what is held. In scope: the state. -/
def _root_.Quod.Datum.Use.receiveCode (use : Use) {V : Type} (state : V) : Binders.Code V :=
  .op use.code.com Core.receive.key ⟨[], [use.code.com]⟩ [] fun com =>
  .compute (.tuple [Core.unit, use.code.com]) (.tuple [state, com]) .ret

/-- **A query, at the query**: the occurrence heard through the line, checked against the commitment
held, and only then answered. `place` is the use's place in the list. In scope: the setups, the
state, the commitment held, the index. -/
def _root_.Quod.Datum.Use.queryCode (use : Use) (place : Nat) {V : Type}
    (setups state com index : V) :
    Binders.Code V :=
  .op use.occurrence Core.receive.key ⟨[], [use.occurrence]⟩ [] fun said =>
  .compute use.kind.answer (.project said 0) fun answer =>
  .compute use.code.evidence (.project said 1) fun evidence =>
  .compute use.code.setup (.project setups place) fun setup =>
  .call .bool place (KindDecl.sizes use.kind) [setup, com, index, answer, evidence] fun holds =>
  .branch (.tuple [Core.unit, use.kind.answer]) holds
    (rejected (.tuple [Core.unit, use.kind.answer]))
    (.compute (.tuple [Core.unit, use.kind.answer]) (.tuple [state, answer]) .ret) .ret

/-- What the checks ask. -/
def checksAsk (uses : List Use) : List OperationKey :=
  uses.flatMap (·.code.check.signature.interface.keys)

/-- **The package that hears and checks.** Slot `i` is the check of use `i`. -/
def checkingPackage (vocabulary : Vocabulary) (uses : List Use) : Package where
  vocabulary
  families := []
  interfaces := []
  slots := uses.map fun use => use.code.checkSlot use.kind
  packages := []
  naturals := 0
  parameters := [setupsType uses]
  state := Core.unit
  uses := ⟨Core.receive.key :: checksAsk uses, []⟩
  operations := uses.zipIdx.flatMap fun (use, place) =>
    [(.ofKind use.kind.key .receive, (use.receiveCode (V := Nat) 1).body 2),
      (.ofKind use.kind.key .query, (use.queryCode place (V := Nat) 0 1 2 3).body 4)]
  holds := uses.map fun use => (use.kind.key, use.code.com)

/-! ## The prover's package -/

/-- A payload committed, its commitment said. In scope: the setups, the state, the payload. -/
def _root_.Quod.Datum.CommittingUse.sendCode (use : CommittingUse) (place : Nat) {V : Type}
    (setups state payload : V) : Binders.Code V :=
  .compute use.code.setup (.project setups place) fun setup =>
  .call (.tuple [use.code.com, use.committing.kept]) (2 * place) (KindDecl.sizes use.kind)
    [setup, payload] fun made =>
  .compute use.code.com (.project made 0) fun com =>
  .compute use.committing.kept (.project made 1) fun kept =>
  .op Core.unit Core.send.key ⟨[], [use.code.com]⟩ [com] fun _ =>
  .compute use.kept (.tuple [payload, kept]) fun held =>
  .compute (.tuple [Core.unit, use.kept]) (.tuple [state, held]) .ret

/-- **A query answered by the kind's own read, the answer and its evidence said.** In scope: the
setups, the state, what is held, the index. -/
def _root_.Quod.Datum.CommittingUse.answerCode (use : CommittingUse) (place : Nat) {V : Type}
    (setups state held index : V) :
    Binders.Code V :=
  .compute use.kind.payload (.project held 0) fun payload =>
  .compute use.committing.kept (.project held 1) fun kept =>
  .compute use.kind.answer (.function use.kind.read use.kind.readArgs [payload, index])
    fun answer =>
  .compute use.code.setup (.project setups place) fun setup =>
  .call use.code.evidence (2 * place + 1) (KindDecl.sizes use.kind)
    [setup, payload, kept, index] fun evidence =>
  .compute use.occurrence (.tuple [answer, evidence]) fun said =>
  .op Core.unit Core.send.key ⟨[], [use.occurrence]⟩ [said] fun _ =>
  .compute (.tuple [Core.unit, use.kind.answer]) (.tuple [state, answer]) .ret

/-- What the commits and the presents ask. -/
def proversAsk (uses : List CommittingUse) : List OperationKey :=
  uses.flatMap fun use => use.committing.commit.signature.interface.keys ++
    use.committing.present.signature.interface.keys

/-- **The package that commits and presents.** Slots `2 i` and `2 i + 1` are the commit and the
present of use `i`. -/
def committingPackage (vocabulary : Vocabulary) (uses : List CommittingUse) : Package where
  vocabulary
  families := []
  interfaces := []
  slots := uses.flatMap fun use =>
    [use.committing.commitSlot use.code use.kind, use.committing.presentSlot use.code use.kind]
  packages := []
  naturals := 0
  parameters := [setupsType (checkedUses uses)]
  state := Core.unit
  uses := ⟨Core.send.key :: proversAsk uses, []⟩
  operations := uses.zipIdx.flatMap fun (use, place) =>
    [(.ofKind use.kind.key .send, (use.sendCode place (V := Nat) 0 1 2).body 3),
      (.ofKind use.kind.key .query, (use.answerCode place (V := Nat) 0 1 2 3).body 4)]
  holds := uses.map fun use => (use.kind.key, use.kept)

end

end QuodLibrary.Commitment
