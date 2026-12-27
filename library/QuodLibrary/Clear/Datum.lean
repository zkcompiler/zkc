module

public import Quod.Datum.Commitment
public import Quod.Datum.Unit

/-!
# The payload in the clear as a commitment

The payload of any kind with no type parameter is its own commitment: it is said once, where the
message is sent, and an occurrence carries the answer alone. The check compares the answer with
the kind's own read of the payload at the index (`checkCode`); nothing is kept, nothing is
presented and nothing is asked. `code` is the payload as the code of a commitment, and
`commitmentUnit` the payload as a unit that a deployment chooses, with no argument. It declares
nothing (`declarations`).

The record of the unit (`record`) is what a text names and a deployment uses. Its meaning is a
function of Lean elsewhere (`QuodLibrary.Clear.Unit`), and the record has the digest of its term.

SKELETON: real.
-/

namespace QuodLibrary.Clear

open Quod.Datum

@[expose] public section

/-- The check: the answer is the kind's own read of the payload that was sent. -/
def checkCode (kind : KindDecl) {V : Type} (payload index answer : V) : Binders.Code V :=
  .compute kind.answer (.function kind.read kind.readArgs [payload, index]) fun held =>
  .compute .bool (.function Core.dataEq.key ⟨[], [kind.answer]⟩ [held, answer]) .ret

/-- **The payload as its own commitment**, for any kind with no type parameter: it is said once,
where the message is sent, and an occurrence carries the answer alone. It asks nothing. -/
def code (types : List TypeDecl) (functions : List FunctionDecl) (kind : KindDecl) :
    CommitmentCode :=
  let vocabulary : Vocabulary := ⟨types, functions, [], []⟩
  let naturals := kind.statics.naturals
  { vocabulary
    setup := Core.unit
    com := kind.payload
    evidence := Core.unit
    kept := Core.unit
    check := Resolved.closed vocabulary naturals
      [Core.unit, kind.payload, kind.index, kind.answer, Core.unit] .bool ⟨[], []⟩
      ((checkCode kind (V := Nat) 1 2 3).body 5)
    commit := Resolved.closed vocabulary naturals [Core.unit, kind.payload]
      (.tuple [kind.payload, Core.unit])
      ⟨[], []⟩ ((Binders.Code.compute Core.unit (.tuple []) fun nothing =>
        .compute (.tuple [kind.payload, Core.unit]) (.tuple [1, nothing]) .ret).body 2)
    present := Resolved.closed vocabulary naturals
      [Core.unit, kind.payload, Core.unit, kind.index] Core.unit
      ⟨[], []⟩ ((Binders.Code.ret (V := Nat) 2).body 4) }

/-- The payload in the clear as a unit of the deployment, with no argument. -/
def commitmentUnit : CommitmentUnit where
  name := key% "clear"
  code? _ _ arguments types functions kind :=
    match arguments with
    | [] => if kind.statics.types.isEmpty then some (code types functions kind) else none
    | _ => none

/-- What the unit declares at the key of a use: nothing. -/
def declarations (use : Key) : UnitData := ⟨⟨Key.within use key% "clear", 1⟩, .none, .none⟩

/-- **The record of the unit.** -/
def record : UnitRecord where
  name := ⟨commitmentUnit.name, 1⟩
  part := .commitment
  opens := []
  settings := []
  classes := []
  declares := fun use arguments _ =>
    match arguments with
    | [] => some (declarations use)
    | _ => none
  meaning := 0x2e5ad3ea4e638e1655c051af07aa7b3cdd416bc2a5522d5faaf36939b8b01c40

end

end QuodLibrary.Clear
