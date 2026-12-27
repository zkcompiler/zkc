module

public import Quod.Datum.Commitment
public import Quod.Datum.Least
public import Quod.Datum.Unit

/-!
# The payload in the clear as a commitment

The payload of any kind with no type parameter is its own commitment: it is said once, where the
message is sent, and an occurrence carries the answer alone. The check compares the answer with
the kind's own read of the payload at the index (`checkCode`), and asks nothing. `code` is what a
verifier has of the payload, and `code?` the code at a kind, with no argument. What a prover runs of
it is apart (`QuodLibrary.Clear.Prover.Datum`). The unit declares nothing (`declarations`).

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

/-- The vocabulary of the programs: the types and the functions that a payload needs, and no
declaration of the unit. -/
abbrev space (types : List TypeDecl) (functions : List FunctionDecl) : Vocabulary :=
  ⟨types, functions, [], []⟩

/-- **What a verifier has of the payload as its own commitment**, for a kind with no type parameter:
it is said once, where the message is sent, and an occurrence carries the answer alone. The check
asks nothing. -/
def code (types : List TypeDecl) (functions : List FunctionDecl) (kind : KindDecl) :
    CommitmentCode :=
  let vocabulary := space types functions
  { vocabulary
    setup := Core.unit
    com := kind.payload
    evidence := Core.unit
    check := Resolved.closed vocabulary kind.statics.naturals
      [Core.unit, kind.payload, kind.index, kind.answer, Core.unit] .bool ⟨[], []⟩
      ((checkCode kind (V := Nat) 1 2 3).body 5) }

/-- **What a verifier has of the payload in the clear at a kind**, with no argument; none where the
kind has a type parameter. -/
def code? (_ : Key) (_ : Nat) (arguments : List Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) (kind : KindDecl) : Option CommitmentCode :=
  match arguments with
  | [] => if kind.statics.types.isEmpty then some (code types functions kind) else none
  | _ => none

/-- What the unit declares at the key of a use: nothing. -/
def declarations (use : Key) : UnitData := ⟨⟨Key.within use key% "clear", 1⟩, .none, .none⟩

/-- **The record of the unit.** -/
def record : UnitRecord where
  name := ⟨key% "clear", 1⟩
  part := .commitment
  opens := []
  settings := []
  classes := []
  declares := fun use arguments _ =>
    match arguments with
    | [] => some (declarations use)
    | _ => none
  meaning := 0xc4bfaf5f0f5cc9ad16cd54af52fea97f12801772bf6e3a65594ff9e265f40d52

end

end QuodLibrary.Clear
