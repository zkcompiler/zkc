module

public import QuodLibrary.Clear.Datum

/-!
# What a prover runs of the payload in the clear

The payload is its own commitment, nothing is kept and the evidence of an occurrence is the unit, so
the two programs give what they were given and ask nothing. `committing` is the two beside the code
that a verifier has (`QuodLibrary.Clear.code`), and `committing?` gives them at each kind where
`code?` gives that code.
-/

namespace QuodLibrary.Clear

open Quod.Datum

@[expose] public section

/-- **What a prover runs of the payload as its own commitment**, for a kind with no type
parameter. -/
def committing (types : List TypeDecl) (functions : List FunctionDecl) (kind : KindDecl) :
    CommittingCode :=
  let vocabulary := space types functions
  let naturals := kind.statics.naturals
  { kept := Core.unit
    commit := Resolved.closed vocabulary naturals [Core.unit, kind.payload]
      (.tuple [kind.payload, Core.unit])
      ⟨[], []⟩ ((Binders.Code.compute Core.unit (.tuple []) fun nothing =>
        .compute (.tuple [kind.payload, Core.unit]) (.tuple [1, nothing]) .ret).body 2)
    present := Resolved.closed vocabulary naturals
      [Core.unit, kind.payload, Core.unit, kind.index] Core.unit
      ⟨[], []⟩ ((Binders.Code.ret (V := Nat) 2).body 4) }

/-- **What a prover runs of the payload in the clear at a kind**, with no argument; none where the
kind has a type parameter. -/
def committing? (_ : Key) (_ : Nat) (arguments : List Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) (kind : KindDecl) : Option CommittingCode :=
  match arguments with
  | [] => if kind.statics.types.isEmpty then some (committing types functions kind) else none
  | _ => none

/-- The payload in the clear as a unit that a deployment chooses, with no argument. -/
def commitmentUnit : CommitmentUnit where
  name := record.name.key
  code?
  committing?

end

end QuodLibrary.Clear
