module

public import QuodLibrary.Flat.Datum

/-!
# What a prover runs of the flat hash

The flat hash commits to a payload by the hash of its bytes (`commitCode`). Nothing is kept, and
the evidence of an occurrence is the payload itself. `committing` is the two programs beside the
code that a verifier has (`QuodLibrary.Flat.code`), and `committing?` gives them at each kind where
`code?` gives that code.
-/

namespace QuodLibrary.Flat

open Quod.Datum
open QuodLibrary.Digest (noStatics)

@[expose] public section

/-- The commitment of a payload: its hash packed, and nothing kept. -/
def commitCode (use : Key) (profile width : Nat) (kind : KindDecl) {V : Type} (payload : V) :
    Binders.Code V :=
  hashCode use profile width kind.payload payload fun bytes =>
  .compute (names use).said (.function (names use).pack noStatics [bytes]) fun root =>
  .compute Core.unit (.tuple []) fun nothing =>
  .compute (.tuple [(names use).said, Core.unit]) (.tuple [root, nothing]) .ret

/-- **What a prover runs of the flat hash as a commitment to a kind** with no type parameter. -/
def committing (use : Key) (profile width : Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) (kind : KindDecl) : CommittingCode :=
  let vocabulary := space use width types functions
  let naturals := kind.statics.naturals
  { kept := Core.unit
    commit := Resolved.closed vocabulary naturals [Core.unit, kind.payload]
      (.tuple [(names use).said, Core.unit]) (asks use width)
      ((commitCode use profile width kind (V := Nat) 1).body 2)
    present := Resolved.closed vocabulary naturals
      [Core.unit, kind.payload, Core.unit, kind.index] kind.payload
      ⟨[], []⟩ ((Binders.Code.ret (V := Nat) 1).body 4) }

/-- **What a prover runs of the flat hash at a kind**, given the bytes of a digest; none where the
kind has a type parameter. -/
def committing? (use : Key) (profile : Nat) (arguments : List Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) (kind : KindDecl) : Option CommittingCode :=
  match arguments with
  | [width] => if kind.statics.types.isEmpty then
      some (committing use profile width types functions kind) else none
  | _ => none

/-- The flat hash as a unit that a deployment chooses, its argument the bytes of a digest. -/
def commitmentUnit : CommitmentUnit where
  name := record.name.key
  code?
  committing?

end

end QuodLibrary.Flat
