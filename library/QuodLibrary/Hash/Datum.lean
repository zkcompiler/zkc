module

public import Quod.Datum.Service
public import QuodLibrary.Arithmetic.Datum

/-!
# A typed challenge on field elements

This operation refers to the arithmetic unit's type. Its owner supplies
the operation and its projection, with no definition of the field.
-/

namespace QuodLibrary.Hash

open Quod.Datum QuodLibrary.Arithmetic

@[expose] public section

/-- A claim: two bases and two values. -/
def claimTy : Ty := .tuple [field, field, field, field]

/-- A commitment: a value for each base. -/
def commitTy : Ty := .tuple [field, field]

/-- The coin of the protocol, asked at a claim and a commitment. -/
def challenge : OperationDecl := ⟨.declared key% "challenge", ⟨0, []⟩, [claimTy, commitTy], field⟩

def declarations : UnitData :=
  let owned : Vocabulary := ⟨[], [], [challenge], []⟩
  ⟨⟨key% "hash", 1⟩, { owned with types := Arithmetic.vocabulary.types }, owned⟩

def typed : PortName :=
  ⟨declarations.name, challenge.key, key% "typed.claim.commitment"⟩

end

end QuodLibrary.Hash
