module

public import Quod.Datum.Service
public import QuodLibrary.Group.Datum

/-!
# A challenge on a group element and a message

The operation is asked at an element of the group unit's group and at bytes, and answers an
element of the arithmetic unit's field. Its owner supplies the operation and its projection,
and defines neither the group nor the field.
-/

namespace QuodLibrary.MessageHash

open Quod.Datum
open QuodLibrary.Arithmetic (field)
open QuodLibrary.Group (group)

@[expose] public section

/-- The challenge, asked at a commitment in the group and a message. -/
def challenge : OperationDecl :=
  ⟨.declared key% "message.challenge", ⟨0, []⟩, [group, .bytes], field⟩

def declarations : UnitData :=
  let owned : Vocabulary := ⟨[], [], [challenge], []⟩
  ⟨⟨key% "message.hash", 1⟩, { owned with types := Group.declarations.fragment.types }, owned⟩

def typed : PortName :=
  ⟨declarations.name, challenge.key, key% "typed.commitment.message"⟩

end

end QuodLibrary.MessageHash
