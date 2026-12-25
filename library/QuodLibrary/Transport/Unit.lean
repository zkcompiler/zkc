module

public import Quod.Datum.Equality
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Statement.Catalogue

/-!
# The transport in the catalogue

The meaning of the transport's unit at a use of its record (`QuodLibrary.Transport.record`). There
the unit supplies its declarations with their functions, the reader of the line, and the hash of the
line as one random function, installed under the key of the use, its queries counted under that key
(`Quod.Datum.Key.counted`).

The verifiers that the unit makes are decided (`isLine`): the wrapper of the line, at the purpose,
the format, the slot and the capacity, around the two programs that the code holds in its first two
slots. So a verifier that a deployment carries starts its line from the purpose that the deployment
names, and then from the tag, the naturals and the claim.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

@[expose] public section

/-- Whether code is a verifier of the line at a slot, a capacity, a purpose and a format: what the
wrapper makes of the two programs in the first two slots of the code, at the naturals, the families
and the interface that the code has. -/
def isLine (width capacity : Nat) (purpose : List UInt8) (format : Nat) (verifier : Resolved) :
    Bool :=
  match verifier with
  | .mk _ naturals families [queries] ((hearing, _) :: (decision, _) :: _) _ =>
    decide (lineEntry purpose format width capacity hearing decision naturals families queries =
      verifier)
  | _ => false

/-- **The unit makes every verifier of its wrapper**, around any two programs. -/
theorem isLine_lineEntry (width capacity : Nat) (purpose : List UInt8) (format : Nat)
    (hearing decision : Resolved) (naturals : Nat) (families : List Ty)
    (queries : List OperationKey) :
    isLine width capacity purpose format (lineEntry purpose format width capacity hearing decision
      naturals families queries) = true :=
  decide_eq_true rfl

/-- What the unit supplies at the key of a use, for slots of a number of bytes and seeds of a
number of slots. -/
def placed (width capacity : Nat) (key : Key) : PlacedUnit where
  declarations := declarations width capacity
  spec carrier _ := entry carrier width capacity
  aligned _ := some ⟨fun _ inside => absurd inside List.not_mem_nil⟩
  services {v} I :=
    if found : v.operationInScope? (hash width capacity).key = some (hash width capacity) then
      some [oracle I found key (key.counted hashClass)]
    else none
  carries := isLine width capacity

/-- **The meaning of the unit** at a use and a capacity: none for slots of no bytes, of which every
coin would be the same. -/
def meaning (use : UnitUse) (capacity : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [width] => if width = 0 then none else some (placed width capacity use.key)
  | _ => none

/-- The unit with its meaning. -/
def unit : CatalogueUnit where
  record := record
  meaning := meaning
  declared := by
    intro use capacity placed means
    unfold meaning at means
    split at means
    · rename_i width given
      split at means <;> cases means
      simp only [record, given]
      rename_i positive
      exact ite_eq_right positive
    · cases means
  counted := by
    intro use capacity placed means v I services served
    unfold meaning at means
    split at means
    · split at means <;> cases means
      simp only [Transport.placed] at served
      split at served <;> cases served
      rfl
    · cases means

end

end QuodLibrary.Transport
