module

public import Demonstrandum.Bridge.World.Answers
public import QuodLibrary.Transport.Unit

/-!
# The hash of a line at a function

The service of the transport is a random function of the bytes of a line, and it gives a block of
coins.

- **It holds any function** (`holdsAny`): an operation of the hash says the bytes of a line and
  nothing else, so no two operations ask at one input (`linePort_apart`).
- **A verifier of the line asks nothing else** but queries of a kind (`asks_of_isLine`). The wrapper
  leaves its decision queries alone to ask.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

public section

variable {v : Vocabulary} (I : Interpretation v) {width capacity : Nat}
  (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))

/-- **The bytes of a line tell the operation**: two operations of the hash that ask the random
function at one input are one operation. -/
theorem linePort_apart
    (first second : {operation : Operation I //
      within [(hash width capacity).key] operation = true})
    (same : ((linePort I found).project first).val = ((linePort I found).project second).val) :
    first = second := by
  obtain ⟨⟨declaration, naturals, types, admitted, arguments⟩, inside⟩ := first
  obtain ⟨⟨declaration', naturals', types', admitted', arguments'⟩, inside'⟩ := second
  obtain rfl := declaration_of_key (hash width capacity) declaration naturals types admitted found
    inside
  obtain rfl := declaration_of_key (hash width capacity) declaration' naturals' types' admitted'
    found inside'
  have none (naturals : List Nat) (types : List GroundTy)
      (admitted : admits v (hash width capacity) naturals types = true) :
      naturals = [] ∧ types = [] := by
    simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
    exact ⟨List.eq_nil_of_length_eq_zero admitted.1.1.2,
      List.eq_nil_of_length_eq_zero (length_of_admitsTypes _ _ admitted.1.2)⟩
  obtain ⟨rfl, rfl⟩ := none naturals types admitted
  obtain ⟨rfl, rfl⟩ := none naturals' types' admitted'
  have bytes : (show ByteArray × Unit from arguments).1 =
      (show ByteArray × Unit from arguments').1 := same
  have all : arguments = arguments' :=
    show (show ByteArray × Unit from arguments) = (show ByteArray × Unit from arguments') from
      Prod.ext bytes rfl
  subst all
  rfl

/-- The random function of the hash holds any function. -/
theorem oracle_holdsAny (instanceName charge : Key) :
    (oracle I found instanceName charge).install.HoldsAny := by
  unfold oracle Ideal.Recipe.install
  exact Ideal.Port.holdsAny ⟨instanceName, Ideal.oracleKey, charge, [port width capacity]⟩
    (linePort I found) (linePort_apart I found)

/-- **The service of the unit holds any function.** -/
theorem holdsAny {use : UnitUse} {capacity : Nat} {supplied : PlacedUnit}
    (means : meaning use capacity = some supplied) {services : List (Ideal.Recipe I)}
    (served : supplied.services I = some services) :
    ∀ service ∈ services, service.install.HoldsAny := by
  unfold meaning at means
  split at means
  · split at means <;> cases means
    simp only [placed] at served
    split at served <;> cases served
    intro service inside
    obtain rfl := List.mem_singleton.mp inside
    exact oracle_holdsAny I _ _ _
  · cases means

/-- What the transport supplies at a use is of the bytes of a slot that the use gives. -/
theorem placed_of_meaning {capacity : Nat} {use : UnitUse} {supplied : PlacedUnit}
    (means : meaning use capacity = some supplied) :
    ∃ width, use.arguments = [width] ∧ supplied = placed width capacity use.key := by
  unfold meaning at means
  split at means
  · next width given =>
    split at means <;> cases means
    exact ⟨width, given, rfl⟩
  · cases means

/-- A checked verifier of the line asks the hash of the line and queries of kinds. -/
theorem asks_of_isLine {width capacity format : Nat} {purpose : List UInt8}
    {verifier : Resolved} (line : isLine width capacity purpose format verifier = true)
    {v : Vocabulary} {statement : Bool} (checked : verifier.checked v statement = true) :
    ∀ key ∈ verifier.signature.interface.keys,
      key = (hash width capacity).key ∨ ∃ kind, key = .ofKind kind .query := by
  unfold isLine at line
  split at line
  · next naturals families queries hearing _ decision _ _ _ =>
    have made := of_decide_eq_true line
    rw [← made] at checked ⊢
    intro key asked
    have either : key = (hash width capacity).key ∨ key ∈ queries := by
      simpa [lineEntry, lineInstance, lineVerifier,
        Resolved.signature, Signature.atInstance, Interface.at, InterfaceUse.read] using asked
    rcases either with hash | query
    · exact .inl hash
    · simp only [lineEntry, lineInstance, Resolved.checked, Header.fits,
        Bool.and_eq_true] at checked
      have within := List.all_eq_true.mp checked.1.1.2.1.1.1.1.2 (.queries, queries)
        List.mem_cons_self
      have admits := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp within key query)).1
      cases key with
      | declared => cases admits
      | ofKind kind action =>
        cases action with
        | query => exact .inr ⟨kind, rfl⟩
        | send | receive => cases admits
  · cases line

end

end QuodLibrary.Transport
