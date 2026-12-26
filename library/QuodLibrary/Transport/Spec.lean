module

public import QuodLibrary.Transport.Wrapper
public import Demonstrandum.Statement.Ownership
public import Demonstrandum.Statement.Ideal.RandomOracle

/-!
# The meanings of the transport, and the hash of a line as a random function

The guard reads bytes as chunks from end to end: a chunk is a length, as the datum writes a
natural, and then that many bytes, which is the read of a value of type `bytes`. The bytes
of the slot of a seed at a position are its naturals below 256 in order, one byte each; past
the capacity there is no slot.

The hash of a line is one random function from the bytes of a line to a seed. The seed is
a function from the slots and the bytes of a slot to naturals below 256, which a random
function over it draws uniformly. There is no domain tag or concrete hash function in this
model.

The record of the unit (`entry`) holds the meanings of its functions (`functions`) and the reader of
the line at its width and capacity (`QuodLibrary.Transport.lineReader`), which the unit supplies:
the registry of an assembly whose library has the unit reads a deployment over the line at those
sizes with it.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum
open Quod.Datum.Bytes (readNatural)

@[expose] public section

/-- The chunk at the front of bytes and the bytes after it: a length, as the datum writes a
natural, and then that many bytes; none where the bytes are not so. -/
def nextChunk (bytes : List UInt8) : Option (List UInt8 × List UInt8) :=
  match readNatural bytes with
  | some (length, rest) =>
    if length ≤ rest.length then some (rest.take length, rest.drop length) else none
  | none => none

/-- Whether bytes are chunks from end to end, at most `fuel` of them. -/
def chunkedWithin : Nat → List UInt8 → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, byte :: bytes =>
    match nextChunk (byte :: bytes) with
    | none => false
    | some (_, rest) => chunkedWithin fuel rest

/-- Whether bytes are chunks from end to end. A chunk has at least the byte of its length, so
bytes hold no more chunks than bytes. -/
def isChunked (bytes : List UInt8) : Bool := chunkedWithin bytes.length bytes

/-- The bytes of the slot of a seed at a position, each natural of the slot as one byte; none
past the capacity. -/
def slotAt {capacity : Nat} {width : Fin capacity → Nat}
    {bound : (position : Fin capacity) → Fin (width position) → Nat}
    (seed : (position : Fin capacity) → (byte : Fin (width position)) → Fin (bound position byte))
    (position : Nat) : Option (List UInt8) :=
  if below : position < capacity then
    some (List.ofFn fun byte => (seed ⟨position, below⟩ byte).val.toUInt8)
  else none

/-- The meanings of the unit's functions over any carriers: the slot of a seed, and the guard. -/
def functions (carrier : Carriers) (width capacity : Nat) :
    FunctionMeanings carrier (declarations width capacity).owned.functions :=
  ((.total fun _ (seed, position, ()) =>
      match slotAt seed position with
      | some bytes => .inr (.inl (⟨bytes.toArray⟩, (show Nat from position) + 1, ()))
      | none => .inl () :
      FunctionMeaning carrier slot),
   (.total fun _ (bytes, ()) => isChunked bytes.data.toList :
      FunctionMeaning carrier chunked), ())

/-- The record of the unit over any carriers: the meanings of its functions, and the reader of
the line at its width and capacity, which it supplies. -/
def entry (carrier : Carriers) (width capacity : Nat) : UnitSpec carrier where
  declarations := declarations width capacity
  deploymentReaders := [lineReader width capacity]
  functions := functions carrier width capacity

/-! ## The hash of a line -/

/-- A seed: a natural below 256 at each byte of each slot. -/
abbrev Seed (width capacity : Nat) : Type := Fin capacity → Fin width → Fin 256

private theorem literal_eval (value : Nat) (naturals indices : List Nat) :
    (Size.literal value).eval naturals indices = value := by
  rcases value with _ | value <;>
    simp [Size.literal, Term.insert, Term.coefficient, Size.eval, Term.evalAll, Term.eval,
      Atom.evalAll, Size.zero]

private theorem fin_pi {length other : Nat} {item : Fin length → Type} {same : Type}
    (equal : length = other) (each : ∀ position, item position = same) :
    ((position : Fin length) → item position) = (Fin other → same) := by
  subst equal
  exact congrArg (fun item : Fin length → Type => (position : Fin length) → item position)
    (funext each)

/-- The values of the type of a seed, at any static values, are seeds. -/
theorem seed_values (carrier : Carriers) (width capacity : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) :
    Seed width capacity = El carrier ((seed width capacity).eval naturals families []) := by
  refine (fin_pi (literal_eval capacity naturals []) fun _ => ?_).symm
  refine fin_pi (literal_eval width naturals _) fun _ => ?_
  exact congrArg Fin (literal_eval 256 naturals _)

variable {v : Vocabulary} (I : Interpretation v) {width capacity : Nat}
  (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))

/-- The hash as a random function: asked at the bytes of the line. -/
def linePort : Ideal.Port I [(hash width capacity).key] ByteArray (Seed width capacity) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key (hash width capacity) d ns ts admitted found inside
    subst d
    exact ⟨(show ByteArray × Unit from args).1, seed_values I.carrier width capacity ns _⟩

/-- The random function of the hash, installed under an instance name and a charge. -/
def oracle (instanceName charge : Key) : Ideal.Recipe I :=
  .oracle instanceName charge [port width capacity] (linePort I found)

end

end QuodLibrary.Transport
