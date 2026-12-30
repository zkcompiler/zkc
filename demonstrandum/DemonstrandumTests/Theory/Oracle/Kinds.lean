module

public import Demonstrandum.Theory.Interaction.Positional
public import Demonstrandum.Theory.Oracle.Kinds
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

/-!
# Messages whose kind is fixed by their place

Two oracle messages, a folding of the first into the second, with a coin between them and a position
after them (`folding`). The kind of each message is fixed by how many were heard before it: a
commitment of label zero, then one of label one, then nothing (`foldingKinds`).

So a hearing of vectors with no tag reads the hearing of the commitments by position
(`foldingReading`): the first two vectors are read as the commitments of the labels zero and one,
the digest of each vector.

What fails: a hearer that, at the same place, hears a commitment on one coin and a plain value on
the other has no kind fixed by place (`coinChoosesKind`); a reader that reads every vector as a
commitment of label zero reads the second vector as no message that the folding goes on at.
-/

namespace DemonstrandumTests.Theory.Oracle.Kinds

open Demonstrandum OracleSpec OracleComp

@[expose] public section

/-! ## A folding of one oracle message into another -/

/-- A vector of four bits. -/
abbrev Vec := Fin 4 → Bool

/-- A digest. -/
abbrev Digest := Fin 16

/-- The digest of a vector: its bits as a number. -/
def pack (vector : Vec) : Digest :=
  ⟨(vector 0).toNat + 2 * (vector 1).toNat + 4 * (vector 2).toNat + 8 * (vector 3).toNat, by
    have := Bool.toNat_le (vector 0); have := Bool.toNat_le (vector 1)
    have := Bool.toNat_le (vector 2); have := Bool.toNat_le (vector 3); omega⟩

/-- A vector. -/
def sample : Vec := ![true, false, true, true]

/-- The coins of the folding: a bit to fold with, then a position of the folded
vector. -/
abbrev FoldCoin : Bool → Type
  | false => Bool
  | true => Fin 2

/-- Two oracle messages of four bits with a bit said between them, and a position below two
said after them. The decision asks the first at the position and two after it, the second at
the position, and accepts where the second is the first folded with the bit: the bit at the
position, plus the bit two after it where the coin is one. -/
def folding (Plain : Type) : NamedInteraction Plain (Fin 2) Bool FoldCoin (fun _ => Fin 4)
    (fun _ => Bool) Unit (Nat × Bool × Nat × Fin 2) Unit where
  hearing := fun _ => .hear fun
    | .oracle label first => if label = 0 then .coin false fun bit => .hear fun
        | .oracle label second => if label = 1 then
            .coin true fun position => .done (first, bit, second, position) else .reject
        | .plain _ => .reject
      else .reject
    | .plain _ => .reject
  decision := fun _ view => do
    let ask := fun (label : Fin 2) (name : Nat) (position : Fin 4) => OptionT.lift (liftM
      ((Queries (Fin 2) (Name (Fin 2)) (fun _ => Fin 4) fun _ => Bool).query
        ⟨label, name, position⟩))
    let low ← ask 0 view.1 ⟨view.2.2.2.val, by omega⟩
    let high ← ask 0 view.1 ⟨view.2.2.2.val + 2, by omega⟩
    let folded ← ask 1 view.2.2.1 ⟨view.2.2.2.val, by omega⟩
    if folded = (low ^^ (view.2.1 && high)) then pure () else failure

/-- The sample folded with the bit one. -/
def folded : Vec := ![false, true, false, false]

/-- What the folding hears, with a digest for each oracle message. -/
abbrev heard := ((folding Vec).over fun _ => Digest).hearing

/-! ## The hearing of vectors that reads it by position -/

/-- The reader of vectors by place: the first two as commitments, the rest as plain vectors. -/
def foldingRead (_ : Unit) (place : List Vec) (said : Vec) :
    Option (Heard Vec (Fin 2) fun _ => Digest) :=
  match place.length with
  | 0 => some (.oracle 0 (pack said))
  | 1 => some (.oracle 1 (pack said))
  | _ => some (.plain said)

/-- The digest of a vector names the vector. -/
theorem pack_injective : Function.Injective pack := by
  decide

/-- The reader reads one to one at each place. -/
theorem foldingRead_oneToOne (claim : Unit) (place : List Vec) (said said' : Vec)
    (message : Heard Vec (Fin 2) fun _ => Digest)
    (found : foldingRead claim place said = some message)
    (found' : foldingRead claim place said' = some message) : said = said' := by
  unfold foldingRead at found found'
  rcases counted : place.length with _ | _ | count <;> simp only [counted] at found found' <;>
    rw [← found'] at found <;>
    simp only [Option.some.injEq, Heard.oracle.injEq, Heard.plain.injEq, heq_eq_eq,
      true_and] at found
  · exact pack_injective found
  · exact pack_injective found
  · exact found

/-- **The positional reading of vectors** at the folding. -/
noncomputable def foldingReading :=
  PositionalReading.ofReader heard foldingRead foldingRead_oneToOne

/-- The hearing of vectors. -/
noncomputable abbrev vectors :=
  fun claim => Hearing.through (foldingRead claim) [] (heard claim)

-- The hearing of vectors hears the two commitments as vectors, the bit and the position, and
-- gives the transcript of the folding with the two digests.
example : (vectors ()).advance [.heard sample, .coin false true, .heard folded, .coin true 1] =
    some (.done ((0, true, 1, 1), [⟨0, pack sample⟩, ⟨1, pack folded⟩])) := by
  simp [vectors, heard, Hearing.through, foldingRead, NamedInteraction.over, Hearing.positioned,
    Hearing.advance, Heard.named, Heard.handles, folding]

/-- A reader that reads every vector as a commitment of label zero. -/
def allZero (_ : List Vec) (said : Vec) : Option (Heard Vec (Fin 2) fun _ => Digest) :=
  some (.oracle 0 (pack said))

-- Refused: through a reader that does not read by the place's kind, the second vector is read
-- as a second commitment of label zero, which the folding rejects.
example : (Hearing.through allZero [] (heard ())).advance
    [.heard sample, .coin false true, .heard folded] = some .reject := by
  simp [heard, Hearing.through, allZero, NamedInteraction.over, Hearing.positioned,
    Hearing.advance, Heard.named, Heard.handles, folding]

/-! ## The kinds by place -/

/-- The kind at each place of the folding: a commitment of label zero, then one of label
one, then the end. -/
def foldingKindAt (_ : Unit) (before : List (Heard Vec (Fin 2) (Name (Fin 2)))) :
    Option (Option (Fin 2)) :=
  match before.length with
  | 0 => some (some 0)
  | 1 => some (some 1)
  | _ => none

/-- **The folding's kinds are fixed by place**: two commitments separated by a coin. -/
theorem foldingKinds : (folding Vec).KindsByPlace foldingKindAt := by
  intro claim
  refine ⟨some 0, rfl, fun message => ⟨fun other => ?_, ?_⟩⟩
  · rcases message with value | ⟨label, first⟩
    · rfl
    · have : label ≠ 0 := fun same => other (by simp [Heard.kind, same])
      simp [this]
  · rcases message with value | ⟨label, first⟩
    · trivial
    · by_cases zero : label = 0
      · simp only [zero, ite_true]
        intro bit
        refine ⟨some 1, rfl, fun second => ⟨fun other => ?_, ?_⟩⟩
        · rcases second with value | ⟨label', name⟩
          · rfl
          · have : label' ≠ 1 := fun same => other (by simp [Heard.kind, same])
            simp [this]
        · rcases second with value | ⟨label', name⟩
          · trivial
          · by_cases one : label' = 1
            · simp only [one, ite_true]
              intro position
              rfl
            · simp only [one, ite_false]
              trivial
      · simp only [zero, ite_false]
        trivial

/-- A hearer whose coin chooses whether it hears a commitment or a plain value. -/
def coinChooses : NamedInteraction Vec (Fin 2) Bool FoldCoin (fun _ => Fin 4) (fun _ => Bool)
    Unit Unit Unit where
  hearing := fun _ => .coin false fun bit => .hear fun
    | .oracle _ _ => if bit then .done () else .reject
    | .plain _ => if bit then .reject else .done ()
  decision := fun _ _ => pure ()

/-- **Refused**: no kind is fixed by place where a coin chooses the kind. -/
theorem coinChoosesKind (kindAt : Unit → List (Heard Vec (Fin 2) (Name (Fin 2))) →
    Option (Option (Fin 2))) : ¬ coinChooses.KindsByPlace kindAt := by
  intro held
  obtain ⟨kind, at_, rejects⟩ := held () true
  obtain ⟨kind', at', rejects'⟩ := held () false
  rw [at_] at at'
  obtain rfl := Option.some.inj at'
  cases kind with
  | none =>
    have := (rejects (.oracle 0 0)).1 (by simp [Heard.kind])
    simp at this
  | some label =>
    have := (rejects' (.plain sample)).1 (by simp [Heard.kind])
    simp at this

end

end DemonstrandumTests.Theory.Oracle.Kinds
