module

public import Demonstrandum.Theory.Opening.Budgets
public import Demonstrandum.Theory.Opening.Independent
public import Demonstrandum.Theory.Opening.Transfer
public import Demonstrandum.Theory.Interaction.Drawing
public import Mathlib.Logic.Encodable.Pi
public import Demonstrandum.Theory.Opening.HashOpenings

/-!
# A folding protocol over a committed matrix and shorter layers

A protocol of folding at symbolic sizes (`protocol m n r t`): a matrix of `2 ^ n` columns of `m`
values, and `r` layers, the layer of round `i` a vector of `2 ^ (n - (i + 1))` pairs. The
hearing (`hear`, `hearLayers`) hears the commitment of the matrix and draws the mixing weight,
then at each round hears the commitment of the round's layer and draws its weight, and last
hears the final value as plain and draws the `t` sample positions in one vector after it. The
coins of one block come from one seed (`Seed`). At each sample position the decision
(`samples`, `layers`) asks the column there and folds its values by the mixing weight; at each
round it asks the pair of the round's layer at the parent of the sample position (`parent`),
checks that the half of the pair that the sample position selects is the current value, and
folds the pair by the round's weight; the value after the last round is the final value.

The bounds hold at every size, zero rounds and zero samples included: with a column charged
`n + 1` and a pair `1` (`tariff`), the decision is `Bounded` at a count of `t * (r + 1)` and a
work of `t * (n + 1 + r)` (`layers_fit`, `samples_fit`), and the hearing hears at most `r + 2`
values, in at most `r + 2` blocks of one coin each (`hear_layers_bounds`, `bounds`).

The rules (`rules`) are the sum of two hashes over one hash function: the matrix in a binary
hash tree of depth `n` (`matrixHash`, at `matrix` and `columnEncoding`) and each layer as one
digest of the whole vector (`layerHash`, at `layerEncoding`); the prover (`prover`) is the sum
of their provers, and `opens` is its law. The format (`format`) reads a reply and its evidence
from a natural number by `Encodable`. On the wire, `readAt` reads the first chunk as the
commitment of the matrix, the next `r` as those of the layers and the rest as plain, even where
a coin changes the position that is asked next; it is one-to-one (`write_read`, `injective`),
so the compiled hearing through it (`wire`) has a positional reading (`positional`).
-/

namespace DemonstrandumTests.Theory.Opening.Folding

open Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

@[expose] public section

/-- The labels: the matrix, and the layer of each of `r` rounds. -/
abbrev Kind (r : Nat) := Unit ⊕ Fin r
/-- A column of the matrix: `m` values. -/
abbrev Column (m : Nat) := Fin m → Nat
/-- An entry of a layer: a pair of values. -/
abbrev Pair := Nat × Nat
/-- The layer of round `i`: a vector of `2 ^ (n - (i + 1))` pairs. -/
abbrev Layer (n : Nat) {r : Nat} (i : Fin r) := Fin (2 ^ (n - (i.val + 1))) → Pair
/-- The positions at a label: one of `2 ^ n` columns, or one of the pairs of a layer. -/
abbrev Position (n r : Nat) : Kind r → Type :=
  Sum.elim (fun _ => Fin (2 ^ n)) (fun i => Fin (2 ^ (n - (i.val + 1))))
/-- The reply at a label: a column of the matrix, or a pair of a layer. -/
abbrev Value (m r : Nat) : Kind r → Type :=
  Sum.elim (fun _ => Column m) (fun _ => Pair)
/-- The payload at a label: the whole matrix, or the whole layer. -/
abbrev Data (m n r : Nat) : Kind r → Type :=
  Sum.elim (fun _ => Fin (2 ^ n) → Column m) (fun i => Layer n i)
/-- The commitment at every label: a digest. -/
abbrev Root (Digest : Type) (r : Nat) : Kind r → Type :=
  Sum.elim (fun _ => Digest) (fun _ => Digest)
/-- The evidence at a label: the siblings of a tree path for the matrix, the whole layer for a
layer. -/
abbrev Proof (Digest : Type) (n r : Nat) : Kind r → Type :=
  Sum.elim (fun _ => List Digest) (fun i => Layer n i)
/-- The seed of one block: a weight, and `t` sample positions. -/
abbrev Seed (n t : Nat) := Fin 16 × (Fin t → Fin (2 ^ n))

/-- What the hearing gives: the mixing weight, the weight of each round, the final value and
the sample positions. -/
structure View (n r t : Nat) where
  mix : Fin 16
  weights : Fin r → Fin 16
  last : Nat
  samples : Fin t → Fin (2 ^ n)

/-- A heard value of the protocol: a plain natural number, or a commitment at a name. -/
abbrev Input (r : Nat) := Heard Nat (Kind r) (Name (Kind r))

/-- The hearing of the rounds in `rounds`: the commitment of each round's layer and its weight,
then the final value as plain and the sample positions. -/
def hearLayers {r : Nat} (n t : Nat) (mix : Fin 16) :
    List (Fin r) → (Fin r → Fin 16) → Hearing (Input r) Unit (fun _ => Seed n t) (View n r t)
  | [], weights => .hear fun
    | .plain last => .coin () fun seed => .done ⟨mix, weights, last, seed.2⟩
    | _ => .reject
  | i :: rest, weights => .hear fun
    | .oracle (.inr j) _ =>
      if j = i then .coin () fun seed =>
        hearLayers n t mix rest (Function.update weights i seed.1)
      else .reject
    | _ => .reject

/-- The hearing of the protocol: the commitment of the matrix and the mixing weight, then the
rounds (`hearLayers`). -/
def hear (n r t : Nat) : Hearing (Input r) Unit (fun _ => Seed n t) (View n r t) :=
  .hear fun
    | .oracle (.inl ()) _ =>
      .coin () fun seed => hearLayers n t seed.1 (List.finRange r) (fun _ => 0)
    | _ => .reject

/-- The queries of the decision, at names. -/
abbrev Questions (m n r : Nat) := Queries (Kind r) (Name (Kind r)) (Position n r) (Value m r)

/-- The position in the layer of round `i` of the pair above the column position `j`. -/
def parent (n : Nat) {r : Nat} (i : Fin r) (j : Fin (2 ^ n)) :
    Fin (2 ^ (n - (i.val + 1))) :=
  ⟨j.val / 2 ^ (i.val + 1) % 2 ^ (n - (i.val + 1)), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The check of the rounds at sample position `j`: at each round, the half of the pair at
`parent` that `j` selects is the current value, and the pair folded by the round's weight is
the next; the value after the last round is the final value. -/
def layers {n r t : Nat} (m : Nat) (view : View n r t) (j : Fin (2 ^ n)) :
    List (Fin r) → Nat → OracleComp (Questions m n r) Bool
  | [], current => pure (decide (current = view.last))
  | i :: rest, current => do
    let pair ← liftM ((Questions m n r).query ⟨.inr i, i.val + 1, parent n i j⟩)
    let found := if j.val / 2 ^ i.val % 2 = 0 then pair.1 else pair.2
    let ok ← layers m view j rest (pair.1 + (view.weights i).val * pair.2)
    pure (decide (found = current) && ok)

/-- The check at each sample position: the column there, folded by the mixing weight, starts
the check of the rounds (`layers`). -/
def samples {n r t : Nat} (m : Nat) (view : View n r t) :
    List (Fin t) → OracleComp (Questions m n r) Bool
  | [] => pure true
  | s :: rest => do
    let j := view.samples s
    let col ← liftM ((Questions m n r).query ⟨.inl (), 0, j⟩)
    let value := (List.finRange m).foldl (fun acc i => col i + view.mix.val * acc) 0
    let ok ← layers m view j (List.finRange r) value
    let more ← samples m view rest
    pure (ok && more)

/-- The folding protocol as an interaction at names: it hears by `hear`, and its decision
accepts where the check at every sample position (`samples`) passes. -/
def protocol (m n r t : Nat) :
    NamedInteraction Nat (Kind r) Unit (fun _ => Seed n t)
      (Position n r) (Value m r) Unit (View n r t) Unit where
  hearing _ := hear n r t
  decision _ view := OptionT.mk do
    let ok ← samples m view (List.finRange t)
    pure (if ok then some () else none)

/-- The layout of the matrix: a tree of `2 ^ n` leaves at depth `n`. -/
def matrix (n : Nat) : Tree.Layout Unit :=
  ⟨fun _ => 2 ^ n, fun _ => n, fun _ => le_rfl⟩

/-- The tariff of a query: `n + 1` for a column, `1` for a pair. -/
def tariff (n r : Nat) : Kind r → Nat := Sum.elim (fun _ => n + 1) (fun _ => 1)

/-- The check of the rounds is within one query and one unit of work for each round. -/
theorem layers_fit {n r t : Nat} (m : Nat) (view : View n r t)
    (j : Fin (2 ^ n)) (rounds : List (Fin r)) (current : Nat) :
    PFunctor.FreeM.IsChargeBound (layers m view j rounds current) (charge (tariff n r))
      (rounds.length, rounds.length) := by
  induction rounds generalizing current with
  | nil => exact PFunctor.FreeM.isChargeBound_pure _
  | cons i rest ih =>
    rw [layers, List.length_cons]
    refine isChargeBound_query_bind (n := rest.length) (w := rest.length) ?_
    intro pair
    exact (ih _).bind (B₂ := 0) fun _ => PFunctor.FreeM.isChargeBound_pure _

/-- The check at the sample positions is within `r + 1` queries and `n + 1 + r` units of work for
each position. -/
theorem samples_fit {n r t : Nat} (m : Nat) (view : View n r t) (indices : List (Fin t)) :
    PFunctor.FreeM.IsChargeBound (samples m view indices) (charge (tariff n r))
      (indices.length * (r + 1), indices.length * (n + 1 + r)) := by
  induction indices with
  | nil => exact PFunctor.FreeM.isChargeBound_pure _
  | cons s rest ih =>
    rw [samples, List.length_cons, Nat.succ_mul, Nat.succ_mul]
    rw [show rest.length * (r + 1) + (r + 1) = r + rest.length * (r + 1) + 1 by omega,
      show rest.length * (n + 1 + r) + (n + 1 + r) =
        r + rest.length * (n + 1 + r) + (n + 1) by omega]
    refine isChargeBound_query_bind (n := r + rest.length * (r + 1))
      (w := r + rest.length * (n + 1 + r)) ?_
    intro column
    refine PFunctor.FreeM.IsChargeBound.bind (B₁ := (r, r)) ?_ (fun _ =>
      ih.bind (B₂ := 0) fun _ => PFunctor.FreeM.isChargeBound_pure _)
    simpa using layers_fit m view (view.samples s) (List.finRange r)
      ((List.finRange m).foldl (fun acc i => column i + view.mix.val * acc) 0)

/-- The hearing of the rounds hears at most one value more than it has rounds, has as many
blocks at most counted inside an open block, and has at most one coin a block. -/
theorem hear_layers_bounds {r : Nat} (n t : Nat) (mix : Fin 16) (rounds : List (Fin r))
    (w : Fin r → Fin 16) :
    (hearLayers n t mix rounds w).heardAtMost (rounds.length + 1) ∧
      (hearLayers n t mix rounds w).blocksInside (rounds.length + 1) ∧
      (hearLayers n t mix rounds w).permitsWithin (fun _ => True) 1 0 := by
  induction rounds generalizing w with
  | nil =>
    refine ⟨?_, ?_, ?_⟩ <;> rintro (v | ⟨(_ | _), x⟩) <;>
      simp [Hearing.heardAtMost, Hearing.blocksInside, Hearing.blocksAtMost,
        Hearing.permitsWithin]
  | cons i rest ih =>
    rw [List.length_cons, hearLayers]
    refine ⟨?_, ?_, ?_⟩ <;> rintro (v | ⟨(_ | k), x⟩) <;> try trivial
    · by_cases h : k = i
      · subst k
        simp only [↓reduceIte]
        exact fun seed => (ih (Function.update w i seed.1)).1
      · simp [h, Hearing.heardAtMost]
    · by_cases h : k = i
      · subst k
        simp only [↓reduceIte]
        exact fun seed => (ih (Function.update w i seed.1)).2.1
      · simp [h, Hearing.blocksAtMost]
    · by_cases h : k = i
      · subst k
        simp only [↓reduceIte]
        exact ⟨trivial, fun seed => (ih (Function.update w i seed.1)).2.2⟩
      · simp [h, Hearing.permitsWithin]

/-- Symbolic bounds, including zero rounds and zero samples. -/
theorem bounds (m n r t : Nat) :
    Bounded (protocol m n r t) (tariff n r) (t * (r + 1)) (t * (n + 1 + r)) ∧
    (hear n r t).heardAtMost (r + 2) ∧ (hear n r t).blocksAtMost (r + 2) ∧
    (hear n r t).permitsWithin (fun _ => True) 1 1 := by
  have next := fun mix => hear_layers_bounds (r := r) n t mix (List.finRange r) (fun _ => 0)
  simp only [List.length_finRange] at next
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro claim view
    have h := samples_fit m view (List.finRange t)
    rw [List.length_finRange] at h
    exact h.bind (B₂ := 0) fun _ => PFunctor.FreeM.isChargeBound_pure _
  · rintro (v | ⟨(⟨⟩ | _), x⟩) <;> try trivial
    exact fun seed => (next seed.1).1
  · rintro (v | ⟨(⟨⟩ | _), x⟩) <;> try trivial
    exact fun seed => (next seed.1).2.1
  · rintro (v | ⟨(⟨⟩ | _), x⟩) <;> try trivial
    exact ⟨trivial, fun seed => (next seed.1).2.2⟩

/-- A leaf of the hash input: a column, or a layer at its round. -/
abbrev Leaf (m n r : Nat) := Column m ⊕ ((i : Fin r) × Layer n i)

/-- The default leaf: the zero column. -/
instance (m n r : Nat) : Inhabited (Leaf m n r) := ⟨.inl (fun _ => 0)⟩

/-- A column as a leaf of the matrix tree; a leaf that is no column reads as the zero column. -/
def columnEncoding (m n r : Nat) : Encoding (fun _ : Unit => Column m) (Leaf m n r) where
  put _ x := .inl x
  get _ x := Sum.elim id (fun _ => fun _ => 0) x
  roundtrip _ _ := rfl

/-- A layer as a hash input, tagged with its round; an input of another round or kind reads as
the zero layer. -/
def layerEncoding (Digest : Type) (m n r : Nat) :
    Encoding (fun i : Fin r => Layer n i) (Leaf m n r ⊕ Digest × Digest) where
  put i v := .inl (.inr ⟨i, v⟩)
  get i x := match x with
    | .inl (.inr ⟨j, v⟩) => if same : j = i then same ▸ v else fun _ => (0, 0)
    | _ => fun _ => (0, 0)
  roundtrip := by intros; simp

variable (Digest : Type) [DecidableEq Digest] (m n r t : Nat)

/-- The hash of the matrix: a binary hash tree of its columns at the layout `matrix`. -/
def matrixHash := Tree.hash Digest (columnEncoding m n r) (matrix n)

/-- The hash of the layers: one digest of each whole layer, read at a position as its pair. -/
def layerHash :=
  Flat.hash Digest (layerEncoding Digest m n r) (fun i v (p : Fin (2 ^ (n - (i.val + 1)))) => v p)

/-- The rules of the protocol: the sum of the rules of `matrixHash` and of `layerHash`. -/
def rules : Rules (TreeHash (Leaf m n r) Digest) (Root Digest r) (Data m n r)
    (Position n r) (Value m r) (Proof Digest n r) :=
  (matrixHash Digest m n r).rules.sum (layerHash Digest m n r).rules

/-- The prover of the protocol: the sum of the tree prover of the matrix and the flat prover of
the layers. -/
def prover : Prover (TreeHash (Leaf m n r) Digest) (Root Digest r) (Data m n r)
    (Position n r) (Proof Digest n r) :=
  (Tree.prover Digest (columnEncoding m n r) (matrix n)).sum
    (Flat.prover Digest (layerEncoding Digest m n r))

/-- A simple instance over natural chunks. There is no position, name or
label in the opening. The query selects the decoder. -/
def format [Encodable Digest] : Format Nat (Value m r) (Proof Digest n r) where
  read
    | .inl _ => @Encodable.decode (Column m × List Digest) _
    | .inr i => @Encodable.decode (Pair × Layer n i) _
  write
    | .inl _ => @Encodable.encode (Column m × List Digest) _
    | .inr i => @Encodable.encode (Pair × Layer n i) _
  roundtrip := by
    rintro (_ | i) x
    · exact @Encodable.encodek (Column m × List Digest) _ x
    · exact @Encodable.encodek (Pair × Layer n i) _ x

/-- A decoder for the first commitment and those of the layers. The suffix is
raw plain data even when a coin changes the next queried index. -/
def readAt [Encodable Digest] (_ : Unit) (place : List Nat) (chunk : Nat) :
    Option (Heard Nat (Kind r) (Root Digest r)) :=
  match place.length with
  | 0 => (@Encodable.decode Digest _ chunk).bind fun d =>
    if Encodable.encode d = chunk then some (.oracle (.inl ()) d) else none
  | i + 1 => if h : i < r then
      (@Encodable.decode Digest _ chunk).bind fun d =>
        if Encodable.encode d = chunk then some (.oracle (.inr ⟨i, h⟩) d) else none
    else some (.plain chunk)

/-- The wire word of a heard value: a plain value as itself, a commitment as the code of its
digest. -/
def writeChunk [Encodable Digest] : Heard Nat (Kind r) (Root Digest r) → Nat
  | .plain v => v
  | .oracle (.inl _) d => @Encodable.encode Digest _ d
  | .oracle (.inr _) d => @Encodable.encode Digest _ d

omit [DecidableEq Digest] in
/-- What `readAt` reads from a word, written back by `writeChunk`, is the word. -/
theorem write_read [Encodable Digest] {claim place a msg}
    (accepted : readAt Digest r claim place a = some msg) :
    writeChunk Digest r msg = a := by
  unfold readAt at accepted
  generalize place.length = len at accepted
  cases len with
  | zero =>
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp accepted
    split at h
    · cases h
      assumption
    · cases h
  | succ i =>
    dsimp only at accepted
    split at accepted
    · obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp accepted
      split at h
      · cases h
        assumption
      · cases h
    · cases accepted
      rfl

omit [DecidableEq Digest] in
/-- `readAt` is one-to-one at each place: two words read as one value are one word. -/
theorem injective [Encodable Digest] :
    ∀ claim place a b message, readAt Digest r claim place a = some message →
      readAt Digest r claim place b = some message → a = b := by
  intro claim place a b message h k
  exact (write_read Digest r h).symm.trans (write_read Digest r k)

/-- The compiled hearing of the protocol over wire words, read by `readAt`. -/
def wire [Encodable Digest] (claim : Unit) :=
  Hearing.through (readAt Digest r claim) []
    (((rules Digest m n r).compile (format Digest m n r) (protocol m n r t)).hearing claim)

/-- The reading of `wire` as the compiled hearing, from the one-to-one reader `readAt`. -/
def positional [Encodable Digest] :
    PositionalReading (wire Digest m n r t)
      ((rules Digest m n r).compile (format Digest m n r) (protocol m n r t)).hearing :=
  .ofReader _ (readAt Digest r) (injective Digest r)

/-- The law of the prover: honest openings of `prover` pass the check of `rules`. -/
theorem opens : Opens (rules Digest m n r) (prover Digest m n r) :=
  sum_opens _ _ (Tree.opens Digest (columnEncoding m n r) (matrix n))
    (Flat.opens Digest (layerEncoding Digest m n r) _)

end

end DemonstrandumTests.Theory.Opening.Folding
