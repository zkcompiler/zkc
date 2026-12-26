module

public import DemonstrandumTests.Theory.Opening.Folding

/-!
# The bounds of two hashes, the route of the folding protocol, and repeated occurrences

The provider's game of two hashes summed has the sum of their losses (`Hash.loss`) as its bound:
over one random function, all of whose queries are counted by one key (`sharedBound`, from
`Rules.shared`), and over two independent random functions, possibly with different digests,
each counted by its own key (`independentBound`, from `Rules.separate` and
`Rules.independent`).

At the folding protocol (`Folding`), the game over the wire with the line `line` (`source`) has
a route to the protocol's ideal game at the read of its rules (`idealGame`) and the provider's
game (`providerGame`), by `Rules.transfer` at the extractors of the two parts and the bounds of
the protocol (`transfer`). The game over the compiled hearing itself, each message read as itself,
has a route to the game of the compiled interaction (`itself`, by `Rules.wireRoute`). The
provider's game is bounded by the losses of the tree and of the flat hash, of weights three and one
(`providerBound`, from `Tree.sound` and `Flat.sound`). So any route from the ideal game to targets
gives a route from the wire game to the same targets (`deployed`, by `deploy` with a certificate
that has no problems). No statement of proximity about folding is part of it.

At a decision that asks one query twice (`Occurrences.two`), the run of the opening phase
records both occurrences with their replies, which need not agree (`Occurrences.heard`). Where
the label extracts, two different replies at one query break the rules at any table of what was
seen, since one of them differs from every read of the extracted payload
(`Occurrences.disagree`).
-/

namespace DemonstrandumTests.Theory.Opening

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp

@[expose] public section

section Joint

variable {L R Q D U G : Type} {Y I V E : L → Type} {Z J W F : R → Type}
  [DecidableEq L] [DecidableEq R] [DecidableEq Q] [DecidableEq D] [Fintype D] [SampleableType D]
  [DecidableEq U] [DecidableEq G] [Fintype G] [SampleableType G]
  (first : Hash Q D Y I V E) (key : Key) (count work : Nat)

omit [DecidableEq U] [DecidableEq G] [Fintype G] [SampleableType G] in
/-- One random function, with all of its queries counted by one key. -/
theorem sharedBound (second : Hash Q D Z J W F) (a : first.Sound) (b : second.Sound) :
    ((first.rules.sum second.rules).game (Sum.elim first.tariff second.tariff) count work
      (Q →ₒ D).randomOracle ∅ (Hashed.classes Q key)).bounded (fun budget =>
        Hash.loss D key first.weight count work budget +
        Hash.loss D key second.weight count work budget) :=
  (first.rules.shared second.rules first.tariff second.tariff count work
    (Hashed.classes Q key)).bounded (first.bounded a key count work)
      (second.bounded b key count work)

/-- Two independent random functions, possibly with different digest types. -/
theorem independentBound (second : Hash U G Z J W F) (otherKey : Key)
    (a : first.Sound) (b : second.Sound) :
    ((first.rules.separate second.rules).game (Sum.elim first.tariff second.tariff) count work
      ((Q →ₒ D) + (U →ₒ G)).randomOracle ∅
      (twoClasses (Hashed.classes Q key) (Hashed.classes U otherKey))).bounded (fun budget =>
        Hash.loss D key first.weight count work budget +
        Hash.loss G otherKey second.weight count work budget) :=
  (first.rules.independent second.rules first.tariff second.tariff count work
    (Hashed.classes Q key) (Hashed.classes U otherKey)).bounded
    (first.bounded a key count work) (second.bounded b otherKey count work)

end Joint

namespace Folding

/-- The line of the folding protocol: the claim and the heard numbers, written as themselves. -/
def line : Line Unit Nat (Unit × List Nat) := ⟨id, some, fun _ => rfl, by intros; simp_all⟩

variable (Digest : Type) [DecidableEq Digest] [Fintype Digest] [SampleableType Digest]
  [Encodable Digest] (m n r t : Nat) (key : Key) (valid : Unit → Prop)

/-- The count of the folding decision: `r + 1` queries at each of `t` samples. -/
abbrev count (r t : Nat) := t * (r + 1)
/-- The work of the folding decision: `n + 1 + r` at each of `t` samples. -/
abbrev work (n r t : Nat) := t * (n + 1 + r)
/-- The hash of the folding rules (`TreeHash`) at the leaves of the matrix and of the layers. -/
abbrev family (m n r : Nat) (Digest : Type) := TreeHash (Leaf m n r) Digest

/-- The ideal game of the folding protocol at the read of its rules. -/
noncomputable def idealGame := (protocol m n r t).idealGame (Root Digest r)
  (rules Digest m n r).read (Drawing.oneCoin (Seed n t)) valid

/-- The game of the folding protocol over the wire, at the line `line`. -/
noncomputable def source :=
  (rules Digest m n r).overWire (Drawing.oneCoin (Seed n t)) (family m n r Digest).randomOracle ∅
    (Hashed.classes _ key) valid (wire Digest m n r t) line

/-- The provider's game of the folding rules at the count and the work of the protocol. -/
noncomputable def providerGame :=
  (rules Digest m n r).game (tariff n r) (count r t) (work n r t)
    (family m n r Digest).randomOracle ∅ (Hashed.classes _ key)

/-- The route from the game over the wire to the ideal game and the provider's game
(`Rules.transfer`). -/
noncomputable def transfer :
    Route (source Digest m n r t key valid)
      [idealGame Digest m n r t valid, providerGame Digest m n r t key] :=
  (rules Digest m n r).transfer (format Digest m n r) (protocol m n r t)
    (Drawing.oneCoin (Seed n t)) (family m n r Digest).randomOracle ∅ (Hashed.classes _ key) valid
    (fun | .inl l => (matrixHash Digest m n r).extract l
         | .inr i => (layerHash Digest m n r).extract i)
    (tariff n r) (r + 2) (count r t) (work n r t) (wire Digest m n r t) line
    (positional Digest m n r t) (by rintro (_ | i) <;> rfl)
    (fun _ => (bounds m n r t).2.1) (bounds m n r t).1

/-- The route from the game over the compiled hearing itself, at any line of what it hears, to the
game of the compiled interaction: `Rules.wireRoute` at the reading of each message as itself. -/
noncomputable def itself {Bytes : Type} [DecidableEq Bytes]
    (heard : Line Unit (Heard Nat (Unit ⊕ Fin r) (Root Digest r)) Bytes) :
    Route ((rules Digest m n r).overWire (Drawing.oneCoin (Seed n t))
        (family m n r Digest).randomOracle ∅ (Hashed.classes _ key) valid
        ((rules Digest m n r).compile (format Digest m n r) (protocol m n r t)).hearing heard)
      [(rules Digest m n r).committed (format Digest m n r) (protocol m n r t)
        (Drawing.oneCoin (Seed n t)) (family m n r Digest).randomOracle ∅ (Hashed.classes _ key)
        valid] :=
  (rules Digest m n r).wireRoute (format Digest m n r) (protocol m n r t)
    (Drawing.oneCoin (Seed n t)) (family m n r Digest).randomOracle ∅ (Hashed.classes _ key) valid
    _ heard (.self _)

omit [Encodable Digest] in
/-- The provider's game of the folding rules is bounded by the losses of the tree hash and of
the flat hash, of weights three and one. -/
theorem providerBound :
    (providerGame Digest m n r t key).bounded (fun budget =>
      Hash.loss Digest key 3 (count r t) (work n r t) budget +
      Hash.loss Digest key 1 (count r t) (work n r t) budget) :=
  sharedBound (matrixHash Digest m n r) key (count r t) (work n r t) (layerHash Digest m n r)
    (Tree.sound Digest (columnEncoding m n r) (matrix n))
    (Flat.sound Digest (layerEncoding Digest m n r) _)

/-- This is the generic connection to author evidence. No proximity result
about folding is part of this example. -/
noncomputable def deployed {targets : List Game}
    (evidence : Route (idealGame Digest m n r t valid) targets) :
    Route (source Digest m n r t key valid) targets := by
  simpa using deploy (transfer Digest m n r t key valid) evidence
    ⟨[], Route.ofBounded (providerBound Digest m n r t key)⟩

end Folding

namespace Occurrences

/-- A reply of one bit at the one label. -/
abbrev BoolValue := fun _ : Unit => Bool
/-- The type with one value, at the one label. -/
abbrev One := fun _ : Unit => Unit

/-- A decision that asks one query twice and returns both replies. -/
def two : OracleComp (Queries Unit One One BoolValue) (Option (Bool × Bool)) := do
  let first ← liftM ((Queries Unit One One BoolValue).query ⟨(), (), ()⟩)
  let second ← liftM ((Queries Unit One One BoolValue).query ⟨(), (), ()⟩)
  pure (some (first, second))

/-- The format that reads a bit as itself, with no evidence. -/
def chunks : Format Bool BoolValue One :=
  ⟨fun _ x => some (x, ()), fun _ pair => pair.1, by rintro _ ⟨_, _⟩; rfl⟩

/-- The assertion of a bit at the one label. -/
def offer (x : Bool) : Assertion One One BoolValue One := ⟨(), (), (), x, ()⟩

/-- The two occurrences need not agree, including when the check accepts both. -/
theorem heard (x y : Bool) :
    (driveDecision (Coin := fun _ : Unit => Unit) chunks two).advance
      [.heard (.plain x), .heard (.plain y)] =
        some (.done ((x, y), [offer x, offer y])) := rfl

/-- One of two different answers disagrees with every extracted reading. -/
theorem disagree {ι : Type} {prim : OracleSpec.{0, 0} ι}
    (P : Rules prim One BoolValue One BoolValue One)
    (extract : Unit → QueryLog prim → Bool) (held : P.holding () = .extracts extract)
    (seen : Seen prim Unit One) (x y : Bool) (different : x ≠ y) :
    P.Broken seen [offer x, offer y] := by
  by_cases same : x = P.read () (extract () (seen.logOf ⟨(), ()⟩)) ()
  · exact Or.inl ⟨(), (), (), y, (), by simp [offer], extract, held,
      fun equal => different (same.trans equal.symm)⟩
  · exact Or.inl ⟨(), (), (), x, (), by simp [offer], extract, held, same⟩

end Occurrences

end

end DemonstrandumTests.Theory.Opening
