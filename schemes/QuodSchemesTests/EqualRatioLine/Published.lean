module

public import Demonstrandum.Statement.Catalogue.Agree
public import DemonstrandumTests.Statement.Published
public import QuodSchemes.EqualRatioLine.Published
public import QuodSchemesTests.EqualRatioLine.Runs
import Demonstrandum.Statement.Published.Laws

/-!
# What is published of equal ratio over the line, at a field of 31 bits

The two statements over the integers modulo `2 ^ 31 - 1`, each in four bytes, at a slot of 8 bytes.
Each names the instance by its digest. That the number is a prime is a theorem here
(`QuodLibrary.Arithmetic.Primes.mersenne_prime`), so the statements have no premise.

**The statement tells the field that the digest names.** The instance is sound and complete over no
other: not where the primitive type is said to be the integers modulo another number, whatever the
relation and the bound are, since the claim names this type. What the statement takes every other
primitive type for makes no difference. And at its own field a relation that every claim has a
witness in is refused, as is a bound that is not below one.

**The statements are of the two units that the deployment names.** Each is stated here at these two
alone, with nothing of the library's other units in it. With one of the two alone the deployment
does not close, so nothing is said of the instance there.

**What the library publishes modulo `2 ^ 255 - 19` holds of every primitive type.** The reading of
these two statements is the model's at every key, so they hold too where they say it of all of them
(`sound_throughout`, `complete_throughout`).
-/

namespace QuodSchemesTests.EqualRatioLine.Published

open Demonstrandum Quod.Datum QuodSchemes.EqualRatioLine
open DemonstrandumTests.Statement.Published
open QuodSchemes.EqualRatioLine.Published (Ratio decided_wide takes_p25519)
open QuodLibrary.Arithmetic (carrier)
open QuodLibraryTests.Primes (small)

public section

/-- The type of a field element. -/
abbrev one : GroundTy := .primitive key% "field"

/-- The type of a claim. -/
abbrev four : GroundTy := .tuple [one, one, one, one]

/-- The arithmetic unit takes the prime of 31 bits in four bytes. -/
theorem takes : QuodLibrary.Arithmetic.Takes small 4 := by decide +kernel

/-! ## The statements -/

/-- The digest of the generated verifier at a slot of 8 bytes. -/
theorem verifier_number : (verifierCode 8).digestNumber =
    ⟨0x685ce2624b369be8d8bf0a338c4aae84bdef6bdc9c7c39ef2e91fd899a9131eb, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The digest of the generated prover at a slot of 8 bytes. -/
theorem prover_number : (proverCode 8).digestNumber =
    ⟨0xb5d7ac1d89f77a904115041f867b218bd8ce7da998b2570f6c74f541f57a8921, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The digest of the instance. -/
theorem digest_small : (deployed 8 small 4).digest =
    0x10791808d84a7d3fcaa5e7437082d0866970460a8ddcb40cc7c66704923628b5 := by
  rw [Quod.Datum.Instance.digest, Quod.Datum.Instance.record, deployed, verifier_number]
  decide +kernel

/-- **Soundness of equal ratio over the line** modulo `2 ^ 31 - 1`: a player that hashes `q` lines
makes the verifier accept a claim with no witness with a chance of at most
`(q + 1) * (1 + 1 / 16 ^ 8) / (2 ^ 31 - 1)`. -/
theorem sound_small : Sound QuodLibrary.catalogue
    0x10791808d84a7d3fcaa5e7437082d0866970460a8ddcb40cc7c66704923628b5
    (carrier (ZMod (2 ^ 31 - 1))) four one (Ratio (ZMod (2 ^ 31 - 1)))
    fun budget => (budget key% "line.queries" + 1) *
      ((16 ^ 8 + 1 : Nat) / (16 ^ 8 : Nat) * (1 / (2 ^ 31 - 1 : Nat))) :=
  ⟨deployed 8 small 4, digest_small, Published.sound narrow (by decide) takes (by decide +kernel)⟩

/-- **Completeness of equal ratio over the line** modulo `2 ^ 31 - 1`: the verifier always accepts
what the prover gives of a claim and its witness. -/
theorem complete_small : Complete QuodLibrary.catalogue
    0x10791808d84a7d3fcaa5e7437082d0866970460a8ddcb40cc7c66704923628b5
    0xb5d7ac1d89f77a904115041f867b218bd8ce7da998b2570f6c74f541f57a8921
    (carrier (ZMod (2 ^ 31 - 1))) four one (Ratio (ZMod (2 ^ 31 - 1))) fun _ => 0 :=
  ⟨deployed 8 small 4, proverCode 8, digest_small, prover_number,
    Published.complete narrow (by decide) takes (by decide +kernel)⟩

/-! ## At the two units that the deployment names -/

/-- The units of a line over a field, of all those of the library. -/
@[expose] def lineOverField : Demonstrandum.Catalogue :=
  [QuodLibrary.Transport.unit, QuodLibrary.Arithmetic.unit]

/-- The library has these units under the names that the deployment uses. -/
theorem agree : Catalogue.Agree QuodLibrary.catalogue lineOverField
    (deployed 8 small 4).deployment.choices.all := by
  rw [show (deployed 8 small 4).deployment.choices.all = [lineUse 8, fieldUse small 4] from rfl,
    Catalogue.Agree, List.forall_mem_cons, List.forall_mem_singleton]
  exact ⟨rfl, rfl⟩

/-- **The statement of soundness, at these two units alone.** -/
theorem sound_units : Sound lineOverField
    0x10791808d84a7d3fcaa5e7437082d0866970460a8ddcb40cc7c66704923628b5
    (carrier (ZMod (2 ^ 31 - 1))) four one (Ratio (ZMod (2 ^ 31 - 1)))
    fun budget => (budget key% "line.queries" + 1) *
      ((16 ^ 8 + 1 : Nat) / (16 ^ 8 : Nat) * (1 / (2 ^ 31 - 1 : Nat))) :=
  ⟨deployed 8 small 4, digest_small,
    (Published.sound narrow (by decide) takes (by decide +kernel)).at_units agree⟩

/-- **The statement of completeness, at these two units alone.** -/
theorem complete_units : Complete lineOverField
    0x10791808d84a7d3fcaa5e7437082d0866970460a8ddcb40cc7c66704923628b5
    0xb5d7ac1d89f77a904115041f867b218bd8ce7da998b2570f6c74f541f57a8921
    (carrier (ZMod (2 ^ 31 - 1))) four one (Ratio (ZMod (2 ^ 31 - 1))) fun _ => 0 :=
  ⟨deployed 8 small 4, proverCode 8, digest_small, prover_number,
    (Published.complete narrow (by decide) takes (by decide +kernel)).at_units agree⟩

-- And back: what holds at these two units holds at the library's catalogue, since the two agree in
-- both directions.
example {types : Carriers} {claim witness : GroundTy} {relation : Relates types claim witness}
    {bound : Budget → ENNReal}
    (holds : (deployed 8 small 4).Sound lineOverField types claim witness relation bound) :
    (deployed 8 small 4).Sound QuodLibrary.catalogue types claim witness relation bound :=
  holds.at_units agree.symm

-- With one of the two alone the library does not agree. The instance is not sound there, and not
-- complete with any prover, at any relation and any bound.
example (unit : CatalogueUnit) (one : unit ∈ lineOverField) :
    ¬ Catalogue.Agree QuodLibrary.catalogue [unit]
      (deployed 8 small 4).deployment.choices.all := by
  intro agree
  rcases List.mem_pair.mp one with rfl | rfl
  · exact absurd (congrArg Option.isSome (agree (fieldUse small 4) (by decide +kernel)))
      (by decide +kernel)
  · exact absurd (congrArg Option.isSome (agree (lineUse 8) (by decide +kernel)))
      (by decide +kernel)
example (unit : CatalogueUnit) (one : unit ∈ lineOverField) (prover : Resolved)
    (claim witness : GroundTy) (types : Carriers) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) :
    ¬ (deployed 8 small 4).Sound [unit] types claim witness relation bound ∧
      ¬ (deployed 8 small 4).Complete [unit] prover types claim witness relation bound := by
  have refused : (deployed 8 small 4).wellFormed [unit] = false := by
    rcases List.mem_pair.mp one with rfl | rfl <;> decide +kernel
  exact ⟨Instance.not_sound_of_refused refused, Instance.not_complete_of_refused refused⟩

/-! ## The field that a statement tells -/

/-- A statement and the model have one type for each primitive type that the claim names, so the
field is told by its number. -/
theorem same_field {modulus other bytes : Nat} [NeZero modulus] [Fact modulus.Prime]
    (inside : QuodLibrary.Arithmetic.Takes modulus bytes) (same : AgreeOn (carrier (ZMod other))
      (deployedAssembly inside narrow).model.interpretation.carrier four) :
    other = modulus := by
  have here : ZMod other = ZMod modulus := same.1
  simpa using congrArg Nat.card here

/-- The claim of every statement about the instance is of four elements of the field. -/
theorem claims {claim : GroundTy}
    (runs : (deployed 8 small 4).RunsAt QuodLibrary.catalogue claim
      (deployedAssembly takes narrow)) : claim = four := by
  have taken : [.bytes, four, .bytes] = [.bytes, claim, .bytes] := runs.verifies.2.2.1
  simpa using taken.symm

/-- **Where the statement of soundness takes the field for another it does not hold**, at any
relation and any bound. The claim alone refuses it: the witness is of any type. -/
theorem elsewhere {other : Nat} (apart : other ≠ small) (claim witness : GroundTy)
    (relation : Relates (carrier (ZMod other)) claim witness) (bound : Budget → ENNReal) :
    ¬ (deployed 8 small 4).Sound QuodLibrary.catalogue (carrier (ZMod other)) claim witness relation
      bound := fun holds => by
  obtain ⟨runs, _, ⟨same, -⟩, -⟩ := holds.at_meant (meant takes narrow (by decide))
  exact apart (same_field takes (claims runs ▸ same))

-- The statement of this instance with another field in it, and one whose witness names no primitive
-- type.
example {other : Nat} (apart : other ≠ small) (bound : Budget → ENNReal) :
    ¬ (deployed 8 small 4).Sound QuodLibrary.catalogue (carrier (ZMod other)) four one
      (Ratio (ZMod other)) bound := elsewhere apart _ _ _ _
example {other : Nat} (apart : other ≠ small) (bound : Budget → ENNReal) :
    ¬ (deployed 8 small 4).Sound QuodLibrary.catalogue (carrier (ZMod other)) four .bool
      (fun stated _ => ∃ known, Ratio (ZMod other) stated known) bound := elsewhere apart _ _ _ _

-- Completeness is refused there too.
example {other : Nat} (apart : other ≠ small) (prover : Resolved) (claim witness : GroundTy)
    (relation : Relates (carrier (ZMod other)) claim witness) (bound : Budget → ENNReal) :
    ¬ (deployed 8 small 4).Complete QuodLibrary.catalogue prover (carrier (ZMod other)) claim
      witness relation bound := fun holds => by
  obtain ⟨runs, -, _, ⟨same, -⟩, -⟩ := holds.at_meant (meant takes narrow (by decide))
  exact apart (same_field takes (claims runs ▸ same))

-- What a statement takes another primitive type for says nothing: the same statement holds at every
-- reading that gives the type of a field element this field.
example (others : Carriers) (same : ZMod small = others key% "field") :
    (deployed 8 small 4).Sound QuodLibrary.catalogue others four one
      (fun stated known => Ratio (ZMod small)
        (cast (AgreeOn.el_eq (types := carrier (ZMod small)) (others := others) (type := four)
          ⟨same, same, same, same, trivial⟩).symm stated) (cast same.symm known))
      fun budget => (budget key% "line.queries" + 1) *
        ((16 ^ 8 + 1 : Nat) / (16 ^ 8 : Nat) * (1 / (small : Nat))) :=
  (Published.sound narrow (by decide) takes (by decide +kernel)).at_types
    ⟨same, same, same, same, trivial⟩ same

/-! ## At every primitive type -/

open QuodLibrary.Arithmetic.Primes (p25519) in
/-- **The published soundness says it of every primitive type too**: its reading gives each the type
that the model gives it, by definition. -/
theorem sound_throughout : SoundThroughout QuodLibrary.catalogue (deployed 64 p25519 32)
    (carrier (ZMod (2 ^ 255 - 19))) four one (Ratio (ZMod (2 ^ 255 - 19)))
    fun budget => (budget key% "line.queries" + 1) *
      ((16 ^ 64 + 1 : Nat) / (16 ^ 64 : Nat) * (1 / (2 ^ 255 - 19 : Nat))) :=
  (soundThroughout_iff (meant takes_p25519 decided_wide (by decide))).mpr
    ⟨Published.sound decided_wide (by decide) takes_p25519 (by decide +kernel), rfl⟩

open QuodLibrary.Arithmetic.Primes (p25519) in
/-- **And so does the published completeness.** -/
theorem complete_throughout : CompleteThroughout QuodLibrary.catalogue (deployed 64 p25519 32)
    (proverCode 64) (carrier (ZMod (2 ^ 255 - 19))) four one (Ratio (ZMod (2 ^ 255 - 19)))
    fun _ => 0 :=
  (completeThroughout_iff (meant takes_p25519 decided_wide (by decide))).mpr
    ⟨Published.complete decided_wide (by decide) takes_p25519 (by decide +kernel), rfl⟩

/-! ## The relation and the bound -/

-- A relation in which every claim has a witness, and a bound of one.
example (bound : Budget → ENNReal) : ¬ (deployed 8 small 4).Sound QuodLibrary.catalogue
    (carrier (ZMod small)) four one (fun _ _ => True) bound := fun holds => by
  obtain ⟨_, none⟩ := holds.unrelated
  exact none (0 : ZMod small) trivial
example : ¬ (deployed 8 small 4).Sound QuodLibrary.catalogue (carrier (ZMod small)) four one
    (Ratio (ZMod small)) fun _ => 1 := fun holds => lt_irrefl _ holds.below

/-! ## The pins -/

-- The pins of the instance are of the units of its model: what the transport declares at the slot,
-- and what the arithmetic of a field declares.
example : (deployed 8 small 4).deployment.pins.map (·.declarations) =
    [(QuodLibrary.Transport.declarations 8 1).digest, QuodLibrary.Arithmetic.declarations.digest] :=
  Quod.Datum.Instance.pinned (formed narrow (by decide) (by decide) takes)
    (meant takes narrow (by decide))

-- So what bears a digest of these is what the unit declares, or what was hashed for the two
-- collides.
example (other : UnitData)
    (same : other.digest = QuodLibrary.Arithmetic.declarations.digest) :
    (other.owned = QuodLibrary.Arithmetic.declarations.owned ∧
      other.fragment = QuodLibrary.Arithmetic.declarations.fragment) ∨
      Sha256.Collide (partInput 5 other.writeDeclarations)
        (partInput 5 QuodLibrary.Arithmetic.declarations.writeDeclarations) :=
  UnitData.eq_or_collide same

end

end QuodSchemesTests.EqualRatioLine.Published
