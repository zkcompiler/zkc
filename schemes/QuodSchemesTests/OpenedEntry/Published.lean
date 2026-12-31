module

public import Demonstrandum.Statement.Catalogue.Agree
public import DemonstrandumTests.Statement.Published
public import QuodSchemes.OpenedEntry.Published
import Demonstrandum.Statement.Published.Laws
import DemonstrandumTests.Support.KernelRfl
import QuodSchemes.OpenedEntry.Prover
import QuodSchemes.OpenedEntry.Soundness
import QuodSchemes.Record.Instance

/-!
# What is published of the opened entry, and what is not

The library publishes the scheme at the deployment that its text chooses, with a tree of hashes as
the commitment to its message.

**What is said of the two goals of the text.** That they are published says exactly that the
instance is sound, or complete, with the bound that a user reads (`says_sound`, `says_complete`). At
`2 ^ 64` lines and as many queries of the tree's hash this bound is at most `2 ^ -60`
(`at_real_counts`).

**The commitment is in the instance, and not in what the statement says.** The two statements hold
at every reading of the primitive types, since neither the claim nor the witness names one: what the
type is in which the tree says a digest, no statement says. The published ones give it one value,
and to the model it is the digests of 32 bytes (`digests`). So where such a statement says of every
primitive type that the model takes it for the same, it does not hold at the reading of these two,
and holds at the model's (`sound_throughout`, `complete_throughout`). The same verifier in a
deployment that commits otherwise, or commits to nothing, is sound at no relation and no bound
(`refused`).

**The statements are of the two units that the deployment names**, the transport of the line and the
tree. Each is stated here at these two alone (`sound_units`, `complete_units`). With one of the two
alone the deployment does not close, so nothing is said of the instance there.

**What is refused.** A relation that every claim has a witness in, and one in which none has one; a
bound that is not below one where nothing is asked.
-/

namespace QuodSchemesTests.OpenedEntry.Published

open Demonstrandum Quod.Datum QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Published
open DemonstrandumTests.Statement.Published
open QuodLibrary (catalogue)

public section

/-- The relation: the claim is true and each of the four entries is zero. -/
abbrev Zeros (claim : Bool) (entries : Fin 4 → Nat) : Prop :=
  claim = true ∧ ∀ place, entries place = 0

/-- The type of a witness. -/
abbrev vectorOf : GroundTy := .sequence 4 fun _ => .nat

/-- The bound of the published statement. -/
noncomputable abbrev bound (budget : Budget) : ENNReal :=
  (budget key% "line.queries" + 4) *
      (((2 ^ 128 + 1) ^ 3 : Nat) / (2 ^ 384 : Nat) * (1 / (2 ^ 128 : Nat))) +
    (budget key% "entries.queries" + 6) *
      (3 * (budget key% "entries.queries" + 6) + (budget key% "line.queries" * 2 + 2)) *
        (1 / (2 ^ 256 : Nat))

/-- The instance is well formed, and its verifier runs at the scheme's assembly. -/
theorem runs : deployed.RunsAt catalogue .bool assembly :=
  Scheme.runsAt_of_made rfl made meant rfl ⟨rfl, rfl, rfl, rfl⟩

/-- What the deployment in the instance means is what the choices of the text mean. -/
theorem means : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
    some ⟨vocabulary, assembly⟩ := runs.meant

/-! ## What is said of the two goals -/

/-- That the goal of soundness is published says that the instance is sound with the bound that a
user reads, whatever the prover is. -/
theorem says_sound (prover : Resolved) :
    GoalPublished catalogue deployed prover Entry.relation Entry.goals[0] ↔
      deployed.Sound catalogue plainCarriers .bool vectorOf Zeros bound :=
  GoalPublished.sound_iff rfl rfl means rfl computes errorAt_sound

/-- That the goal of completeness is published says that the instance is complete with the prover
and no error. -/
theorem says_complete (prover : Resolved) :
    GoalPublished catalogue deployed prover Entry.relation Entry.goals[1] ↔
      deployed.Complete catalogue prover plainCarriers .bool vectorOf Zeros fun _ => 0 :=
  GoalPublished.complete_iff rfl rfl means rfl computes Prover.errorAt_complete

-- So the two theorems at the digest follow from the goals of the text.
example : Sound catalogue 0xf78b0a59c257694e10184a4fe9c5fb4cee12cc94b9778d0e18a67af0b137a27e
    plainCarriers .bool vectorOf Zeros bound :=
  ⟨_, digest_opening, (says_sound _).mp sound_opening_goal⟩
example : Complete catalogue 0xf78b0a59c257694e10184a4fe9c5fb4cee12cc94b9778d0e18a67af0b137a27e
    0x65ec6581b7e3122624d26f602e9f9c7486fed610e7d47c8c0f5a2e3d0e1cd6c5
    plainCarriers .bool vectorOf Zeros fun _ => 0 :=
  ⟨_, _, digest_opening, prover_number, (says_complete _).mp complete_opening_goal⟩

/-- **The bound at real counts**: at most `2 ^ -60` at `2 ^ 64` lines and as many queries of the
tree's hash. -/
theorem at_real_counts (budget : Budget) (lines : budget key% "line.queries" ≤ 2 ^ 64)
    (hashes : budget key% "entries.queries" ≤ 2 ^ 64) : bound budget ≤ ((2 : ENNReal) ^ 60)⁻¹ := by
  obtain ⟨value, valued, small⟩ := Soundness.error_real budget lines hashes
  exact (Option.some.inj ((errorAt_sound budget).symm.trans valued)).trans_le small

/-! ## The commitment -/

-- What the type of a digest of the tree is to Lean, no statement says.
example (others : Carriers) : deployed.Sound catalogue others .bool vectorOf Zeros bound :=
  sound.at_types trivial fun _ => trivial
example (others : Carriers) :
    deployed.Complete catalogue proverCode others .bool vectorOf Zeros fun _ => 0 :=
  complete.at_types trivial fun _ => trivial

/-- The primitive types of the scheme's model. -/
abbrev carrier : Carriers := assembly.model.interpretation.carrier

/-- The type in which the tree says a digest is to the model the digests of 32 bytes. -/
theorem digests : carrier digestNames.type = QuodLibrary.Digest 32 :=
  (SuppliedType.carriers_here (QuodLibrary.Digest.supplied digestNames 32) [] rfl).symm

/-- **At the model's reading soundness says it of every primitive type**, that of a digest among
them. -/
theorem sound_throughout :
    SoundThroughout catalogue deployed carrier .bool vectorOf Zeros bound :=
  (soundThroughout_iff means).mpr ⟨sound.at_types trivial fun _ => trivial, rfl⟩

/-- **And so does completeness.** -/
theorem complete_throughout :
    CompleteThroughout catalogue deployed proverCode carrier .bool vectorOf Zeros fun _ => 0 :=
  (completeThroughout_iff means).mpr ⟨complete.at_types trivial fun _ => trivial, rfl⟩

/-- The reading of the two that are published is not the model's: a digest has more than one
value. -/
theorem plain_ne_carrier : plainCarriers ≠ carrier := fun all => by
  have same : Unit = QuodLibrary.Digest 32 := (congrFun all digestNames.type).trans digests
  have one : Subsingleton (QuodLibrary.Digest 32) := same ▸ inferInstance
  exact absurd (congrFun (one.elim (fun _ => 0) fun _ => 1) 0) (by decide)

-- So at that reading neither holds, at any bound.
example (bound : Budget → ENNReal) :
    ¬ SoundThroughout catalogue deployed plainCarriers .bool vectorOf Zeros bound :=
  fun holds => plain_ne_carrier ((soundThroughout_iff means).mp holds).2
example (bound : Budget → ENNReal) :
    ¬ CompleteThroughout catalogue deployed proverCode plainCarriers .bool vectorOf Zeros bound :=
  fun holds => plain_ne_carrier ((completeThroughout_iff means).mp holds).2

/-- The instance with other commitments in its deployment, closed at the library's catalogue, where
this closes. -/
def committing (commitments : List CommitmentUse) : Option Quod.Datum.Instance :=
  ({ choices with commitments }.close catalogue.records 3).map fun deployment =>
    { deployed with deployment }

/-- The commitments that are tried: the tree of the text; the library's flat hash, the payload in
the clear and a tree with digests of 16 bytes in its place; and none. -/
def tried : List (List CommitmentUse) :=
  [[treeUse], [{ treeUse with unit := QuodLibrary.Flat.record.name }],
    [⟨treeUse.kind, QuodLibrary.Clear.record.name, [], []⟩], [{ treeUse with arguments := [16] }],
    []]

/-- Each of these deployments closes, and with that of the text alone the instance is well
formed. -/
theorem formed_alone : tried.map (fun commitments => (committing commitments).map
    (·.wellFormed catalogue)) = [some true, some false, some false, some false, some false] := by
  decide +kernel

/-- **Nothing is published of the verifier in a deployment that commits otherwise.** -/
theorem refused {commitments : List CommitmentUse} (other : commitments ∈ tried.tail)
    {whole : Quod.Datum.Instance} (made : committing commitments = some whole) (types : Carriers)
    (claim witness : GroundTy) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) : ¬ whole.Sound catalogue types claim witness relation bound := by
  refine Instance.not_sound_of_refused ?_
  have all : ∀ commitments ∈ tried.tail, ((committing commitments).map
      (·.wellFormed catalogue)) = some false := by decide +kernel
  simpa [made] using all commitments other

/-! ## The pins -/

-- The pins of the instance are of the units of its model: what the transport declares at slots of
-- 32 bytes and blocks of three coins, and what the tree declares at digests of 32 bytes under the
-- key of the kind.
example : deployed.deployment.pins.map (·.declarations) =
    [(QuodLibrary.Transport.declarations slot 3).digest,
      (QuodLibrary.HashTree.declarations entries.key digest).digest] :=
  Quod.Datum.Instance.pinned runs.formed runs.meant

/-! ## The two units alone -/

/-- The transport of the line, and the tree of hashes. -/
def lineWithTree : Demonstrandum.Catalogue :=
  [QuodLibrary.Transport.unit, QuodLibrary.HashTree.unit]

/-- The library has these two units under the names that the deployment has. -/
theorem agree : Catalogue.Agree catalogue lineWithTree deployed.deployment.choices.all := by
  rw [show deployed.deployment.choices.all = [lineUse, treeUse.use] by decide +kernel,
    Catalogue.Agree, List.forall_mem_cons, List.forall_mem_singleton]
  exact ⟨rfl, rfl⟩

/-- **The statement of soundness, at these two units alone.** -/
theorem sound_units : Sound lineWithTree
    0xf78b0a59c257694e10184a4fe9c5fb4cee12cc94b9778d0e18a67af0b137a27e
    plainCarriers .bool vectorOf Zeros bound :=
  ⟨deployed, digest_opening, Published.sound.at_units agree⟩

/-- **The statement of completeness, at these two units alone.** -/
theorem complete_units : Complete lineWithTree
    0xf78b0a59c257694e10184a4fe9c5fb4cee12cc94b9778d0e18a67af0b137a27e
    0x65ec6581b7e3122624d26f602e9f9c7486fed610e7d47c8c0f5a2e3d0e1cd6c5
    plainCarriers .bool vectorOf Zeros fun _ => 0 :=
  ⟨deployed, proverCode, digest_opening, prover_number, Published.complete.at_units agree⟩

-- And back: what holds at these two units holds at the library's catalogue, since the two agree in
-- both directions.
example {types : Carriers} {claim witness : GroundTy} {relation : Relates types claim witness}
    {bound : Budget → ENNReal}
    (holds : deployed.Sound lineWithTree types claim witness relation bound) :
    deployed.Sound catalogue types claim witness relation bound := holds.at_units agree.symm

-- With one of the two alone the library does not agree,
example (unit : CatalogueUnit) (one : unit ∈ lineWithTree) :
    ¬ Catalogue.Agree catalogue [unit] deployed.deployment.choices.all := by
  intro agree
  rcases List.mem_pair.mp one with rfl | rfl
  · exact absurd (congrArg Option.isSome (agree treeUse.use (by decide +kernel)))
      (by decide +kernel)
  · exact absurd (congrArg Option.isSome (agree lineUse (by decide +kernel))) (by decide +kernel)

-- and the deployment does not close, so the instance is not sound there, and not complete with any
-- prover.
example (unit : CatalogueUnit) (one : unit ∈ lineWithTree) (prover : Resolved) (types : Carriers)
    (claim witness : GroundTy) (relation : Relates types claim witness) (bound : Budget → ENNReal) :
    ¬ deployed.Sound [unit] types claim witness relation bound ∧
      ¬ deployed.Complete [unit] prover types claim witness relation bound := by
  have refused : deployed.wellFormed [unit] = false := by
    rcases List.mem_pair.mp one with rfl | rfl <;> decide +kernel
  exact ⟨Instance.not_sound_of_refused refused, Instance.not_complete_of_refused refused⟩

/-! ## Relations and bounds that are refused -/

-- Where every claim has a witness no claim is false, and where none has one no claim is proved.
example (bound : Budget → ENNReal) : ¬ deployed.Sound catalogue plainCarriers .bool vectorOf
    (fun _ _ => True) bound :=
  fun holds => holds.unrelated.elim fun _ none => none (fun _ => (0 : Nat)) trivial
example (bound : Budget → ENNReal) : ¬ deployed.Complete catalogue proverCode plainCarriers .bool
    vectorOf (fun _ _ => False) bound :=
  fun holds => holds.related.elim fun _ some => some.elim fun _ => id
-- A bound of one says nothing, and is no bound of a statement.
example : ¬ deployed.Sound catalogue plainCarriers .bool vectorOf Zeros fun _ => 1 :=
  fun holds => lt_irrefl _ holds.below
example : ¬ deployed.Complete catalogue proverCode plainCarriers .bool vectorOf Zeros fun _ => 1 :=
  fun holds => lt_irrefl _ holds.below

end

end QuodSchemesTests.OpenedEntry.Published
