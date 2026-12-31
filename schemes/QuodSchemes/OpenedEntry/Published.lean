module

public import Demonstrandum.Publication.Goal
public import Demonstrandum.Statement.Published
public import QuodLibrary.Catalogue
public import QuodSchemes.OpenedEntry.Instance
import QuodSchemes.OpenedEntry.Prover
import QuodSchemes.OpenedEntry.Soundness
import QuodSchemes.Record.Instance

/-!
# What is published of the opened entry

`sound_opening` and `complete_opening` are what a user of the verifier reads. Each names the
instance by its digest, and says the types of a claim and of a witness, the relation and the bound;
`Demonstrandum.Statement.Published` says what they mean.

A claim is a Boolean, and a witness is four naturals. The two are related where the claim is true
and each of the four is zero. The proof holds the root of a tree of hashes over the four, the
answer at one position and the two siblings on its way to the root, so it is as short for naturals
of any size as the entry that is opened.

Soundness bounds the chance that the verifier accepts the false claim, by the two hashes that a
player asks: the lines (`line.queries`) and the leaves and nodes of the tree (`entries.queries`).
The first term is a guess of the natural below `2 ^ 128` that the verifier draws, at each line
hashed and four more, times the bias of a block of three slots. The second is the loss of the tree
over digests of 32 bytes, quadratic in the queries of its hash and with one term for each root that
the lines can hold. For a player of at most `2 ^ 64` queries of each hash the bound is at most
`2 ^ -60` (`Soundness.error_real`), and it ends near `2 ^ 128` lines or queries of the tree's hash.
The two hashes are independent random functions here, and the deployment names one function for
both. Completeness says that what the generated prover gives of the true claim and four zeros is
always accepted.

**A commitment is behind the verifier, and the statement does not mention it.** Which unit commits
to the four naturals, at what digests, and that it does so under the kind that the text declares,
stands in the instance, which the digest names. The statement of soundness is over the check of the
tree and over none of what a prover runs of it.

They follow from the scheme's goals (`Soundness.sound_holds`, `Prover.complete_holds`), and are the
goals of the text `opened_entry.quod` (`sound_opening_goal`, `complete_opening_goal`): the relation
is the one that the scheme's code computes, and the bound is the value of the goal's error.
-/

namespace QuodSchemes.OpenedEntry.Published

open Demonstrandum Quod.Datum

public section

/-! ## At the instance -/

/-- What the instance and the scheme at its assembly and its deployment have in common. -/
theorem publishes : Publishes assembly overLine scheme QuodLibrary.catalogue deployed
    (types := plainCarriers) (claim := .bool) (witness := .sequence 4 fun _ => .nat)
    fun claim (entries : Fin 4 → Nat) => claim = true ∧ ∀ place, entries place = 0 :=
  overLine_chosen ▸ Scheme.publishes_of_made rfl made meant rfl ⟨rfl, rfl, rfl, rfl⟩ computes

set_option exponentiation.threshold 400 in
/-- The error of the goal of soundness at a budget. -/
theorem errorAt_sound (budget : Budget) : errorAt [] budget [] goal.error =
    some ((budget key% "line.queries" + 4) *
        (((2 ^ 128 + 1) ^ 3 : Nat) / (2 ^ 384 : Nat) * (1 / (2 ^ 128 : Nat))) +
      (budget key% "entries.queries" + 6) *
        (3 * (budget key% "entries.queries" + 6) + (budget key% "line.queries" * 2 + 2)) *
          (1 / (2 ^ 256 : Nat)) : ENNReal) := by
  rw [Soundness.errorAt_goal, Soundness.errorValue, Soundness.errorOf, Soundness.errorWith,
    Soundness.blockRatio, Soundness.digests, one_div ((2 ^ 256 : Nat) : ENNReal)]
  rfl

/-- The bound of soundness for a player that asks nothing is below one. -/
theorem nothing_below :
    ((0 : Nat) + 4 : ENNReal) *
        (((2 ^ 128 + 1) ^ 3 : Nat) / (2 ^ 384 : Nat) * (1 / (2 ^ 128 : Nat))) +
      ((0 : Nat) + 6) * (3 * ((0 : Nat) + 6) + ((0 : Nat) * 2 + 2)) * (1 / (2 ^ 256 : Nat)) < 1 :=
  (Option.some.inj ((errorAt_sound fun _ => 0).symm.trans (Soundness.errorAt_goal _))).trans_lt <|
    ((Soundness.errorWith_mono _ _ _ (Nat.zero_le _) (Nat.zero_le _)).trans
      Soundness.errorOf_real).trans_lt (ENNReal.inv_lt_one.mpr (by norm_num))

/-- **Soundness of the instance**: a guess of the natural at each line hashed and four more, and the
loss of the tree. -/
theorem sound : deployed.Sound QuodLibrary.catalogue plainCarriers .bool
    (.sequence 4 fun _ => .nat)
    (fun claim (entries : Fin 4 → Nat) => claim = true ∧ ∀ place, entries place = 0)
    fun budget =>
      (budget key% "line.queries" + 4) *
          (((2 ^ 128 + 1) ^ 3 : Nat) / (2 ^ 384 : Nat) * (1 / (2 ^ 128 : Nat))) +
        (budget key% "entries.queries" + 6) *
          (3 * (budget key% "entries.queries" + 6) + (budget key% "line.queries" * 2 + 2)) *
            (1 / (2 ^ 256 : Nat)) :=
  publishes.sound Soundness.sound_holds.admitted Soundness.sound_holds.covered
    Soundness.sound_holds.holds rfl errorAt_sound
    ⟨false, fun _ related => Bool.false_ne_true related.1⟩ nothing_below

/-- **Completeness of the instance and its generated prover**, with no error. -/
theorem complete : deployed.Complete QuodLibrary.catalogue proverCode plainCarriers .bool
    (.sequence 4 fun _ => .nat)
    (fun claim (entries : Fin 4 → Nat) => claim = true ∧ ∀ place, entries place = 0) fun _ => 0 :=
  publishes.complete Prover.complete_holds.admitted Prover.complete_holds.covered
    Prover.complete_holds.holds rfl programs (CheckedScheme.deployed_alone made)
    Prover.errorAt_complete ⟨true, fun _ => (0 : Nat), rfl, fun _ => rfl⟩ zero_lt_one

/-! ## At the digests -/

/-- The digest of the generated verifier. -/
theorem verifier_number : verifierCode.digestNumber =
    ⟨0x8edcd8f12b21c2fe05e42fcb52131ba2a0456153ba96c64d6b79397f5c663633, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The digest of the generated prover. -/
theorem prover_number : proverCode.digestNumber =
    ⟨0x65ec6581b7e3122624d26f602e9f9c7486fed610e7d47c8c0f5a2e3d0e1cd6c5, by decide⟩ :=
  Fin.ext (by decide +kernel)

/-- The digest of the instance. -/
theorem digest_opening : deployed.digest =
    0xf78b0a59c257694e10184a4fe9c5fb4cee12cc94b9778d0e18a67af0b137a27e := by
  rw [Quod.Datum.Instance.digest, Quod.Datum.Instance.record, deployed, verifier_number]
  decide +kernel

/-- **Soundness of the opened entry, as it is published**: a player that hashes `q` lines and asks
the hash of the tree `t` times makes the verifier accept the false claim with a chance of at most
`(q + 4) * (1 + 1 / 2 ^ 128) ^ 3 / 2 ^ 128 + (t + 6) * (3 * (t + 6) + 2 * q + 2) / 2 ^ 256`. -/
theorem sound_opening : Sound QuodLibrary.catalogue
    0xf78b0a59c257694e10184a4fe9c5fb4cee12cc94b9778d0e18a67af0b137a27e
    plainCarriers .bool (.sequence 4 fun _ => .nat)
    (fun claim (entries : Fin 4 → Nat) => claim = true ∧ ∀ place, entries place = 0)
    fun budget =>
      (budget key% "line.queries" + 4) *
          (((2 ^ 128 + 1) ^ 3 : Nat) / (2 ^ 384 : Nat) * (1 / (2 ^ 128 : Nat))) +
        (budget key% "entries.queries" + 6) *
          (3 * (budget key% "entries.queries" + 6) + (budget key% "line.queries" * 2 + 2)) *
            (1 / (2 ^ 256 : Nat)) :=
  ⟨deployed, digest_opening, sound⟩

/-- **Completeness of the opened entry, as it is published**: the verifier always accepts what the
prover gives of the true claim and four zeros. -/
theorem complete_opening : Complete QuodLibrary.catalogue
    0xf78b0a59c257694e10184a4fe9c5fb4cee12cc94b9778d0e18a67af0b137a27e
    0x65ec6581b7e3122624d26f602e9f9c7486fed610e7d47c8c0f5a2e3d0e1cd6c5
    plainCarriers .bool (.sequence 4 fun _ => .nat)
    (fun claim (entries : Fin 4 → Nat) => claim = true ∧ ∀ place, entries place = 0) fun _ => 0 :=
  ⟨deployed, proverCode, digest_opening, prover_number, complete⟩

/-- `sound_opening` is the goal of soundness that the text states. -/
theorem sound_opening_goal : GoalPublished QuodLibrary.catalogue deployed proverCode
    Entry.relation Entry.goals[0] :=
  publishes.goal_sound rfl rfl errorAt_sound sound proverCode

/-- `complete_opening` is the goal of completeness that the text states. -/
theorem complete_opening_goal : GoalPublished QuodLibrary.catalogue deployed proverCode
    Entry.relation Entry.goals[1] :=
  publishes.goal_complete rfl rfl Prover.errorAt_complete complete

end

end QuodSchemes.OpenedEntry.Published
