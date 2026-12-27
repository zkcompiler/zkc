module

public import Demonstrandum.Bridge.Opening.Shares
public import Demonstrandum.Semantics.Checked.Package
public import QuodLibrary.Transport.Opening.Datum

/-!
# The shares of the uses in hand

The verifier in hand carries the code of each use in a package that checks the commitments, and the
sender in hand what a prover runs of each use in a package that commits. Such a package is checked
where its wrapper is (`checking_checked`, `committing_checked`). A checked package provides each
operation once, so the keys of the kinds of the uses are apart (`apart_of_checking`,
`apart_of_committing`), the vocabulary of the uses holds (`holds_of_checking`,
`holds_of_committing`), and the code that fills its slots is checked. So the test and the two
programs that the code gives are the check, the commit and the present of each use
(`checkShares_inHand`, `commitShares_inHand`), on the premises of the laws of the wrappers alone.

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening
open QuodLibrary.Commitment

/-- Where a list of chunks, one for each item of a list and each beginning with an injective image
of the item's key, has no element twice, the keys of the items are apart. -/
private theorem apart_of_chunks {α β : Type} (keyOf : α → Key) (first : Key → β)
    (injective : Function.Injective first) (rest : α × Nat → List β) :
    ∀ (items : List α) (start : Nat),
      ((items.zipIdx start).flatMap fun entry => first (keyOf entry.1) :: rest entry).Nodup →
        (items.map keyOf).Nodup
  | [], _, _ => List.nodup_nil
  | item :: items, start, apart => by
    simp only [List.zipIdx_cons, List.flatMap_cons, List.cons_append] at apart
    obtain ⟨fresh, later⟩ := List.nodup_cons.mp apart
    have tail := apart_of_chunks keyOf first injective rest items (start + 1)
      (List.Nodup.of_append_right later)
    refine List.nodup_cons.mpr ⟨?_, tail⟩
    intro member
    obtain ⟨other, inside, same⟩ := List.mem_map.mp member
    obtain ⟨place, bound, at_⟩ := List.getElem_of_mem inside
    have paired : (other, start + 1 + place) ∈ items.zipIdx (start + 1) := by
      refine List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨Nat.le_add_right _ _, ?_⟩
      rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem bound, at_]
    have key : keyOf item = keyOf other := same.symm
    exact fresh (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, paired, by rw [key]; exact List.mem_cons_self⟩))

variable {v : Vocabulary} {uses : List Use}

/-- The check of a package in hand that is checked code passed. -/
private theorem check_of_checked {package : ResolvedPackage}
    (checked : package.checked v false = true) : package.1.check false = .ok () := by
  obtain ⟨code, naturals, families, interfaces, slots, packages⟩ := package
  simp only [ResolvedPackage.checked, Bool.and_eq_true] at checked
  cases result : code.check false with
  | ok _ => rfl
  | error _ => rw [result] at checked; simp [passed] at checked

/-- The package that checks the commitments is checked where the verifier in hand is. -/
theorem checking_checked (vocabulary : Vocabulary) (root : ByteArray)
    (profile width capacity : Nat) (hearer decision reader : Resolved) (naturals : Nat)
    (families : List Ty)
    (checked : (verifierInHand vocabulary uses root profile width capacity hearer decision reader
      naturals families).checked v false = true) :
    (checkingInHand vocabulary uses).checked v false = true := by
  simp only [verifierInHand, Resolved.checked, checkedPackages, Bool.and_eq_true] at checked
  exact checked.2.2.1

/-- The package that commits is checked where the sender in hand is. -/
theorem committing_checked {uses : List CommittingUse} (vocabulary : Vocabulary)
    (own : List OperationKey) (root : ByteArray) (profile width capacity : Nat)
    (speaker decision reader : Resolved) (naturals : Nat) (roles : List Nat) (families : List Ty)
    (checked : (senderInHand vocabulary uses own root profile width capacity speaker decision
      reader naturals roles families).checked v false = true) :
    (committingInHand vocabulary uses).checked v false = true := by
  simp only [senderInHand, Resolved.checked, checkedPackages, Bool.and_eq_true] at checked
  exact checked.2.2.1

/-- The keys of the kinds of the uses are apart where the package that checks the commitments is
checked: it provides the receive of each kind once. -/
theorem apart_of_checking (vocabulary : Vocabulary)
    (checked : (checkingInHand vocabulary uses).checked v false = true) :
    (uses.map (·.kind.key)).Nodup := by
  have apart := operations_apart_of_check (check_of_checked checked)
  simp only [checkingInHand, checkingPackage, List.map_flatMap, List.map_cons, List.map_nil]
    at apart
  exact apart_of_chunks (·.kind.key) (fun key => OperationKey.ofKind key .receive)
    (fun _ _ same => (OperationKey.ofKind.inj same).1)
    (fun entry => [OperationKey.ofKind entry.1.kind.key .query]) uses 0 apart

/-- The keys of the kinds of the uses are apart where the package that commits is checked: it
provides the send of each kind once. -/
theorem apart_of_committing {uses : List CommittingUse} (vocabulary : Vocabulary)
    (checked : (committingInHand vocabulary uses).checked v false = true) :
    ((checkedUses uses).map (·.kind.key)).Nodup := by
  rw [checkedUses, List.map_map]
  have apart := operations_apart_of_check (check_of_checked checked)
  simp only [committingInHand, committingPackage, List.map_flatMap, List.map_cons, List.map_nil]
    at apart
  exact apart_of_chunks (·.kind.key) (fun key => OperationKey.ofKind key .send)
    (fun _ _ same => (OperationKey.ofKind.inj same).1)
    (fun entry => [OperationKey.ofKind entry.1.kind.key .query]) uses 0 apart

/-- The vocabulary of the uses holds where the package that checks the commitments is checked. -/
theorem holds_of_checking (vocabulary : Vocabulary)
    (checked : (checkingInHand vocabulary uses).checked v false = true) :
    v.holds vocabulary = true := by
  simp only [checkingInHand, ResolvedPackage.checked, Bool.and_eq_true] at checked
  exact checked.1.1.1.1

/-- The vocabulary of the uses holds where the package that commits is checked. -/
theorem holds_of_committing {uses : List CommittingUse} (vocabulary : Vocabulary)
    (checked : (committingInHand vocabulary uses).checked v false = true) :
    v.holds vocabulary = true := by
  simp only [committingInHand, ResolvedPackage.checked, Bool.and_eq_true] at checked
  exact checked.1.1.1.1

/-- **The verifier's share of the uses in hand**: where the package that checks the commitments
is checked, the test that the code gives is the check of each use at its setup. -/
theorem checkShares_inHand (I : Interpretation v) (vocabulary : Vocabulary)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (checked : (checkingInHand vocabulary uses).checked v false = true) :
    ∀ entry ∈ withSetups I setups,
      CheckShare I (groundsOf uses) (testOf I setups) entry.1 entry.2 :=
  have declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind := fun use member =>
    CommitmentCode.serves_declared (serves use member) (holds_of_checking vocabulary checked)
  checkShare_of_code setups (apart_of_checking vocabulary checked) serves declared
    fun use member => by
      simp only [checkingInHand, ResolvedPackage.checked, Bool.and_eq_true] at checked
      exact checkedAll_iff.mp checked.1.2 (use.code.check, [])
        (List.mem_map.mpr ⟨_, member, rfl⟩)

/-- The two programs that a prover runs of each use are checked code where the package that commits
is. -/
theorem programs_checked {uses : List CommittingUse} (vocabulary : Vocabulary)
    (checked : (committingInHand vocabulary uses).checked v false = true) :
    ∀ use ∈ uses, use.committing.commit.checked v false = true ∧
      use.committing.present.checked v false = true := by
  intro use member
  simp only [committingInHand, ResolvedPackage.checked, Bool.and_eq_true] at checked
  have all := checkedAll_iff.mp checked.1.2
  exact ⟨all (use.committing.commit, []) (List.mem_flatMap.mpr ⟨_, member, by simp⟩),
    all (use.committing.present, []) (List.mem_flatMap.mpr ⟨_, member, by simp⟩)⟩

/-- **The prover's share of the uses in hand**: where the package that commits is checked and what
the prover runs of each use serves its kind beside the code, the two programs that the code gives
are the commit and the present of each use at its setup. -/
theorem commitShares_inHand (I : Interpretation v) (vocabulary : Vocabulary)
    (runs : Use → CommittingCode)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (commits : ∀ use ∈ uses, (runs use).serves use.code vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (checked : (committingInHand vocabulary (committingUses runs uses)).checked v false = true) :
    ∀ entry ∈ withSetups I setups,
      CommitShare I (groundsOf uses) (programsOf I setups runs) ⟨entry.1, runs entry.1⟩ entry.2 :=
  have declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind := fun use member =>
    CommitmentCode.serves_declared (serves use member) (holds_of_committing vocabulary checked)
  have apart : (uses.map (·.kind.key)).Nodup := by
    simpa using apart_of_committing vocabulary checked
  commitShare_of_code setups runs apart serves commits declared
    fun _ member => programs_checked vocabulary checked _ (List.mem_map_of_mem member)

end QuodLibrary.Transport

end
