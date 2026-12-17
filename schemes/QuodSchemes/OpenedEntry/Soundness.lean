module

public import QuodSchemes.OpenedEntry.Evidence
public import QuodSchemes.OpenedEntry.Installation
public import QuodLibrary.Tree.Goal
public import QuodLibrary.Tree.Law
public import Demonstrandum.Bridge.Units
public import Demonstrandum.Bridge.Transport
public import Demonstrandum.Bridge.Coins
import Demonstrandum.Semantics.Value
import Quod.Bytes.Natural.Laws

/-!
# An entry opened: soundness through the tree provider

The scheme's goal of soundness follows from `QuodLibrary.Tree.treeGoal` at the table of the
assembly's two services, the line's hash and the tree's hash (`QuodSchemes.OpenedEntry.table`).
The scheme's verifier there is the verifier in hand that the tree's reader gives
(`QuodSchemes.OpenedEntry.Generated.generated`), and the law of the tree's code at it (`law`) is
taken at the instance: the tree unit installed at the library (`installed`), the verifier checked
and unable to stop, the line at the root of the verifier in hand (`line`), the kinds of the
hearer fixed by place with at most one commitment, formats that read nothing (`canonical`) and
naturals read back (`nat_readsBack`). The evidence at the ideal game of the tree provider is the
record of `QuodSchemes.OpenedEntry.Evidence`, where the library applies the check's functions as
their laws (`check_law`): the tree unit's comparison (`opened_law`) and test of zero, from the
installation, and the position unit's sum (`QuodLibrary.Position.PositionLaw.ofLibrary`). The
compiled hearing hears at most two values, the commitment and its one opening (`atMost`), with
one opening of each handle (`narrow`) into a tree of depth two (`shallow`).

The error of the deployed route is the goal's at every budget (`deployed_error`, `errorAt_goal`):
the guess of a natural below the size, at the lines asked and four more (the two values that the
extracting player hears, its one line more, and the one block), at the ratio of the line's slots,
three coins a block of slots of one byte (`blockRatio`); and the tree provider's loss, at the
queries of the tree's hash and the hashes of two messages at one opening of height two, and the
roots noted, two for each line asked and two more. So the statement of the goal at the scheme's
assembly holds (`sound_holds`).

**Where the bound says something** (`error_range`). The goal's error is below one exactly at a
budget of no query of the tree's hash and at most nine lines, of one query and at most five
lines, or of two queries and at most two lines; at every other budget it is above one. The
scheme's digest is one byte, and the tree provider's loss is counted against it. The range is
that of the stated bound and not of what a player attains.
-/

namespace QuodSchemes.OpenedEntry.Soundness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer decisionCode verifierCode

@[expose] public section

/-- The interpretation of the scheme's library, as the table holds it. -/
noncomputable abbrev L := table.library.interpretation

/-- The tree unit with the reader of the tree provider, as the library holds it. -/
abbrev treeUnit : UnitSpec library.carrier := entryWithReader library.carrier 1 1 3 1 1

theorem treeUnit_supplied : treeUnit ∈ library.units := List.Mem.tail _ (List.Mem.head _)

theorem library_valid : Ownership.valid vocabulary library.declarations = true := by
  decide +kernel

/-! ## The installation of the tree unit -/

/-- **The installation of the tree unit** at the library, which holds it with the reader of the
tree provider. -/
theorem installed : TreeInstallation L 1 where
  holds := by decide +kernel
  leafAdmitted := by decide +kernel
  nodeAdmitted := by decide +kernel
  inside position depth :=
    (library.apply_of_valid library_valid treeUnit_supplied (key := QuodLibrary.Tree.inside.key)
      (found := ⟨QuodLibrary.Tree.inside, treeUnit.functions.2.2.1⟩) rfl (by decide) _ _).trans
      rfl
  bit position level :=
    (library.apply_of_valid library_valid treeUnit_supplied (key := QuodLibrary.Tree.bit.key)
      (found := ⟨QuodLibrary.Tree.bit, treeUnit.functions.1⟩) rfl (by decide) _ _).trans rfl
  same left right := by
    refine (library.apply_of_valid library_valid treeUnit_supplied
      (key := (QuodLibrary.Tree.same 1).key)
      (found := ⟨QuodLibrary.Tree.same 1, treeUnit.functions.2.1⟩) rfl
      (by exact (by decide : (QuodLibrary.Tree.same 0).key ∉ typedCore.map (·.key))) _ _).trans
      ?_
    unfold FunctionMeaning.call
    split
    · rename_i fits
      have decoded : decodeAll library.carrier
          (Ty.evalAll ((Statics.declared ⟨[], []⟩ (QuodLibrary.Tree.same 1).statics
              fits).values.naturals)
            ((Statics.declared ⟨[], []⟩ (QuodLibrary.Tree.same 1).statics
              fits).values.families) []
            (QuodLibrary.Tree.same 1).parameters)
          [encode library.carrier _ left, encode library.carrier _ right] =
            some (left, right, ()) :=
        decodeAll_encodeAll library.carrier [digestType 1, digestType 1] (left, right, ())
      dsimp only
      erw [decoded]
      rfl
    · rename_i apart
      exact absurd rfl apart
  opened length position asked := by
    refine (library.apply_of_valid library_valid treeUnit_supplied
      (key := QuodLibrary.Tree.opened.key)
      (found := ⟨QuodLibrary.Tree.opened, treeUnit.functions.2.2.2.1⟩) rfl
      (by exact (by decide : QuodLibrary.Tree.opened.key ∉ typedCore.map (·.key))) _ _).trans ?_
    unfold FunctionMeaning.call
    split
    · have below : asked.val < (Size.parameter 0).eval [length] [] := by
        rw [Size.eval_parameter]
        exact asked.isLt
      have decoded : decodeAll library.carrier
          (Ty.evalAll [length] [] [] QuodLibrary.Tree.opened.parameters)
          [.nat position, .nat asked.val] = some (position, ⟨asked.val, below⟩, ()) :=
        decodeAll_encodeAll library.carrier
          [.nat, .bounded ((Size.parameter 0).eval [length] [])] (position, ⟨asked.val, below⟩, ())
      dsimp only
      erw [decoded]
      rfl
    · rename_i apart
      exact absurd rfl apart

/-- **The tree unit's comparison at the library is its law**, from the installation. -/
theorem opened_law : OpenedLaw L := installed.opened size

/-- The position unit, as the library holds it. -/
theorem positionUnit_supplied : QuodLibrary.Position.entry library.carrier ∈ library.units :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

/-- **The laws that the check reads, at the library**: the tree unit's comparison and test of
zero, from the installation, and the position unit's sum. -/
theorem check_law : CheckLaw L where
  opened := opened_law
  zero answer := (installed.inside answer 0).trans (by simp)
  position := QuodLibrary.Position.PositionLaw.ofLibrary library library_valid
    positionUnit_supplied

/-! ## The law of the tree's code at the scheme's verifier -/

/-- The coins of the model are drawn by the uniform sampler of every coin type. -/
@[instance_reducible]
noncomputable def coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  table.sampling.uniform type

/-- Two Boolean claims are compared as Booleans. -/
@[instance_reducible]
def claimEquality : DecidableEq (El L.carrier .bool) :=
  inferInstanceAs (DecidableEq Bool)

attribute [local instance] coins claimEquality

/-- A Boolean claim is written injectively: one byte, zero or one. -/
theorem written : Function.Injective (writeValue L.formats 0 .bool) := by
  intro first second same
  cases first <;> cases second <;> first | rfl | simp [writeValue] at same

/-- The root of the verifier in hand. -/
abbrev root : ByteArray :=
  providerRoot purpose 0 1 3 1 1 1 opening.signature hearer decision entries .nat length

/-- The line of tagged claims and chunks at the root of the verifier in hand. -/
noncomputable def line : Line (List UInt8 × El L.carrier .bool) (List UInt8) ByteArray :=
  Line.ofInjective (taggedLine L root 0 [] .bool) (taggedLine_injective L _ 0 [] .bool written)

/-- The formats of the library read nothing, so they accept nothing but what they write. -/
theorem canonical : L.formats.canonical 0 := by
  intro key bytes value rest found
  cases found

/-- The format of a natural reads back what it writes. -/
theorem nat_readsBack (value : El L.carrier ((Ty.nat).eval [] [] [])) :
    readValue L.formats 0 ((Ty.nat).eval [] [] [])
        (writeValue L.formats 0 ((Ty.nat).eval [] [] []) value) = some (value, []) := by
  change readValue L.formats 0 .nat (writeValue L.formats 0 .nat value) = some (value, [])
  have read := Quod.Datum.Bytes.readNatural_writeNatural value []
  rw [List.append_nil] at read
  exact read

/-- The scheme's hearer makes no handle itself: it calls the program that projection gives of
the checked description for its public verifier. The verifier in hand makes handles, through
its receipt. -/
theorem hearer_makesNoHandle : hearer.makesNoHandle = true :=
  Provenance.hearer_makesNoHandle
    (by decide +kernel : openingLinked.checked vocabulary = true) hearer_found

/-- **The law of the tree's code at the scheme's verifier**, at the table of the assembly: at a
claim of data, the Boolean, and at the stage's hearer, which the check admits and which makes no
handle itself (`hearer_makesNoHandle`, from projection). -/
noncomputable def law :=
  treeCodeLaw table assembly_valid lineFound rfl (List.Mem.head _) installed leafFound nodeFound
    rfl purpose 0 1 1 opening.signature hearer decision entries .nat length (by decide)
    verifierCode verifierCode_inHand (by decide +kernel) (by decide +kernel) [] rfl .bool rfl
    rfl hearer_checked hearer_makesNoHandle
    line rfl kindAt (kinds 0) (handlesAtMost 0) canonical nat_readsBack

/-! ## The goal -/

/-- The ratio of a block of three slots of one byte. -/
theorem blockRatio : slotRatio 1 ^ 3 = 4913 / 4096 := by
  rw [slotRatio_one, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv]
  norm_num

/-- The compiled hearing at tagged claims hears at most two values: the commitment and its one
opening. -/
theorem atMost (tagged : List UInt8 × El L.carrier .bool) :
    (((treeProvider L 0 1).compile (openingsAt entriesLabel 1)
      (taggedNames table 0 hearer decision [] .bool)).hearing tagged).heardAtMost 2 :=
  Provider.tree_compile_heardAtMost _ _ _ _ 1 1 (fun tagged => heardAtMost 0 tagged.2)
    (fun label => by unfold openingsAt; split <;> omega) tagged

/-- At most one opening of each label. -/
theorem narrow (label : OracleLabel) : openingsAt entriesLabel 1 label ≤ 1 := by
  unfold openingsAt; split <;> omega

/-- A label that is opened is the kind's, whose tree has depth two. -/
theorem shallow (label : OracleLabel) (opened : 0 < openingsAt entriesLabel 1 label) :
    (treeLayout L 0).depth label ≤ 2 := by
  unfold openingsAt at opened
  split at opened
  · rename_i same
    subst same
    decide +kernel
  · omega

/-- **The evidence at the ideal game of the tree provider**, at the scheme's interaction read at
chunks, at tagged claims. -/
noncomputable def idealEvidence :
    Route ((treeProvider L 0 1).ideal (taggedNames table 0 hearer decision [] .bool)
      (lineSlots table _ (slotsWithin table)) (taggedValid L relationR [] .bool witnessType)) [] :=
  evidence (treeProvider L 0 1).read check_law 0 _ (lineSlots table _ (slotsWithin table))

/-- The value of the goal's error at a budget: the guess, one in the size times the bias of the
block at the lines asked and four more; and the tree provider's loss, at the queries of the
tree's hash and six more, and the roots noted. -/
noncomputable def errorValue (budget : Budget) : ENNReal :=
  ((budget lineCharge : ENNReal) + 4) * (4913 / 4096 * (1 / (size : ENNReal))) +
    ((budget hashCharge : ENNReal) + 6) *
      (3 * ((budget hashCharge : ENNReal) + 6) + ((budget lineCharge : ENNReal) * 2 + 2)) *
        (256 : ENNReal)⁻¹

/-- The goal's error has its value at every budget. -/
theorem errorAt_goal (budget : Budget) :
    errorAt [] budget [] goal.error = some (errorValue budget) := by
  have positive : size ≠ 0 := by decide
  simp [errorValue, goal, guessError, lossError, hashAsked, rootsNoted, errorAt, ratioTerms,
    NatExpr.eval?, positive]

/-- **The error of the deployed route is the goal's**: the evidence's error at the counts of the
extracting player, four lines more than the player's at one block, and the tree provider's loss
at the counts of its game, the hashes of two messages at one opening of height two and the roots
noted at two messages for each line asked. -/
theorem deployed_error (budget : Budget) :
    idealEvidence.error (extractingIdealCounts 2 (table.counts treeHashed budget)) [] +
        treeLoss (Digest 1) 2 1 2
          (CommitmentPackage.extractionCounts 2 (table.counts treeHashed budget)) =
      errorValue budget := by
  rw [idealEvidence, evidence_error,
    show (lineSlots table _ (slotsWithin table)).ratio = 4913 / 4096 from blockRatio]
  have hashedCells : treeHashed ≠ cells := by decide
  have declaredCells : CommitmentPackage.declared ≠ cells := by decide
  have declaredHashed : CommitmentPackage.declared ≠ treeHashed := by decide
  have hashedDeclared : treeHashed ≠ CommitmentPackage.declared := by decide
  have lines : table.lineCharge = lineCharge := rfl
  have hashes : table.hashCharge = hashCharge := rfl
  have card : Fintype.card (Digest 1) = 256 := by simp [Digest]
  simp [errorValue, extractingIdealCounts, CommitmentPackage.extractionCounts,
    ProviderTable.counts, treeLoss, card, hashedCells, declaredCells, declaredHashed,
    hashedDeclared, lines, hashes]
  simp only [div_eq_mul_inv]
  rw [add_assoc, show (3 : ENNReal) + 1 = 4 by norm_num]

/-- The goal's error is at least the error of the deployed route, at every budget. -/
theorem stated (budget : Budget) :
    ∃ value, errorAt [] budget [] goal.error = some value ∧
      idealEvidence.error (extractingIdealCounts 2 (table.counts treeHashed budget)) [] +
        treeLoss (Digest 1) 2 1 2
          (CommitmentPackage.extractionCounts 2 (table.counts treeHashed budget)) ≤ value :=
  ⟨_, errorAt_goal budget, le_of_eq (deployed_error budget)⟩

/-- The value of the goal's error at a count of lines asked and a count of queries of the tree's
hash. -/
noncomputable def errorOf (lines hashes : Nat) : ENNReal :=
  ((lines : ENNReal) + 4) * (4913 / 4096 * (1 / (size : ENNReal))) +
    ((hashes : ENNReal) + 6) * (3 * ((hashes : ENNReal) + 6) + ((lines : ENNReal) * 2 + 2)) *
      (256 : ENNReal)⁻¹

theorem errorOf_mono {lines more hashes further : Nat} (line : lines ≤ more)
    (hash : hashes ≤ further) : errorOf lines hashes ≤ errorOf more further := by
  unfold errorOf
  gcongr

/-- The value of the goal's error on both sides of one, at the last budgets below it and the
first above. -/
theorem errorOf_edges :
    errorOf 9 0 < 1 ∧ errorOf 5 1 < 1 ∧ errorOf 2 2 < 1 ∧
      1 < errorOf 10 0 ∧ 1 < errorOf 6 1 ∧ 1 < errorOf 3 2 ∧ 1 < errorOf 0 3 := by
  unfold errorOf size
  repeat' constructor
  all_goals
    refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

/-- **The range of the error of soundness**: the goal's error has a value below one exactly at
a budget of no query of the tree's hash and at most nine lines, of one query and at most five
lines, or of two queries and at most two lines. At every other budget it is above one, so at
three queries of the tree's hash the goal bounds nothing: the tree provider's loss is counted
against a digest of one byte. The range is that of the stated bound and not of what a player
attains. -/
theorem error_range (budget : Budget) :
    (∃ value, errorAt [] budget [] goal.error = some value ∧ value < 1) ↔
      (budget hashCharge = 0 ∧ budget lineCharge ≤ 9) ∨
        (budget hashCharge = 1 ∧ budget lineCharge ≤ 5) ∨
        (budget hashCharge = 2 ∧ budget lineCharge ≤ 2) := by
  obtain ⟨nine, five, two, ten, six, three, hashed⟩ := errorOf_edges
  rw [errorAt_goal, show errorValue budget = errorOf (budget lineCharge) (budget hashCharge)
    from rfl]
  constructor
  · rintro ⟨value, same, below⟩
    cases same
    by_contra outside
    refine absurd below (not_lt.mpr (le_of_lt ?_))
    by_cases large : 3 ≤ budget hashCharge
    · exact hashed.trans_le (errorOf_mono (Nat.zero_le _) large)
    · have cases : budget hashCharge = 0 ∨ budget hashCharge = 1 ∨ budget hashCharge = 2 := by
        omega
      rcases cases with none | one | both
      · rw [none] at outside ⊢
        exact ten.trans_le (errorOf_mono (by omega) le_rfl)
      · rw [one] at outside ⊢
        exact six.trans_le (errorOf_mono (by omega) le_rfl)
      · rw [both] at outside ⊢
        exact three.trans_le (errorOf_mono (by omega) le_rfl)
  · rintro (⟨none, lines⟩ | ⟨one, lines⟩ | ⟨both, lines⟩)
    · exact ⟨_, rfl, none ▸ (errorOf_mono lines le_rfl).trans_lt nine⟩
    · exact ⟨_, rfl, one ▸ (errorOf_mono lines le_rfl).trans_lt five⟩
    · exact ⟨_, rfl, both ▸ (errorOf_mono lines le_rfl).trans_lt two⟩

/-- **The goal of soundness of the opened entry** at the registry of the assembly's deployments:
a player that makes a false claim accepted asks the lines and the tree's hash, and wins with at
most the guess of a uniform natural below the size at the lines asked and four more, and the
tree provider's loss. -/
theorem goalHolds : GoalStatement assembly.deployments model scheme ⟨0, by decide⟩ :=
  treeGoal table assembly_valid scheme ⟨0, by decide⟩ rfl rfl rfl (programs found).verifier law 2
    atMost 1 2 narrow shallow idealEvidence stated

/-- **The statement of the goal of soundness of the opened entry** at the scheme's assembly. -/
theorem sound_holds : statement request ⟨0, by decide⟩ :=
  (statement_iff request _).mpr ⟨rfl, covered, goalHolds⟩

end

end QuodSchemes.OpenedEntry.Soundness
