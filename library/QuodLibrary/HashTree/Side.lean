module

public import QuodLibrary.HashTree.Served
public import QuodLibrary.Commitment.Together

/-!
# The side of the tree at the labels that its use serves

One use of the tree among the uses of a deployment. **The side of the use** (`Serves.side`) is the
theory's tree at the types of the code, at the labels that the use serves, over the primitive of
the tree's hash: its rules, the condition that the theory's check passes, a tariff of one more than
the depth, and the bound of the hash's loss.

**An occurrence meets the condition exactly where the theory's path recomputes the commitment**
(`Serves.valid_iff`), and **the test that the code gives decides it** (`Serves.tests`), at fixed
functions whose answers are the theory's.

The side asks nothing of the other uses, and the test's law asks of them that the keys of the
kinds of all the uses are apart. A deployment puts the side before the sides of the labels that
the use leaves (`QuodLibrary.Commitment.Side.cons`), or among them along the map of its labels
(`QuodLibrary.Commitment.Side.along`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (digestType digestIs)

variable {v : Vocabulary} {I : Interpretation v} {uses : List Use} {use : Use} {key : Key}
  {profile width : Nat} {types : List TypeDecl} {layout : HashTree.Layout}

namespace Serves

variable (serves : Serves I use key profile width types layout)

variable (uses) in
/-- **The side of the use**: the theory's tree at the types of the code, at the labels that the use
serves, with the loss of the tree's hash at the class of a key. -/
noncomputable def side (counted : Key) :
    Side I (groundsOf uses) (fun label : Served uses use => label.val)
      (TreeHash (List UInt8) (Digest width)) (TreeHash (List UInt8) (Digest width)).randomOracle
      (Hashed.classes (Asked width) counted) where
  rules := (serves.presented uses).rules
  reads := rfl
  valid answers occurrence :=
    (simulateQ answers ((serves.hash uses).test
      ((serves.presented uses).item occurrence)).run).run = some ⟨⟩
  separate answers :=
    (serves.presented uses).separate answers _ ((serves.hash uses).separate answers)
  tariff := (serves.hash uses).tariff
  loss count work := Hash.loss (Digest width) counted 3 count work
  bounded := fun count work =>
    (serves.presented uses).game (serves.hash uses).tariff count work _ ∅ _ _
      ((serves.hash uses).bounded
        (Opening.Tree.sound (Digest width) (serves.encoding uses) (serves.shape I uses)) counted
        count work)

variable (uses) in
/-- The rules of the use's side extract a payload at every label that the use serves. -/
theorem side_extracts (counted : Key) : (serves.side uses counted).Extracts :=
  Presentation.rules_extracts (serves.presented uses) fun _ => ⟨_, rfl⟩

/-- The tariff of a served label is one more than the depth of its tree. -/
theorem tariff_served (counted : Key) (label : Served uses use) :
    (serves.side uses counted).tariff label = depthAt layout label.val + 1 := rfl

/-- An occurrence at a served label meets its condition exactly where the theory's path
recomputes the commitment. -/
theorem valid_iff (counted : Key) (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id)
    (label : Served uses use) (com : ComOf I (groundsOf uses) label.val)
    (place : QueryPosition I label.val) (answer : AnswerOf I label.val)
    (proof : EvidenceOf I (groundsOf uses) label.val) :
    (serves.side uses counted).valid answers ⟨label, com, place, answer, proof⟩ ↔
      (simulateQ answers
        (pathRoot ((serves.encoding uses).put label ((serves.presented uses).reply label answer))
          ((serves.presented uses).evidence label proof)
          ((serves.presented uses).position label place).val)).run =
        (serves.presented uses).com label com := by
  change (simulateQ answers (checkOpening
    (OpeningFormat.self (List UInt8) (Digest width)) (depthAt layout label.val)
    ((serves.presented uses).com label com)
    ⟨((serves.presented uses).position label place).val,
      (serves.encoding uses).put label ((serves.presented uses).reply label answer),
      (serves.presented uses).evidence label proof⟩).run).run = some ⟨⟩ ↔ _
  have small : ((serves.presented uses).position label place).val <
      2 ^ depthAt layout label.val :=
    ((serves.presented uses).position label place).isLt.trans_le (serves.fits label)
  have long : ((serves.presented uses).evidence label proof).length = depthAt layout label.val :=
    List.length_reverse.trans List.length_ofFn
  simp only [checkOpening, OpeningFormat.self, small, long, and_self, ↓reduceIte,
    OptionT.run_bind, Option.elimM, OptionT.run_lift, bind_assoc, pure_bind, Option.elim_some,
    simulateQ_bind, Id.run_bind]
  split
  · rename_i same
    exact iff_of_true rfl same
  · rename_i other
    exact iff_of_false (by simp) other

/-- **The test that the code gives decides the condition of an occurrence at a served label**, at
fixed functions whose answers are the theory's. -/
theorem tests (counted : Key) (setups : SetupsOf I uses) (apart : (uses.map (·.kind.key)).Nodup)
    {setup : Val I.carrier} (inside : (use, setup) ∈ withSetups I setups)
    (holds : v.holds (space key width types) = true)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl (TreeHash (List UInt8) (Digest width)) Id)
    (same : TreeAnswers I key width (digestType width) fixed
      (answersAlong (digestIs I width) answers)) :
    TestsAt (lab := fun label : Served uses use => label.val) (testOf I setups) fixed
      ((serves.side uses counted).valid answers) := by
  rintro label ⟨com, place, answer, proof⟩
  exact ⟨_, serves.test_settled (label := label) setups apart inside holds same com place answer
    proof, decide_eq_true_iff.trans
      (serves.valid_iff counted answers label com place answer proof).symm⟩

end Serves

end QuodLibrary.HashTree
