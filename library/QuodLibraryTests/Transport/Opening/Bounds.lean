module

public import QuodLibraryTests.Transport.Opening.Services
public import QuodLibraryTests.Clear.At
public import DemonstrandumTests.Support.KernelRfl

/-! Bounds of the provider's games at the stage. In `EmptyService`, rules whose commitments have the
empty type are broken at no list (`impossible`), and where their check passes at every list, their
referee returns false (`referee`) and their game is bounded by zero (`bound`). At the tree, the
tariff at a label is the tariff of the tree's hash at its image (`Tree.price`, `Tree.tariff`,
`Tree.work`), and the interaction at names is bounded at the count 2 and the work 6
(`Tree.bounded`). The provider's game at the classes of the tree's services (`Tree.game`) is
bounded by the loss of the tree's hash at the class `counted` (`Tree.loss`, `Tree.bound`) and has a
certificate with no problem (`Tree.certificate`). At the payload in the clear and the tariff 1, the
interaction at names is bounded at the count 2 and the work 2 (`Clear.bounded`), and the provider's
game is bounded by zero and has a certificate with no problem (`Clear.bound`,
`Clear.certificate`). -/

@[expose] public section

/-! ## Provider bounds at two queries with the tables' own classes -/

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

namespace EmptyService

variable {ι τ L : Type} {prim : OracleSpec.{0, 0} ι}
  {Y N R E : L → Type} [DecidableEq L]
  (P : Opening.Rules prim (fun _ => Empty) Y N R E)
  (tariff : L → Nat) (count work : Nat)
  (world : QueryImpl prim (StateT τ ProbComp))
  (passes : ∀ items, P.check items = pure .pass)

/-- Rules whose commitments have the empty type are broken at no log seen and no list of
assertions. -/
theorem impossible (seen : Seen prim L (fun _ => Empty))
    (items : List (Opening.Assertion (fun _ : L => Empty) N R E)) :
    ¬P.Broken seen items := by
  rintro (⟨_, c, _⟩ | ⟨_, c, _⟩) <;> exact nomatch c

include passes in
/-- Where the check passes at every list, the referee of the rules returns false at every state and
list. -/
theorem referee (state : CommitmentPackage.Trace τ prim L (fun _ => Empty))
    (items : List (Opening.Assertion (fun _ : L => Empty) N R E)) :
    P.referee tariff count work world state items = pure false := by
  unfold Opening.Rules.referee
  split
  · simp [passes, impossible]
  · rfl

include passes in
/-- Where the check passes at every list, the game of the rules is bounded by zero at every start
and every list of classes. -/
theorem bound (start : τ) (classes : List (Key × (ι → Bool))) :
    (P.game tariff count work world start classes).bounded fun _ => 0 := by
  intro budget player _
  simp only [Opening.Rules.game]
  simp [referee P tariff count work world passes]

end EmptyService

namespace Tree

/-- The tariff at a label of `target`: the tariff of the tree's hash at the tree, and zero at a
code's label. -/
noncomputable abbrev price : Label → Nat := Sum.elim hash.tariff fun _ => 0
/-- The tariff at a label: `price` at its image by `across`. -/
noncomputable abbrev tariff (l : OracleLabel) := price (across.label l)
/-- Twice the tariff at the label served is 6. -/
theorem work : 2 * tariff served = 6 := rfl
/-- The interaction at names is bounded at `tariff`, the count 2 and the work 6. -/
theorem bounded : Opening.Bounded names tariff 2 6 := two_asks tariff

/-- The classes of the hashes of the tree's table of services. -/
abbrev classes := HashService.classes services.hashes
/-- The random oracle of the primitive of the tree's table of services. -/
noncomputable abbrev world := services.prim.randomOracle
/-- The game of `provider` at `tariff`, the count 2, the work 6, the world `world`, the empty start
and `classes`. -/
noncomputable abbrev game := provider.game tariff 2 6 world ∅ classes
/-- The loss of the hash at one-byte digests, the class `counted`, the weight 3, the count 2 and the
work 6. -/
noncomputable abbrev loss := Opening.Hash.loss Word Premises.counted 3 2 6

/-- **The provider's game at the tree is bounded by `loss`.** -/
theorem bound : game.bounded loss := by
  refine across.game price 2 6 world ∅ classes _ ?_
  let noDraws : ∀ i, SampleableType (([]ₒ : OracleSpec PEmpty.{1}).Range i) := fun i => nomatch i
  have w : world = family.randomOracle := by
    unfold world
    congr 1
    all_goals first | exact Subsingleton.elim _ _ | (funext q; cases q with
      | inl x => rfl
      | inr y => exact nomatch y)
  have c : classes = Opening.twoClasses (Hashed.classes Input Premises.counted) [] := rfl
  rw [w, c]
  have h := (hash.rules.independent missing hash.tariff (fun _ => 0) 2 6
    (Hashed.classes Input Premises.counted) []).bounded
    (hash.bounded (Opening.Tree.sound Word encoding layout) Premises.counted 2 6)
    (EmptyService.bound missing _ _ _ _ (fun _ => rfl) _ _)
  intro budget player held
  exact (h budget player held).trans_eq (add_zero _)

/-- The certificate of `game` with no problem: the route of `bound`. -/
noncomputable def certificate : Opening.Certificate game := ⟨[], Route.ofBounded bound⟩

end Tree

namespace Clear

/-- The tariff 1 at every label. -/
def tariff (_ : OracleLabel) := 1
/-- The interaction at names is bounded at `tariff`, the count 2 and the work 2. -/
theorem bounded : Opening.Bounded names tariff 2 2 := two_asks tariff
/-- The classes of the hashes of the table of services of the payload in the clear. -/
abbrev classes := HashService.classes services.hashes
/-- The random oracle of the primitive of the table of services of the payload in the clear. -/
noncomputable abbrev world := services.prim.randomOracle
/-- The game of `provider` at `tariff`, the count 2, the work 2, the world `world`, the empty start
and `classes`. -/
noncomputable abbrev game := provider.game tariff 2 2 world ∅ classes

/-- **The provider's game at the payload in the clear is bounded by zero.** -/
theorem bound : game.bounded (fun _ => 0) :=
  across.game tariff 2 2 world ∅ classes _ (ClearRules.bound []ₒ (readSent Run.clear)
    tariff 2 2 world ∅ classes)

/-- The certificate of `game` with no problem: the route of `bound`. -/
noncomputable def certificate : Opening.Certificate game := ⟨[], Route.ofBounded bound⟩

end Clear

end QuodLibraryTests.Commitment.Premises

end
