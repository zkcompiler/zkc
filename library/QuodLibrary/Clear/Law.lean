module

public import QuodLibrary.Commitment.Interfaces

/-!
# The laws of the payload in the clear

The rules of a payload committed as itself (`clearRules`) are separate at the test that an assertion
is correct (`ClearRules.correct`): the read of its commitment, the payload, at its position is its
reply (`ClearRules.separate`). Their check returns, with no query, a report whose accepted
assertions are correct (`ClearRules.checked`). A list of correct assertions does not break the rules
(`ClearRules.unbroken`), so the referee of their game returns false at every state and list
(`ClearRules.referee`), and no player wins the game (`ClearRules.bound`).

The prover of the payload in the clear (`ClearRules.prover`) commits the payload as itself, keeps
nothing and presents no evidence; the check passes on what it issues (`ClearRules.opens`).

SKELETON: real.
-/

@[expose] public section

/-! ## The payload as its own commitment -/

namespace QuodLibrary.Commitment

open Demonstrandum OracleSpec

/-- The rules of `Clear.code`: the payload is extracted from the commitment, with no log. -/
def clearRules {ι L : Type} (prim : OracleSpec.{0, 0} ι) {Y N R : L → Type}
    [∀ l, DecidableEq (R l)] (read : ∀ l, Y l → N l → R l) :
    Opening.Rules prim Y Y N R (fun _ => Unit) where
  read := read
  holding _ := .extracts fun payload _ => payload
  check := Opening.checkEach fun a =>
    if read a.1 a.2.1 a.2.2.1 = a.2.2.2.1 then pure ⟨⟩ else failure

end QuodLibrary.Commitment

/-! ## The separate check, the prover and the referee of the payload in the clear -/

namespace QuodLibrary.Commitment.ClearRules

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {ι L : Type} (prim : OracleSpec.{0, 0} ι)
  {Y N R : L → Type} [∀ l, DecidableEq (R l)] (read : ∀ l, Y l → N l → R l)

/-- An assertion of the payload in the clear: its commitment is the payload, and its evidence
carries nothing. -/
abbrev Item (Y N R : L → Type) := Assertion Y N R (fun _ => Unit)

/-- An assertion is correct where the read of its commitment, the payload, at its position is its
reply. -/
def correct (a : Item Y N R) : Prop := read a.1 a.2.1 a.2.2.1 = a.2.2.2.1

/-- The rules of the payload in the clear are separate at `correct`: at every answer of the
primitive, the check of a list passes exactly where every assertion of the list is correct. -/
theorem separate (answers : QueryImpl prim Id) :
    Separate (clearRules prim read) answers (correct read) := by
  intro items
  unfold clearRules
  rw [checkEach_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  unfold correct
  split <;> simp_all

/-- The prover of the payload in the clear: it keeps nothing, commits a payload as itself, and
presents no evidence. -/
def prover : Prover prim Y Y N (fun _ => Unit) where
  Kept _ := Unit
  commit _ y := pure (y, ())
  present _ _ _ _ := pure ()

/-- **The prover of the payload in the clear opens its rules**: at every answer of the primitive,
the check of a list of assertions that the prover issues passes. -/
theorem opens : Opens (clearRules prim read) (prover prim) := by
  intro answers items issued
  apply (separate prim read answers items).mpr
  intro a member
  obtain ⟨_, _, _, rfl⟩ := issued a member
  rfl

/-- The check of a list is a report returned with no query, and every assertion that the report
accepts is correct. -/
theorem checked (items : List (Item Y N R)) :
    ∃ report, (clearRules prim read).check items = pure report ∧
      ∀ a ∈ report.accepted items, correct read a := by
  induction items with
  | nil => exact ⟨.pass, rfl, by simp [Report.accepted]⟩
  | cons a items ih =>
    obtain ⟨report, checked, ok⟩ := ih
    dsimp only [clearRules] at checked ⊢
    simp only [checkEach, checked]
    by_cases good : correct read a
    · unfold correct at good
      cases report <;>
        simp_all [Report.accepted, correct, OptionT.run_pure]
    · unfold correct at good
      exact ⟨.fail (report.accepted items), by simp [good], ok⟩

variable [DecidableEq L] [∀ l, DecidableEq (Y l)]

/-- A list of correct assertions does not break the rules of the payload in the clear, at any
commitments seen. -/
theorem unbroken (seen : Seen prim L Y) (items : List (Item Y N R))
    (ok : ∀ a ∈ items, correct read a) :
    ¬ (clearRules prim read).Broken seen items := by
  rintro (⟨l, root, pos, value, proof, member, extract, eq, wrong⟩ | ⟨l, root, binds, _⟩)
  · simp only [clearRules, Holding.extracts.injEq] at eq
    subst extract
    exact wrong (ok _ member).symm
  · cases binds

variable {τ : Type} (tariff : L → Nat) (count work : Nat)
  (world : QueryImpl prim (StateT τ ProbComp))

/-- The referee of the payload in the clear returns false at every state and list. -/
theorem referee (state : CommitmentPackage.Trace τ prim L Y) (items : List (Item Y N R)) :
    (clearRules prim read).referee tariff count work world state items = pure false := by
  unfold Rules.referee
  split
  · obtain ⟨report, done, ok⟩ := checked prim read items
    simp [done, unbroken prim read _ _ ok]
  · rfl

/-- **No player wins the game of the payload in the clear**: the game of its rules is bounded by
zero at every tariff, count, work, world, start and classes. -/
theorem bound (start : τ) (classes : List (Key × (ι → Bool))) :
    ((clearRules prim read).game tariff count work world start classes).bounded fun _ => 0 := by
  intro budget player _
  simp only [Rules.game]
  simp [referee]

end QuodLibrary.Commitment.ClearRules

end
