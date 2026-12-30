module

public import QuodLibraryTests.Commitment.Labels
public import QuodLibrary.Clear.Law
public import QuodLibrary.Commitment.Presentation
public import DemonstrandumTests.Support.KernelRfl

/-! The payload in the clear as rules of the theory. The presentation `across` carries the code's
commitments, which are the payloads, into the rules of a payload committed as itself, and gives the
rules `provider`, whose holding extracts the payload that a commitment is (`extracts`) and which are
separate at the condition that the payload reads the reply (`valid`, `separate`). The test of an
occurrence compares the entry at its position with its reply; it decides `valid` at no fixed
function (`tests`), and the code's check is the test (`shares`). The prover commits a payload as
itself and keeps nothing: the programs of the payload in the clear are this prover (`commits`), the
code's commit and present are those programs (`commitShares`), and the prover opens the rules
(`opens`). -/

@[expose] public section

/-! ## The presentation and both programs at the clear vector -/

namespace QuodLibraryTests.Commitment.Premises.Clear

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical
open QuodLibraryTests.Transport.Opening.Refused (clearPrograms)

/-- The grounds of the use of the payload in the clear. -/
abbrev g := groundsOf Run.clear
/-- A payload committed at a label, at the grounds of the payload in the clear. -/
abbrev Sent := SentOf J g
/-- A commitment at a label, at the grounds of the payload in the clear. -/
abbrev Com := ComOf J g
/-- The evidence at a label, at the grounds of the payload in the clear. -/
abbrev Evidence := EvidenceOf J g
/-- An occurrence at the grounds of the payload in the clear. -/
abbrev Item := Occurrence J g

/-- A commitment as a committed payload: the commitment itself, at the label served. -/
def toSent (l : OracleLabel) (c : Com l) : Sent l := by
  obtain rfl := at_served c
  exact ⟨c, rfl⟩

/-- A committed payload as a commitment: its value. -/
def fromSent (l : OracleLabel) (y : Sent l) : Com l := by
  obtain rfl := sent_label y
  exact y.val

/-- A commitment taken to a committed payload and back is itself. -/
theorem back (l : OracleLabel) (c : Com l) : fromSent l (toSent l c) = c := by
  obtain rfl := at_served c
  rfl

/-- The rules of a payload committed as itself, over the empty primitive, at the read of the
committed payloads. -/
noncomputable abbrev target := clearRules []ₒ (readSent Run.clear)

/-- The presentation of the payload in the clear in `target`: a commitment goes to the committed
payload that it is, the evidence to the unit, and every other part is the identity. -/
noncomputable def across : Presentation (C := Com) (E := Evidence) target (readSent Run.clear) where
  label := id
  com := toSent
  position _ := id
  reply _ := id
  evidence _ _ := ()
  back _ := id
  apart := by
    rintro ⟨l, a⟩ ⟨m, b⟩ same
    have eq := congrArg (fun p : (l : OracleLabel) × Sent l =>
      (⟨p.1, fromSent p.1 p.2⟩ : (l : OracleLabel) × Com l)) same
    simpa only [id, back] using eq
  replies _ := Function.injective_id
  reads _ _ _ := rfl

/-- The rules of the payload in the clear at the code's types, from `across`. -/
noncomputable abbrev provider := across.rules

/-- At every label the holding of `provider` extracts the committed payload that a commitment is. -/
theorem extracts (l : OracleLabel) :
    provider.holding l = .extracts (fun c _ => toSent l c) := rfl

/-- The read of `provider` at a committed payload and a position is the interpretation's read of the
payload. -/
theorem reads (l : OracleLabel) (y : Sent l) (p : QueryPosition J l) :
    provider.read l y p = J.read l y.val p := rfl

/-- An occurrence is valid where its commitment, as a committed payload, reads its reply at its
position. -/
def valid (a : Item) : Prop :=
  readSent Run.clear a.1 (toSent a.1 a.2.1) a.2.2.1 = a.2.2.2.1

/-- The answers of the empty primitive. -/
def answers : QueryImpl []ₒ Id := ⟨fun q => nomatch q⟩

/-- **The rules of the payload in the clear are separate**: the check of `provider` passes exactly
where every occurrence is `valid`. -/
theorem separate : Opening.Separate provider answers valid :=
  across.separate _ _ (ClearRules.separate []ₒ (readSent Run.clear) answers)

/-- Whether the entry of a vector `y` at a position `p` is `r`. -/
def matchesAt (y : Vector) (p : Fin 3) (r : Nat) := decide (y p = r)

/-- The test of an occurrence: whether the entry of its commitment at its position is its reply. -/
def test (a : Item) : Process J Bool := by
  obtain ⟨l, c, p, r, e⟩ := a
  obtain rfl := at_served c
  exact pure (matchesAt c p.val r)

/-- The fixed functions with no value at any operation. -/
def fixed (op : Operation J) : Option (El J.carrier op.reply) := none

/-- The test decides `valid` at the fixed functions `fixed`. -/
theorem tests : Tests J g test fixed valid := by
  rintro ⟨l, c, p, r, e⟩
  obtain rfl := at_served c
  simp only [test, simulateQ_pure]
  congr 1
  unfold matchesAt
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

/-- **The check of the payload in the clear is the test**: at its use and its setup, the code's
check at an occurrence is `test`. -/
theorem shares : ∀ entry ∈ withSetups J (uses := Run.clear) setups,
    CheckShare J g test entry.1 entry.2 := by
  intro entry member
  obtain rfl := List.mem_singleton.mp member
  rintro ⟨l, c, ⟨p, ok⟩, r, e⟩ _
  obtain rfl := at_served c
  change Fin 3 at p
  fin_cases p <;> kernel_rfl

/-- The prover of the payload in the clear: it commits a payload as itself, keeps nothing and
presents the unit. -/
def prover : Opening.Prover []ₒ Com Sent (QueryPosition J) Evidence where
  Kept _ := Unit
  commit l y := pure (fromSent l y, ())
  present l y _ _ := pure (by obtain rfl := sent_label y; exact ())

/-- The types of what a prover keeps of the payload in the clear. -/
abbrev keeps : OracleLabel → GroundTy := keptOf Run.clear Run.clearRuns

/-- What `prover` keeps at a served label, as the unit. -/
def keptAs (l : OracleLabel) (h : g.serves l = true) (_ : prover.Kept l) : KeptOf J keeps l := by
  obtain rfl := only_served Run.clear One.one h
  exact ()

/-- The programs of the payload in the clear are the theory's prover `prover`, at the fixed
functions `fixed`. -/
theorem commits : Commits J g clearPrograms prover keptAs fixed answers where
  quiet _ _ := rfl
  commit _ y := by obtain rfl := sent_label y; rfl
  present _ y _ _ := by obtain rfl := sent_label y; rfl

/-- The commit and the present of the payload in the clear are its two programs, at its use and its
setup. -/
theorem commitShares : ∀ entry ∈ withSetups J (uses := Run.clear) setups,
    CommitShare J g clearPrograms ⟨entry.1, Run.clearRuns entry.1⟩ entry.2 := Refused.clear_shares

/-- **The prover opens the rules of the payload in the clear**: its openings pass the check of
`provider`. -/
theorem opens : Opening.Opens provider prover := by
  refine across.opens prover (ClearRules.prover []ₒ) (fun _ => id) (fun _ => id) (fun _ _ => rfl)
    ?_ ?_ (ClearRules.opens []ₒ (readSent Run.clear))
  · intro _ l y
    obtain rfl := sent_label y
    rfl
  · intros; rfl

end QuodLibraryTests.Commitment.Premises.Clear

end
