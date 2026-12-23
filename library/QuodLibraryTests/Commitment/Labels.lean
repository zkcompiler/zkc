module

public import QuodLibraryTests.Commitment.Premises
public import Demonstrandum.Bridge.Opening.Budget

/-! The labels and the interaction at names of the stage of the two uses. A payload, an evidence
and a position are at the one label served (`sent_label`, `evidence_label`, `query_label`), where
the stage's payload is a vector of three read at the position (`vector_read`). The interaction at
names of the stage hears one handle at that label and then draws a coin (`hearing`, `kinds`,
`heard`), and its decision asks two queries, so it is bounded at any tariff by two occurrences and
twice the tariff at the label served (`two_asks`). -/

@[expose] public section

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

/-- A payload of the stage: a vector of three naturals. -/
abbrev Vector := Fin 3 → Nat
/-- A digest of one byte. -/
abbrev Word := QuodLibrary.HashTree.Digest 1
/-- An input of the tree's hashes: the bytes of a leaf, or a pair of digests. -/
abbrev Input := List UInt8 ⊕ Word × Word
/-- The coins of the stage. -/
abbrev Coins := CoinOf J
/-- A list of chunks of bytes. -/
abbrev Chunks := List (List UInt8)
/-- A heard value at chunks: a plain chunk, or the name of a handle at a label. -/
abbrev Labelled := Heard (List UInt8) OracleLabel (Name OracleLabel)
/-- The key of the kind of the stage. -/
abbrev Tag := key% "vector"

/-- The position `p` at the label served. -/
def address (p : Fin 3) : QueryPosition J served := ⟨p, by decide +kernel⟩

/-- The read of a vector at a position of the label served is its entry at the position. -/
theorem vector_read (payload : Vector) (p : QueryPosition J served) :
    J.read served payload p = payload p.val := by kernel_rfl

/-- The read of a payload that is committed at a position. -/
def readSent (uses : List Use) (l : OracleLabel) (payload : SentOf J (groundsOf uses) l)
    (position : QueryPosition J l) : AnswerOf J l := J.read l payload.val position

/-- A payload that is committed is at the label served. -/
theorem sent_label {uses : List Use} [One uses] {l : OracleLabel}
    (payload : SentOf J (groundsOf uses) l) : l = served :=
  only_served uses One.one payload.property

/-- A label with evidence is the label served. -/
theorem evidence_label {uses : List Use} [One uses] {l : OracleLabel}
    (proof : EvidenceOf J (groundsOf uses) l) : l = served := by
  cases h : (groundsOf uses).serves l with
  | true => exact only_served uses One.one h
  | false =>
    unfold EvidenceOf at proof
    rw [(unserved_types h).2] at proof
    exact nomatch proof

/-- A label with a position is the label served. -/
theorem query_label (l : OracleLabel) (p : QueryPosition J l) : l = served := by
  have ok := p.property
  rcases l with ⟨kind, sizes, types⟩
  by_cases same : Run.kind.key = kind
  · subst kind
    change admits (jointAt 3) (Run.kind.operation .query) sizes types = true at ok
    have good := readable_of_admits (kind := Run.kind) ok
    obtain rfl := List.length_eq_zero_iff.mp (show sizes.length = 0 from good.count)
    obtain rfl := List.length_eq_zero_iff.mp (show types.length = 0 from good.length)
    rfl
  · change Tag ≠ kind at same
    simp [Tag] at same
    simp [OracleLabel.admitted, Vocabulary.kind?, jointAt, QuodLibraryTests.VectorStage.vectorOf,
      same] at ok

/-- The interaction at names of the stage: its hearer and its decision that asks twice, at the
claim of the unit. -/
noncomputable abbrev names := namesOf J 0 (hearerAt 3) (decisionAt 3 2) [] claim

/-- The kind of the place after the values heard: before any, an oracle message at the label
served; after one, an end. -/
def kindAt (_ : El J.carrier claim) : List Labelled → Option (Option OracleLabel)
  | [] => some (some served)
  | _ => none

/-- The coin of the stage: a natural below three. -/
abbrev draw : CoinTypeOf (jointAt 3) := ⟨.bounded 3, by decide +kernel⟩

/-- The handle at the kind's label that a heard value reads as, if any. -/
def acceptedHandle (m : Labelled) :=
  heardChunk J 0 (.handle Tag [] []) m

/-- The hearing after one heard value: a rejection where it reads as no handle, and otherwise a
coin drawn, then the handle and the coin. -/
def afterHandle (m : Labelled) :
    Hearing Labelled (CoinTypeOf (jointAt 3)) (CoinOf J) (Val J.carrier) :=
  match acceptedHandle m with
  | none => .reject
  | some h => .coin draw fun p =>
    .done (.tuple [encode J.carrier (.handle Tag [] []) h, .nat p.val])

/-- The hearing of the interaction at names at any claim hears one value, then goes on as
`afterHandle`. -/
theorem hearing (stated : El J.carrier claim) : names.hearing stated = .hear afterHandle := by
  kernel_rfl

/-- What the hearing hears at a place is fixed by the values heard before it, as `kindAt` says. -/
theorem kinds : names.KindsByPlace kindAt := by
  intro stated
  rw [hearing, Hearing.KindsByPlace]
  refine ⟨some served, rfl, fun m => ⟨fun other => ?_, ?_⟩⟩
  · have no : acceptedHandle m = none :=
      heardChunk_handle J 0 served m other
    unfold afterHandle
    rw [no]
  · unfold afterHandle
    cases acceptedHandle m with
    | none => trivial
    | some _ => intro; rfl

/-- The hearing at any claim hears at most one value. -/
theorem heard (stated : El J.carrier claim) : (names.hearing stated).heardAtMost 1 := by
  rw [hearing]
  intro m
  unfold afterHandle
  cases acceptedHandle m with
  | none => trivial
  | some _ => intro; trivial

/-- **A decision of the stage is repriced at any tariff**: a decision that fits the tariff 1 at a
count and a work fits any tariff at the count and the count times the tariff at the label served,
since every query is at that label. -/
theorem reprice {α : Type}
    {program : OracleComp (Queries OracleLabel (Name OracleLabel) (QueryPosition J) (AnswerOf J)) α}
    {count work : Nat} (tariff : OracleLabel → Nat)
    (fits : Opening.Fits (fun _ => 1) program count work) :
    Opening.Fits tariff program count (count * tariff served) := by
  induction program using OracleComp.inductionOn generalizing count work with
  | pure _ => trivial
  | query_bind q next ih =>
    change 0 < count ∧ 1 ≤ work ∧ ∀ a, Opening.Fits (fun _ => 1) (next a)
      (count - 1) (work - 1) at fits
    cases count with
    | zero => exact (Nat.lt_irrefl 0 fits.1).elim
    | succ n =>
      change 0 < n + 1 ∧ tariff q.1 ≤ (n + 1) * tariff served ∧
        ∀ a, Opening.Fits tariff (next a) n ((n + 1) * tariff served - tariff q.1)
      have eq := congrArg tariff (query_label q.1 q.2.2)
      rw [eq, Nat.succ_mul, Nat.add_sub_cancel]
      exact ⟨by omega, Nat.le_add_left _ _, fun a => ih a (fits.2.2 a)⟩

/-- **The decision of the stage is bounded at two queries**: at any tariff, the interaction at names
is bounded at the count 2 and the work of twice the tariff at the label served. -/
theorem two_asks (tariff : OracleLabel → Nat) :
    Opening.Bounded names tariff 2 (2 * tariff served) := by
  intro stated view
  let price : Performing := fun _ _ => Cost.one (.operation (.ofKind Tag .query))
  have pays : Charges J (fun _ => 1) price
      (.operation (.ofKind Tag .query)) (.operation (.ofKind Tag .query)) :=
    fun _ _ _ => ⟨le_rfl, le_rfl⟩
  have cost : costIn (decisionAt 3 2) price [] (.operation (.ofKind Tag .query)) = 2 := by
    kernel_rfl
  have fits := fits_of_within pays (within_meaning (I := J)
    (decisionAt 3 2) price [] [encode J.carrier claim stated, view])
  rw [cost] at fits
  exact reprice tariff fits

end QuodLibraryTests.Commitment.Premises

end
