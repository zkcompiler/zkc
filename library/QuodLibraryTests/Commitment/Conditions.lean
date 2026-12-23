module

public import QuodLibrary.Commitment.Presentation

/-! The side conditions of a presentation, at one bit.

A binding commitment to one bit (`binding`): the commitment and the reply are bits, the payload read
is the bit itself, and the check passes an assertion whose reply is its commitment and whose
evidence is true (`valid`). It is separate at `valid` (`separate`), a list of valid assertions does
not break it (`accounted`), its referee returns false (`referee`), and its game is bounded by zero
(`bound`).

The reversed presentation (`change`) negates commitments, replies and the payloads taken back, and
keeps positions and evidence. The rules at `change` are separate (`individually`), a prover that
keeps the payload opens them (`opens`), and their game is bounded by zero (`game`). One commitment
with two replies breaks them (`two_replies`), and their images break `binding` (`carried`). Their
check of the two fails and verifies one assertion (`checked_pair`, `credited`), which alone does not
break them (`verified_alone`).

Each side condition fails where one map changes: a constant map of declarations
(`collapse_declarations`) or of replies (`collapse_replies`) is not injective, and the read is not
carried across where the payload is not taken back (`read_unflipped`, `payload_unflipped`). A prover
that commits to the negation (`otherRoot`) or presents false evidence (`otherEvidence`) fails the
condition on the commit or on the presentation (`altered_commit`, `altered_present`), and does not
open the rules (`single`, `wrong_root`, `wrong_evidence`). The rules at the presentation are not
separate at the test that every assertion passes (`no_blanket_pass`). -/

@[expose] public section

/-! ## A binding commitment to one bit, and its game bounded by zero -/

namespace QuodLibraryTests.Commitment.Conditions

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open scoped Classical

/-- A bit at the one label. -/
abbrev Bit (_ : Unit) := Bool
/-- The one position at the one label. -/
abbrev Place (_ : Unit) := Unit
/-- An assertion of bits: a commitment, a reply and evidence, each a bit. -/
abbrev Item := Assertion Bit Place Bit Bit

/-- The read of a payload: the payload itself. -/
def value (_ : Unit) (b : Bool) (_ : Unit) := b

/-- The assertion at a commitment, a reply and evidence. -/
def item (root reply evidence : Bool) : Item := ⟨(),root,(),reply,evidence⟩

/-- An assertion is valid where its reply is its commitment and its evidence is true. -/
def valid (a : Item) : Prop := a.2.1 = a.2.2.2.1 ∧ a.2.2.2.2 = true

/-- **A binding commitment to one bit**: the read is the payload itself, the commitment binds, and
the check tests each assertion for `valid`. -/
noncomputable def binding : Rules []ₒ Bit Bit Place Bit Bit where
  read := value
  holding _ := .binds
  check := checkEach fun a => if valid a then pure ⟨⟩ else failure

/-- `binding` is separate at `valid`. -/
theorem separate (answers : QueryImpl []ₒ Id) : Separate binding answers valid := by
  intro items
  unfold binding
  rw [checkEach_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  split <;> simp_all

/-- The check of a list is a report returned with no query, and every assertion that the report
accepts is valid. -/
theorem checked (items : List Item) :
    ∃ report, binding.check items = pure report ∧ ∀ a ∈ report.accepted items, valid a := by
  induction items with
  | nil => exact ⟨.pass, rfl, by simp [Report.accepted]⟩
  | cons a items ih =>
    obtain ⟨report, checked, ok⟩ := ih
    dsimp only [binding] at checked ⊢
    simp only [checkEach, checked]
    by_cases good : valid a
    · cases report <;> simp_all [Report.accepted, OptionT.run_pure]
    · exact ⟨.fail (report.accepted items), by simp [good], ok⟩

/-- A list of valid assertions does not break `binding`, at any commitments seen. -/
theorem accounted (seen : Seen []ₒ Unit Bit) (items : List Item)
    (ok : ∀ a ∈ items, valid a) : ¬ binding.Broken seen items := by
  rintro (⟨_,_,_,_,_,_,_,h,_⟩ | ⟨l,root,_,_,impossible⟩)
  · cases h
  · obtain ⟨p,r,e,member,neq⟩ := impossible root
    exact neq (ok _ member).1.symm

variable {τ : Type} (tariff : Unit → Nat) (count work : Nat)
  (world : QueryImpl []ₒ (StateT τ ProbComp))

/-- The referee of `binding` returns false at every state and list. -/
theorem referee (state : CommitmentPackage.Trace τ []ₒ Unit Bit) (items : List Item) :
    binding.referee tariff count work world state items = pure false := by
  unfold Rules.referee
  split
  · obtain ⟨report, done, ok⟩ := checked items
    simp [done, accounted _ _ ok]
  · rfl

/-- The game of `binding` is bounded by zero. -/
theorem bound (start : τ) :
    (binding.game tariff count work world start []).bounded (fun _ => 0) := by
  intro budget player _
  simp only [Rules.game]
  simp [referee]

end QuodLibraryTests.Commitment.Conditions

/-! ## The reversed presentation: separate, opened and bounded -/

namespace QuodLibraryTests.Commitment.Conditions

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open scoped Classical

/-- The negation of a bit. -/
def invert : ∀ l : Unit, Bit l → Bit l := fun _ b => !b

/-- The negation of the negation of a bit is the bit. -/
theorem inverse (l : Unit) (b : Bool) : invert l (invert l b) = b :=
  Bool.not_not b

/-- **The reversed presentation of `binding`**: the label and the positions and evidence are kept,
and commitments, replies and payloads taken back are negated. -/
noncomputable def change : Presentation (C := Bit) (E := Bit) binding value where
  label := id
  com := invert
  position _ := id
  reply := invert
  evidence _ := id
  back := invert
  apart := by
    rintro ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩ eq
    have h := congrArg (fun x : (l : Unit) × Bit l => invert () x.2) eq
    change invert () (invert () a) = invert () (invert () b) at h
    rw [inverse, inverse] at h
    cases h
    rfl
  replies l := Function.LeftInverse.injective (inverse l)
  reads _ _ _ := inverse _ _

/-- A prover of `binding` that keeps nothing, commits a payload as itself and presents true. -/
def target : Prover []ₒ Bit Bit Place Bit where
  Kept _ := Unit
  commit _ b := pure (b, ())
  present _ _ _ _ := pure true

/-- A prover that keeps the payload, commits a payload as itself and presents true. -/
def localProver : Prover []ₒ Bit Bit Place Bit where
  Kept := Bit
  commit _ b := pure (b,b)
  present _ _ _ _ := pure true

/-- `target` opens `binding`. -/
theorem honest : Opens binding target := by
  intro answers items issued
  apply (separate answers items).mpr
  intro a member
  obtain ⟨_, _, _, rfl⟩ := issued a member
  exact ⟨rfl,rfl⟩

/-- The answers of the empty primitive. -/
def answers : QueryImpl []ₒ Id := ⟨fun q => nomatch q⟩

/-- The world of the empty primitive, with the state `Unit`. -/
def world : QueryImpl []ₒ (StateT Unit ProbComp) := ⟨fun q => nomatch q⟩

/-- The rules at `change` are separate at the validity of the image. -/
theorem individually : Separate change.rules answers (fun a => valid (change.item a)) :=
  change.separate answers valid (separate answers)

/-- `localProver` opens the rules at `change`. -/
theorem opens : Opens change.rules localProver :=
  change.opens localProver target invert (fun _ _ => ())
    inverse (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) honest

/-- The game of the rules at `change` is bounded by zero. -/
theorem game :
    (change.rules.game (fun _ => 1) 2 2 world () []).bounded (fun _ => 0) :=
  change.game (fun _ => 1) 2 2 world () [] _ (bound _ _ _ world ())

/-- The check of the rules at `change` passes at two honest assertions of `localProver`, one for
each bit. -/
theorem two_issues :
    (simulateQ answers (change.rules.check
      [item true true true, item false false true])).run = .pass := by
  apply opens
  intro a mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact ⟨(),true,(),rfl⟩
  · obtain rfl := List.mem_singleton.mp rest
    exact ⟨(),false,(),rfl⟩

end QuodLibraryTests.Commitment.Conditions

/-! ## Two replies at one commitment break the rules, and a failed check verifies one -/

namespace QuodLibraryTests.Commitment.Conditions

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open scoped Classical

/-- An assertion at the commitment false, the reply false and the evidence true. -/
def left : Item := item false false true
/-- An assertion at the commitment false, the reply true and the evidence true. -/
def right : Item := item false true true

/-- `left` and `right` break the rules at `change`: no payload gives both replies at their one
commitment. -/
theorem two_replies (seen : Seen []ₒ Unit Bit) : change.rules.Broken seen [left,right] := by
  right
  refine ⟨(),false,rfl,⟨(),false,true,List.mem_cons_self⟩,?_⟩
  intro b
  cases b
  · exact ⟨(),true,true,List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩
  · exact ⟨(),false,true,List.mem_cons_self, by decide⟩

/-- The images of `left` and `right` break `binding` at the history at the images. -/
theorem carried (seen : Seen []ₒ Unit Bit) :
    binding.Broken (change.history seen) ([left,right].map change.item) :=
  change.broken (fun _ h => List.mem_map_of_mem h) (two_replies seen)

/-- The images of `right` and `left` are two assertions. -/
theorem distinguish : change.item right ≠ change.item left := by
  intro eq
  have bad := congrArg (fun a : Item => a.2.2.2.1) eq
  cases bad

/-- At the failure that verifies the image of `left`, the returned report accepts `left` alone. -/
theorem credited :
    Report.accepted [left,right]
      (change.returned [left,right] (.fail [change.item left])) = [left] := by
  simp [Presentation.returned, Report.accepted, distinguish]

/-- `left` alone does not break the rules at `change`. -/
theorem verified_alone (seen : Seen []ₒ Unit Bit) : ¬change.rules.Broken seen [left] := by
  intro bad
  have bad' : binding.Broken (change.history seen) [change.item left] :=
    change.broken (by intro a h; obtain rfl := List.mem_singleton.mp h; simp) bad
  apply accounted _ _ _ bad'
  intro a h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨rfl,rfl⟩

/-- The check of `left` and `right` at the rules at `change` fails and verifies `left`. -/
theorem checked_pair :
    (simulateQ answers (change.rules.check [left,right])).run =
      .fail [left] := by
  unfold Presentation.rules
  rw [simulateQ_map]
  have a : binding.check [change.item left,change.item right] =
      pure (.fail [change.item left]) := by
    have yes : valid (change.item left) := ⟨rfl,rfl⟩
    have no : ¬ valid (change.item right) := fun h => by cases h.1
    simp only [binding, checkEach]
    erw [ite_eq_left yes, ite_eq_right no]
    rfl
  simp [a, distinguish]

end QuodLibraryTests.Commitment.Conditions

/-! ## Each side condition fails where one map, the commit or the presentation changes -/

namespace QuodLibraryTests.Commitment.Conditions

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open scoped Classical

/-- A map of declarations that sends every commitment to false is not injective. -/
theorem collapse_declarations :
    ¬ Function.Injective fun x : (l : Unit) × Bit l =>
      (⟨change.label x.1, false⟩ : (l : Unit) × Bit l) := by
  intro h
  have bad := h (a₁ := ⟨(),false⟩) (a₂ := ⟨(),true⟩) rfl
  cases bad

/-- A map of replies that sends every reply to false is not injective. -/
theorem collapse_replies : ¬ Function.Injective fun _ : Bool => false := by
  intro h
  have bad : false = true := h rfl
  cases bad

/-- The image of the read of a payload is not, at every payload, the rules' read of the payload
itself at the image of the position. -/
theorem read_unflipped :
    ¬ ∀ l b p, change.reply l (value l b p) =
      binding.read (change.label l) b (change.position l p) := by
  intro h
  cases h () true ()

/-- `change` does not take every payload back to itself. -/
theorem payload_unflipped : ¬ ∀ l b, change.back l b = b := by
  intro h
  cases h () true

/-- `localProver` with a commit to the negation of the payload. -/
def otherRoot : Prover []ₒ Bit Bit Place Bit :=
  { localProver with commit := fun _ b => pure (!b,b) }

/-- `localProver` with the evidence false. -/
def otherEvidence : Prover []ₒ Bit Bit Place Bit :=
  { localProver with present := fun _ _ _ _ => pure false }

/-- The commitment of `target` at the image of a payload is not, at every payload, the image of the
commitment of `otherRoot`. -/
theorem altered_commit :
    ¬ (∀ (h : QueryImpl []ₒ Id) l y,
      let made := (simulateQ h (otherRoot.commit l y)).run
      (simulateQ h (target.commit (change.label l) (invert l y))).run =
        (change.com l made.1, ())) := by
  intro h
  cases h answers () true

/-- The evidence of `target` at the image of a position is not, at every payload and position, the
image of the evidence of `otherEvidence`. -/
theorem altered_present :
    ¬ (∀ (h : QueryImpl []ₒ Id) l y (k : otherEvidence.Kept l) p,
      (simulateQ h (target.present _ (invert l y) () (change.position l p))).run =
        change.evidence l (simulateQ h (otherEvidence.present l y k p)).run) := by
  intro h
  cases h answers () true true ()

/-- A prover that opens the rules at `change` gives, at the payload true, an honest assertion whose
image is valid. -/
theorem single (A : Prover []ₒ Bit Bit Place Bit) (h : Opens change.rules A) :
    valid (change.item (honestAssertion change.rules A answers () true ())) := by
  let a := honestAssertion change.rules A answers () true ()
  have ok : (simulateQ answers (change.rules.check [a])).run = .pass := by
    apply h
    intro x member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨(),true,(),rfl⟩
  exact (individually [a]).mp ok a List.mem_cons_self

/-- `otherRoot` does not open the rules at `change`. -/
theorem wrong_root : ¬ Opens change.rules otherRoot := by
  intro h
  cases (single otherRoot h).1

/-- `otherEvidence` does not open the rules at `change`. -/
theorem wrong_evidence : ¬ Opens change.rules otherEvidence := by
  intro h
  cases (single otherEvidence h).2

/-- The rules at `change` are not separate at the test that every assertion passes. -/
theorem no_blanket_pass : ¬ Separate change.rules answers (fun _ => True) := by
  intro h
  have yes := (h [left,right]).mpr (by simp)
  rw [checked_pair] at yes
  cases yes

end QuodLibraryTests.Commitment.Conditions

end
