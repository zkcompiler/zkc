module

public import QuodLibrary.Commitment.Sides
public import QuodLibrary.Commitment.Presentation
public import Demonstrandum.Bridge.Opening.Services
public import Demonstrandum.Theory.Opening.Uncommitted

/-!
# Sides of the labels, each with its bound, together

A commitment serves some labels of code. What it gives of soundness at them is a record
(`Side`): rules at the code's types whose read is the interpretation's, the condition of an
assertion that the rules check (`Opening.Separate`), a tariff, and a bound of the rules' game over
the commitment's primitive. A deployment has several commitments, each over its own hash, and
its game is over the primitive of the table's list of hashes. This module puts sides together.

- **Two sides beside each other** (`Side.beside`): a side at the labels that a predicate holds of
  and a side at the others, each over its own primitive, are a side at every label over the sum of
  the primitives. Its condition is the condition of the side of the label, and its loss is the sum
  of the two.
- **A side along a map of labels** (`Side.pull`): a side at some labels is a side at labels that go
  to them one to one, so a unit states its side at the labels that its use serves and a deployment
  has it at its own type of them.
- **A side with one hash before the sides of a list of hashes** (`Side.cons`): over the primitive
  of the list with the hash at its head, at its random functions and its classes.
- **Labels with no commitment** (`Side.none`): over the primitive of no hash, with no loss.

**The test of the code by side** (`TestsAt`): the test that the code gives decides the condition
of a side at its labels, at fixed functions. Two sides that the test decides are decided together
(`TestsAt.beside`), and at every label of code this is the test of a deployment
(`TestsAt.tests`, `Demonstrandum.Opening.Tests`). The verdict is said as a Boolean that the test
gives, so no statement holds an instance that decides the condition.

**The prover's side** (`Side.Honest`): a prover of the payloads that are sent, whose honest
occurrence (`honestAt`) meets the condition of the side. What the two programs of the code owe it
is said by label (`CommitsAt`). Both go beside each other, along a map of labels, over the head of
a list of hashes and to labels that no commitment serves, as the sides do. At every label of code
the honest prover opens the side's rules (`Side.Honest.opens`) and the programs are those of a
deployment (`CommitsAt.commits`, `Demonstrandum.Opening.Commits`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open scoped Classical

variable {v : Vocabulary} {I : Interpretation v}

/-- The classes of a list of hashes with a head. -/
theorem classes_cons (hash : HashService I) (rest : List (HashService I)) :
    HashService.classes (hash :: rest) =
      twoClasses (Hashed.classes hash.Input hash.counted) (HashService.classes rest) := rfl

/-- The random functions of a list of hashes with a head. -/
theorem world_cons (hash : HashService I) (rest : List (HashService I)) :
    (HashService.spec (hash :: rest)).randomOracle =
      ((hash.Input →ₒ hash.Digest) + HashService.spec rest).randomOracle := by
  congr 1
  funext asked
  cases asked <;> rfl

section Same

variable {ι L : Type} {prim : OracleSpec.{0, 0} ι} {C Y N R E : L → Type}

/-- The presentation of rules at their own types. -/
def Presentation.same (P : Opening.Rules prim C Y N R E) (read : ∀ l, Y l → N l → R l)
    (reads : P.read = read) : Presentation (C := C) (E := E) P read where
  label := id
  com _ := id
  position _ := id
  reply _ := id
  evidence _ := id
  back _ := id
  apart := fun _ _ equal => equal
  replies _ := fun _ _ equal => equal
  reads l payload place := by subst reads; rfl

end Same

variable (I) (g : Grounds) {L : Type} (lab : L → OracleLabel)

/-- Rules at the code's types, at labels of code. -/
abbrev RulesAt {ι : Type} (prim : OracleSpec.{0, 0} ι) :=
  Opening.Rules prim (fun l : L => ComOf I g (lab l)) (fun l => PayloadOf I (lab l))
    (fun l => QueryPosition I (lab l)) (fun l => AnswerOf I (lab l))
    (fun l => EvidenceOf I g (lab l))

/-- An assertion at the code's types, at labels of code. -/
abbrev AssertionAt :=
  Opening.Assertion (fun l : L => ComOf I g (lab l)) (fun l => QueryPosition I (lab l))
    (fun l => AnswerOf I (lab l)) (fun l => EvidenceOf I g (lab l))

/-- The side of soundness of some labels: rules, the condition of an assertion, and the bound. -/
structure Side {ι : Type} (prim : OracleSpec.{0, 0} ι)
    (world : QueryImpl prim (StateT prim.QueryCache ProbComp))
    (classes : List (Key × (ι → Bool))) where
  rules : RulesAt I g lab prim
  reads : rules.read = fun l => I.read (lab l)
  valid : QueryImpl prim Id → AssertionAt I g lab → Prop
  separate : ∀ answers, Opening.Separate rules answers (valid answers)
  tariff : L → Nat
  loss : Nat → Nat → Budget → ENNReal
  bounded : ∀ [DecidableEq L] [∀ l, DecidableEq (ComOf I g (lab l))] (count work : Nat),
    (rules.game tariff count work world ∅ classes).bounded (loss count work)

section Beside

variable {I g lab}
variable {ι κ : Type} {prim₁ : OracleSpec.{0, 0} ι} {prim₂ : OracleSpec.{0, 0} κ}
  [DecidableEq ι] [∀ i, SampleableType (prim₁.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (prim₂.Range i)]
  {classes₁ : List (Key × (ι → Bool))} {classes₂ : List (Key × (κ → Bool))}
  (p : L → Prop) [DecidablePred p]
  (one : Side I g (fun l : { l // p l } => lab l.val) prim₁ prim₁.randomOracle classes₁)
  (two : Side I g (fun l : { l // ¬ p l } => lab l.val) prim₂ prim₂.randomOracle classes₂)

/-- The two sides at every label. -/
noncomputable def Side.presented :
    Presentation (C := fun l => ComOf I g (lab l)) (E := fun l => EvidenceOf I g (lab l))
      (one.rules.separate two.rules) (fun l => I.read (lab l)) :=
  Presentation.bySide (read := fun l => I.read (lab l)) p
    (Presentation.same one.rules _ one.reads) (Presentation.same two.rules _ two.reads)

/-- Two sides of the labels, each over its own primitive, as one over the sum. -/
noncomputable def Side.beside :
    Side I g lab (prim₁ + prim₂) (prim₁ + prim₂).randomOracle (twoClasses classes₁ classes₂) where
  rules := (Side.presented p one two).rules
  reads := rfl
  valid answers a :=
    sideTest (one.valid ⟨fun asked => answers (.inl asked)⟩)
      (two.valid ⟨fun asked => answers (.inr asked)⟩) ((Side.presented p one two).item a)
  separate answers := by
    apply (Side.presented p one two).separate answers
    apply Opening.Separate.sum
    · intro items
      simp only [Opening.Rules.extend, simulateQ_liftComp_restrict]
      exact one.separate _ items
    · intro items
      simp only [Opening.Rules.extend, simulateQ_liftComp_restrict]
      exact two.separate _ items
  tariff l := Sum.elim one.tariff two.tariff ((Side.presented p one two).label l)
  loss count work budget := one.loss count work budget + two.loss count work budget
  bounded := fun count work =>
    (Side.presented p one two).game (Sum.elim one.tariff two.tariff) count work _ ∅ _ _
      ((one.rules.independent two.rules one.tariff two.tariff count work classes₁ classes₂).bounded
        (one.bounded count work) (two.bounded count work))

end Beside

section Pull

variable {I g lab}
variable {ι : Type} {prim : OracleSpec.{0, 0} ι}
  {world : QueryImpl prim (StateT prim.QueryCache ProbComp)} {classes : List (Key × (ι → Bool))}
  {K : Type} (into : K → L) (apart : Function.Injective into)

/-- Rules at some labels, at labels that go to them one into one. -/
def Presentation.along (P : RulesAt I g lab prim) (reads : P.read = fun l => I.read (lab l)) :
    Presentation (L := K) (C := fun k => ComOf I g (lab (into k)))
      (E := fun k => EvidenceOf I g (lab (into k))) P (fun k => I.read (lab (into k))) where
  label := into
  com _ := id
  position _ := id
  reply _ := id
  evidence _ := id
  back _ := id
  apart := by
    rintro ⟨k, c⟩ ⟨k', c'⟩ equal
    obtain ⟨labels, values⟩ := Sigma.mk.inj_iff.mp equal
    obtain rfl := apart labels
    exact congrArg _ (eq_of_heq values)
  replies _ := fun _ _ equal => equal
  reads k payload place :=
    (congrFun (congrFun (congrFun reads (into k)) payload) place).symm

/-- **A side at some labels is a side at labels that go to them one into one**: a unit states its
side at the labels that its use serves, and a deployment has it at its own type of them. -/
noncomputable def Side.pull (side : Side I g lab prim world classes) :
    Side I g (fun k => lab (into k)) prim world classes where
  rules := (Presentation.along into apart side.rules side.reads).rules
  reads := rfl
  valid answers a :=
    side.valid answers ((Presentation.along into apart side.rules side.reads).item a)
  separate answers :=
    (Presentation.along into apart side.rules side.reads).separate answers _ (side.separate answers)
  tariff k := side.tariff (into k)
  loss := side.loss
  bounded := fun count work =>
    (Presentation.along into apart side.rules side.reads).game side.tariff count work _ ∅ _ _
      (side.bounded count work)

end Pull

section Table

variable {I g lab}

/-- A side with one hash before the sides of a list of hashes: the whole is over the primitive of
the list with the hash at its head, at its random functions and its classes. -/
noncomputable def Side.cons (p : L → Prop) [DecidablePred p] (hash : HashService I)
    (hashes : List (HashService I))
    (side : Side I g (fun l : { l // p l } => lab l.val) (hash.Input →ₒ hash.Digest)
      (hash.Input →ₒ hash.Digest).randomOracle (Hashed.classes hash.Input hash.counted))
    (rest : Side I g (fun l : { l // ¬ p l } => lab l.val) (HashService.spec hashes)
      (HashService.spec hashes).randomOracle (HashService.classes hashes)) :
    Side I g lab (HashService.spec (hash :: hashes))
      (HashService.spec (hash :: hashes)).randomOracle (HashService.classes (hash :: hashes)) :=
  let both := Side.beside p side rest
  { rules := both.rules
    reads := both.reads
    valid := both.valid
    separate := both.separate
    tariff := both.tariff
    loss := both.loss
    bounded := fun count work => by
      rw [world_cons]
      exact both.bounded count work }

/-- Labels with no commitment and no evidence, over the primitive of no hash. -/
noncomputable def Side.none (noCom : ∀ l, ComOf I g (lab l) → False)
    (noEvidence : ∀ l, EvidenceOf I g (lab l) → False) :
    Side I g lab (HashService.spec (I := I) []) (HashService.spec (I := I) []).randomOracle
      (HashService.classes []) where
  rules := (unservedPresentation []ₒ (fun l => I.read (lab l)) noCom noEvidence).rules
  reads := rfl
  valid _ _ := True
  separate answers :=
    (unservedPresentation []ₒ (fun l => I.read (lab l)) noCom noEvidence).separate answers
      (fun _ => True) fun _ => iff_of_true rfl fun _ _ => trivial
  tariff _ := 0
  loss _ _ _ := 0
  bounded := fun count work =>
    (unservedPresentation []ₒ (fun l => I.read (lab l)) noCom noEvidence).game (fun _ => 0)
      count work _ ∅ _ _
      ((unserved []ₒ fun l => I.read (lab l)).game_bounded_of_isEmpty _ _ _ _ _ _)

end Table

section TestsBySide

variable {I g lab}

/-- The test of the code decides a side's condition, at the labels of the side. -/
def TestsAt (test : Occurrence I g → Process I Bool)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (valid : AssertionAt I g lab → Prop) : Prop :=
  ∀ (l : L) (said : ComOf I g (lab l) × QueryPosition I (lab l) × AnswerOf I (lab l) ×
      EvidenceOf I g (lab l)),
    ∃ verdict : Bool, simulateQ (settling I fixed) (test ⟨lab l, said⟩) = pure verdict ∧
      (verdict = true ↔ valid ⟨l, said⟩)

variable {ι κ : Type} {prim₁ : OracleSpec.{0, 0} ι} {prim₂ : OracleSpec.{0, 0} κ}
  [DecidableEq ι] [∀ i, SampleableType (prim₁.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (prim₂.Range i)]
  {classes₁ : List (Key × (ι → Bool))} {classes₂ : List (Key × (κ → Bool))}
  (p : L → Prop) [DecidablePred p]
  (one : Side I g (fun l : { l // p l } => lab l.val) prim₁ prim₁.randomOracle classes₁)
  (two : Side I g (fun l : { l // ¬ p l } => lab l.val) prim₂ prim₂.randomOracle classes₂)

/-- The test decides the condition of two sides together where it decides that of each. -/
theorem TestsAt.beside {test : Occurrence I g → Process I Bool}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl (prim₁ + prim₂) Id)
    (first : TestsAt (lab := fun l : { l // p l } => lab l.val) test fixed
      (one.valid ⟨fun asked => answers (.inl asked)⟩))
    (second : TestsAt (lab := fun l : { l // ¬ p l } => lab l.val) test fixed
      (two.valid ⟨fun asked => answers (.inr asked)⟩)) :
    TestsAt (lab := lab) test fixed ((Side.beside p one two).valid answers) := by
  intro l said
  by_cases side : p l
  · obtain ⟨verdict, ran, decided⟩ := first ⟨l, side⟩ said
    refine ⟨verdict, ran, decided.trans ?_⟩
    have image : (Side.presented p one two).item ⟨l, said⟩ = inLeft ⟨⟨l, side⟩, said⟩ := by
      have point := Presentation.sidePoint_first (C := fun l => ComOf I g (lab l))
        (E := fun l => EvidenceOf I g (lab l)) (read := fun l => I.read (lab l)) p
        (Presentation.same one.rules _ one.reads) (Presentation.same two.rules _ two.reads) side
      simp only [Presentation.item, Side.presented, Presentation.bySide]
      rw [point]
      rfl
    show _ ↔ sideTest _ _ _
    rw [image]
    rfl
  · obtain ⟨verdict, ran, decided⟩ := second ⟨l, side⟩ said
    refine ⟨verdict, ran, decided.trans ?_⟩
    have image : (Side.presented p one two).item ⟨l, said⟩ = inRight ⟨⟨l, side⟩, said⟩ := by
      have point := Presentation.sidePoint_second (C := fun l => ComOf I g (lab l))
        (E := fun l => EvidenceOf I g (lab l)) (read := fun l => I.read (lab l)) p
        (Presentation.same one.rules _ one.reads) (Presentation.same two.rules _ two.reads) side
      simp only [Presentation.item, Side.presented, Presentation.bySide]
      rw [point]
      rfl
    show _ ↔ sideTest _ _ _
    rw [image]
    rfl

/-- At every label of code, the test by side is the test of the deployment. -/
theorem TestsAt.tests {test : Occurrence I g → Process I Bool}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    {valid : Occurrence I g → Prop} [DecidablePred valid]
    (decided : TestsAt (lab := fun l : OracleLabel => l) test fixed valid) :
    Tests I g test fixed valid := by
  rintro ⟨l, said⟩
  obtain ⟨verdict, ran, iff⟩ := decided l said
  rw [ran]
  exact congrArg pure (Bool.eq_iff_iff.mpr (iff.trans (decide_eq_true_iff).symm))

/-- The test decides the condition of a side along a map of labels where it decides the side's. -/
theorem TestsAt.pull {ι : Type} {prim : OracleSpec.{0, 0} ι}
    {world : QueryImpl prim (StateT prim.QueryCache ProbComp)} {classes : List (Key × (ι → Bool))}
    {K : Type} (into : K → L) (apart : Function.Injective into)
    (side : Side I g lab prim world classes) {test : Occurrence I g → Process I Bool}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl prim Id) (decided : TestsAt (lab := lab) test fixed (side.valid answers)) :
    TestsAt (lab := fun k => lab (into k)) test fixed ((side.pull into apart).valid answers) :=
  fun k said => decided (into k) said

/-- At labels with no commitment the test decides every condition: there is no occurrence. -/
theorem TestsAt.none {test : Occurrence I g → Process I Bool}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (noCom : ∀ l, ComOf I g (lab l) → False) (valid : AssertionAt I g lab → Prop) :
    TestsAt (lab := lab) test fixed valid :=
  fun l said => (noCom l said.1).elim

end TestsBySide

/-! ## The prover's side -/

section Honest

/-- A prover at the code's types, at labels of code, of the payloads that are sent. -/
abbrev ProverAt {ι : Type} (prim : OracleSpec.{0, 0} ι) :=
  Opening.Prover prim (fun l : L => ComOf I g (lab l)) (fun l => SentOf I g (lab l))
    (fun l => QueryPosition I (lab l)) (fun l => EvidenceOf I g (lab l))

variable {I g lab} {ι : Type} {prim : OracleSpec.{0, 0} ι}
  {world : QueryImpl prim (StateT prim.QueryCache ProbComp)} {classes : List (Key × (ι → Bool))}

/-- **The honest occurrence of a prover** at a label, a payload that is sent and a position: the
commitment that it makes, the position, what the interpretation reads of the payload there, and
the evidence that it presents from what it kept. -/
def honestAt (A : ProverAt I g lab prim) (answers : QueryImpl prim Id) (l : L)
    (payload : SentOf I g (lab l)) (place : QueryPosition I (lab l)) : AssertionAt I g lab :=
  let made := (simulateQ answers (A.commit l payload)).run
  ⟨l, made.1, place, I.read (lab l) payload.val place,
    (simulateQ answers (A.present l payload made.2 place)).run⟩

/-- **The prover's side of some labels**: a prover whose honest occurrence meets the side's
condition, at every function that answers the primitive, label, payload and position. -/
structure Side.Honest (side : Side I g lab prim world classes) where
  /-- The prover. -/
  prover : ProverAt I g lab prim
  /-- Its honest occurrence meets the condition of the side. -/
  honest : ∀ answers l payload place, side.valid answers (honestAt prover answers l payload place)

/-- **What the two programs of the code owe a prover, by label**: under fixed functions, COMMIT is
the prover's commitment with what it keeps in the code's type, and PRESENT is its evidence. -/
structure CommitsAt (programs : Programs I g) (A : ProverAt I g lab prim)
    (keptAs : ∀ l, g.serves (lab l) = true → A.Kept l → KeptOf I g (lab l))
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (answers : QueryImpl prim Id) : Prop where
  /-- COMMIT under the fixed answers is the prover's commitment. -/
  commit : ∀ l payload, simulateQ (fixedAll I fixed) (programs.commit (lab l) payload) =
    let made := (simulateQ answers (A.commit l payload)).run
    some (made.1, keptAs l payload.property made.2)
  /-- PRESENT under the fixed answers is the prover's evidence. -/
  present : ∀ l payload kept index,
    simulateQ (fixedAll I fixed)
        (programs.present (lab l) payload (keptAs l payload.property kept) index) =
      some (simulateQ answers (A.present l payload kept index)).run

end Honest

section HonestBeside

variable {I g lab}
variable {ι κ : Type} {prim₁ : OracleSpec.{0, 0} ι} {prim₂ : OracleSpec.{0, 0} κ}
  [DecidableEq ι] [∀ i, SampleableType (prim₁.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (prim₂.Range i)]
  {classes₁ : List (Key × (ι → Bool))} {classes₂ : List (Key × (κ → Bool))}
  (p : L → Prop) [DecidablePred p]

/-- The prover of two sides: at a label, the prover of its side, over the sum of the primitives.
What it keeps is what the side's prover keeps, with the side. -/
noncomputable def proverBeside
    (A : ProverAt I g (fun l : { l // p l } => lab l.val) prim₁)
    (B : ProverAt I g (fun l : { l // ¬ p l } => lab l.val) prim₂) :
    ProverAt I g lab (prim₁ + prim₂) where
  Kept l := ((side : p l) ×' A.Kept ⟨l, side⟩) ⊕ ((side : ¬ p l) ×' B.Kept ⟨l, side⟩)
  commit l payload :=
    if side : p l then
      (fun made => (made.1, Sum.inl ⟨side, made.2⟩)) <$>
        liftComp (A.commit ⟨l, side⟩ payload) (prim₁ + prim₂)
    else
      (fun made => (made.1, Sum.inr ⟨side, made.2⟩)) <$>
        liftComp (B.commit ⟨l, side⟩ payload) (prim₁ + prim₂)
  present l payload kept place :=
    match kept with
    | .inl ⟨side, kept⟩ => liftComp (A.present ⟨l, side⟩ payload kept place) (prim₁ + prim₂)
    | .inr ⟨side, kept⟩ => liftComp (B.present ⟨l, side⟩ payload kept place) (prim₁ + prim₂)

/-- What the prover of two sides keeps, in the code's type: what the side's prover keeps. -/
def keptBeside {A : ProverAt I g (fun l : { l // p l } => lab l.val) prim₁}
    {B : ProverAt I g (fun l : { l // ¬ p l } => lab l.val) prim₂}
    (first : ∀ l, g.serves (lab l.val) = true → A.Kept l → KeptOf I g (lab l.val))
    (second : ∀ l, g.serves (lab l.val) = true → B.Kept l → KeptOf I g (lab l.val)) (l : L)
    (served : g.serves (lab l) = true) : (proverBeside p A B).Kept l → KeptOf I g (lab l)
  | .inl ⟨side, kept⟩ => first ⟨l, side⟩ served kept
  | .inr ⟨side, kept⟩ => second ⟨l, side⟩ served kept

variable {one : Side I g (fun l : { l // p l } => lab l.val) prim₁ prim₁.randomOracle classes₁}
  {two : Side I g (fun l : { l // ¬ p l } => lab l.val) prim₂ prim₂.randomOracle classes₂}

/-- **The honest provers of two sides are the honest prover of the two together.** -/
noncomputable def Side.Honest.beside (A : one.Honest) (B : two.Honest) :
    (Side.beside p one two).Honest where
  prover := proverBeside p A.prover B.prover
  honest answers l payload place := by
    by_cases side : p l
    · have image : (Side.presented p one two).item
          (honestAt (proverBeside p A.prover B.prover) answers l payload place) =
          inLeft (honestAt A.prover ⟨fun asked => answers (.inl asked)⟩ ⟨l, side⟩ payload
            place) := by
        have point := Presentation.sidePoint_first (C := fun l => ComOf I g (lab l))
          (E := fun l => EvidenceOf I g (lab l)) (read := fun l => I.read (lab l)) p
          (Presentation.same one.rules _ one.reads) (Presentation.same two.rules _ two.reads) side
        simp only [honestAt, Presentation.item, Side.presented, Presentation.bySide]
        rw [point]
        simp only [Presentation.Point.first, Presentation.point, Presentation.same, proverBeside,
          side, ↓reduceDIte, simulateQ_map, simulateQ_liftComp_restrict, inLeft, id, Id.run_map]
        rfl
      show sideTest _ _ _
      rw [image]
      exact A.honest _ ⟨l, side⟩ payload place
    · have image : (Side.presented p one two).item
          (honestAt (proverBeside p A.prover B.prover) answers l payload place) =
          inRight (honestAt B.prover ⟨fun asked => answers (.inr asked)⟩ ⟨l, side⟩ payload
            place) := by
        have point := Presentation.sidePoint_second (C := fun l => ComOf I g (lab l))
          (E := fun l => EvidenceOf I g (lab l)) (read := fun l => I.read (lab l)) p
          (Presentation.same one.rules _ one.reads) (Presentation.same two.rules _ two.reads) side
        simp only [honestAt, Presentation.item, Side.presented, Presentation.bySide]
        rw [point]
        simp only [Presentation.Point.second, Presentation.point, Presentation.same, proverBeside,
          side, ↓reduceDIte, simulateQ_map, simulateQ_liftComp_restrict, inRight, id, Id.run_map]
        rfl
      show sideTest _ _ _
      rw [image]
      exact B.honest _ ⟨l, side⟩ payload place

omit [DecidableEq ι] [∀ i, SampleableType (prim₁.Range i)] [DecidableEq κ]
  [∀ i, SampleableType (prim₂.Range i)] in
/-- **The programs are the prover of two sides where they are the prover of each.** -/
theorem CommitsAt.beside {programs : Programs I g}
    {A : ProverAt I g (fun l : { l // p l } => lab l.val) prim₁}
    {B : ProverAt I g (fun l : { l // ¬ p l } => lab l.val) prim₂}
    {keptFirst : ∀ l, g.serves (lab l.val) = true → A.Kept l → KeptOf I g (lab l.val)}
    {keptSecond : ∀ l, g.serves (lab l.val) = true → B.Kept l → KeptOf I g (lab l.val)}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl (prim₁ + prim₂) Id)
    (first : CommitsAt programs A keptFirst fixed ⟨fun asked => answers (.inl asked)⟩)
    (second : CommitsAt programs B keptSecond fixed ⟨fun asked => answers (.inr asked)⟩) :
    CommitsAt (lab := lab) programs (proverBeside p A B) (keptBeside p keptFirst keptSecond)
      fixed answers where
  commit l payload := by
    by_cases side : p l
    · refine (first.commit ⟨l, side⟩ payload).trans ?_
      simp only [proverBeside, side, ↓reduceDIte, simulateQ_map, simulateQ_liftComp_restrict,
        Id.run_map]
      rfl
    · refine (second.commit ⟨l, side⟩ payload).trans ?_
      simp only [proverBeside, side, ↓reduceDIte, simulateQ_map, simulateQ_liftComp_restrict,
        Id.run_map]
      rfl
  present l payload kept index := by
    rcases kept with ⟨side, kept⟩ | ⟨side, kept⟩
    · refine (first.present ⟨l, side⟩ payload kept index).trans ?_
      simp only [proverBeside, simulateQ_liftComp_restrict]
      rfl
    · refine (second.present ⟨l, side⟩ payload kept index).trans ?_
      simp only [proverBeside, simulateQ_liftComp_restrict]
      rfl

end HonestBeside

section HonestAlong

variable {I g lab}
variable {ι : Type} {prim : OracleSpec.{0, 0} ι}
  {world : QueryImpl prim (StateT prim.QueryCache ProbComp)} {classes : List (Key × (ι → Bool))}
  {K : Type} (into : K → L) (apart : Function.Injective into)

/-- A prover at some labels, at labels that go to them. -/
def proverAlong (A : ProverAt I g lab prim) : ProverAt I g (fun k => lab (into k)) prim where
  Kept k := A.Kept (into k)
  commit k payload := A.commit (into k) payload
  present k payload kept place := A.present (into k) payload kept place

/-- The honest prover of a side is that of the side along a map of labels. -/
def Side.Honest.pull {side : Side I g lab prim world classes} (A : side.Honest) :
    (side.pull into apart).Honest where
  prover := proverAlong into A.prover
  honest answers k payload place := A.honest answers (into k) payload place

/-- The programs are the prover along a map of labels where they are the prover. -/
theorem CommitsAt.pull {programs : Programs I g} {A : ProverAt I g lab prim}
    {keptAs : ∀ l, g.serves (lab l) = true → A.Kept l → KeptOf I g (lab l)}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    {answers : QueryImpl prim Id} (given : CommitsAt programs A keptAs fixed answers) :
    CommitsAt (lab := fun k => lab (into k)) programs (proverAlong into A)
      (fun k => keptAs (into k)) fixed answers where
  commit k payload := given.commit (into k) payload
  present k payload kept index := given.present (into k) payload kept index

end HonestAlong

section HonestTable

variable {I g lab}

/-- **The honest prover of a side with one hash before the honest prover of the rest.** -/
noncomputable def Side.Honest.cons (p : L → Prop) [DecidablePred p] (hash : HashService I)
    (hashes : List (HashService I))
    {side : Side I g (fun l : { l // p l } => lab l.val) (hash.Input →ₒ hash.Digest)
      (hash.Input →ₒ hash.Digest).randomOracle (Hashed.classes hash.Input hash.counted)}
    {rest : Side I g (fun l : { l // ¬ p l } => lab l.val) (HashService.spec hashes)
      (HashService.spec hashes).randomOracle (HashService.classes hashes)}
    (A : side.Honest) (B : rest.Honest) : (Side.cons p hash hashes side rest).Honest where
  prover := proverBeside p A.prover B.prover
  honest := (Side.Honest.beside p A B).honest

/-- No payload is sent at labels that no commitment serves. -/
theorem noSent_of_unserved (unserved : ∀ l, g.serves (lab l) = false) (l : L)
    (payload : SentOf I g (lab l)) : False := by
  have served := payload.property
  rw [unserved l] at served
  cases served

/-- A prover at labels that no commitment serves: it has nothing to do. -/
def proverOfNone {ι : Type} (prim : OracleSpec.{0, 0} ι)
    (unserved : ∀ l, g.serves (lab l) = false) : ProverAt I g lab prim where
  Kept _ := PUnit
  commit l payload := (noSent_of_unserved unserved l payload).elim
  present l payload _ _ := (noSent_of_unserved unserved l payload).elim

/-- At labels that no commitment serves, the prover with nothing to do is honest. -/
noncomputable def Side.Honest.none (noCom : ∀ l, ComOf I g (lab l) → False)
    (noEvidence : ∀ l, EvidenceOf I g (lab l) → False)
    (unserved : ∀ l, g.serves (lab l) = false) : (Side.none noCom noEvidence).Honest where
  prover := proverOfNone _ unserved
  honest _ l payload _ := (noSent_of_unserved unserved l payload).elim

/-- At labels that no commitment serves the programs are that prover. -/
theorem CommitsAt.none {ι : Type} {prim : OracleSpec.{0, 0} ι} (programs : Programs I g)
    (unserved : ∀ l, g.serves (lab l) = false)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (answers : QueryImpl prim Id) :
    CommitsAt (lab := lab) programs (proverOfNone prim unserved)
      (fun l served _ => absurd served (by rw [unserved l]; decide)) fixed answers where
  commit l payload := (noSent_of_unserved unserved l payload).elim
  present l payload _ _ := (noSent_of_unserved unserved l payload).elim

end HonestTable

section Deployment

variable {I g} {ι : Type} {prim : OracleSpec.{0, 0} ι}
  {world : QueryImpl prim (StateT prim.QueryCache ProbComp)} {classes : List (Key × (ι → Bool))}

/-- **The honest prover of a side at every label of code opens the side's rules**, at the payloads
that are sent. -/
theorem Side.Honest.opens {side : Side I g (fun l : OracleLabel => l) prim world classes}
    (A : side.Honest) (only : g.Only I) : Opens (sentRules I only side.rules) A.prover := by
  intro answers items issued
  refine (side.separate answers items).mpr fun a member => ?_
  obtain ⟨l, payload, place, rfl⟩ := issued a member
  have reads := congrFun (congrFun (congrFun side.reads l) payload.val) place
  have same : honestAssertion (sentRules I only side.rules) A.prover answers l payload place =
      honestAt A.prover answers l payload place := by
    simp only [honestAssertion, honestAt, Prover.save, sentRules, reads]
  rw [same]
  exact A.honest answers l payload place

/-- **At every label of code, the programs by label are the programs of a deployment**, at fixed
functions with nothing at the interaction (`Demonstrandum.Opening.Commits`). -/
theorem CommitsAt.commits {programs : Programs I g}
    {A : ProverAt I g (fun l : OracleLabel => l) prim}
    {keptAs : ∀ l, g.serves l = true → A.Kept l → KeptOf I g l}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    {answers : QueryImpl prim Id}
    (quiet : ∀ operation, Core.isInteraction operation.declaration.key = true →
      fixed operation = Option.none)
    (given : CommitsAt programs A keptAs fixed answers) :
    Commits I g programs A keptAs fixed answers where
  quiet := quiet
  commit := given.commit
  present := given.present

end Deployment

end QuodLibrary.Commitment
