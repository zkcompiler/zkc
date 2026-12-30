module

public import QuodLibrary.Commitment.Sides
public import QuodLibrary.Commitment.Presentation
public import Demonstrandum.Bridge.Opening.Services
public import Demonstrandum.Theory.Opening.HashBound
public import Demonstrandum.Theory.Opening.Uncommitted
public import Demonstrandum.Theory.Opening.Independent

/-!
# Sides of the labels, each with its bound, together

A commitment serves some labels of code. What it gives of soundness at them is a record
(`Side`): rules at the code's types whose read is the interpretation's, the condition of an
assertion that the rules check (`Opening.Separate`), a tariff, and a bound of the rules' game over
the commitment's primitive. A deployment has several commitments, each over its own hash, and
its game is over the primitive of the table's list of hashes. A commitment whose theory is a hash
has its side from its presentation (`Presentation.side`). This module puts sides together.

- **Two sides beside each other** (`Side.beside`): a side at the labels that a predicate holds of
  and a side at the others, each over its own primitive, are a side at every label over the sum of
  the primitives. Its condition is the condition of the side of the label, and its loss is the sum
  of the two.
- **A side with one hash before the sides of a list of hashes** (`Side.cons`): over the primitive
  of the list with the hash at its head, at its random functions and its classes.
- **Labels with no commitment** (`Side.none`): over the primitive of no hash, with no loss.

**The test of the code by side** (`TestsAt`): the test that the code gives decides the condition
of a side at its labels, at fixed functions. Two sides that the test decides are decided together
(`TestsAt.beside`), and at every label of code this is the test of a deployment
(`TestsAt.tests`, `Demonstrandum.Opening.Tests`). The verdict by side is said as a Boolean that
the test gives, so the statements by side hold no instance that decides the condition; the
deployment's form takes one, as its statement does.

**The prover's side** (`Side.Honest`): a prover of the payloads that are sent, what it keeps in
the type of the code, which a family beside the grounds gives (`Demonstrandum.Opening.keptOf`), and
that its honest occurrence (`honestAt`) meets the condition of the side.
That the two programs of the code run it is said by label (`Side.Honest.Runs`): the two
equations of `Demonstrandum.Opening.Commits` at the labels of the side, with nothing said of the
interaction, so programs that first speak run it at functions that answer them. Both go beside
each other, over the head of a list of hashes and to labels that no commitment serves, as the
sides do. At every label of code the honest prover opens the side's rules
(`Side.Honest.opens`), and at fixed functions that answer nothing of the interaction the programs
are those of a deployment (`Side.Honest.Runs.commits`, `Demonstrandum.Opening.Commits`).

**A side along a map of labels** (`Side.along`): a side at some labels is a side at labels that
go to them one to one, with its condition, its tariff and its loss. Its extraction, the test's
verdict, its honest prover and the run of the programs go along with it (`Side.Extracts.along`,
`TestsAt.along`, `Side.Honest.along`, `Side.Honest.Runs.along`). A commitment states its side at
the labels that its use serves, and `Side.cons` takes the rest at the labels that the head leaves.
So the side of a second commitment enters the rest along the map of those labels to the labels
that its use serves (`Served.of`), and two commitments, each over its own hash, stand together
over a table of two hashes.

**What is not here.** Two sides over one primitive do not join: `Side.beside` gives the sum of two
primitives, so a commitment with no hash does not stand beside `Side.none`.

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open scoped Classical

variable {v : Vocabulary} {I : Interpretation v}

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

variable {I g lab} in
/-- **The side of a hash that is presented at the types of the code**: the rules through the
presentation, the condition that the hash's test passes, its tariff, and the loss of the hash at the
class of a key. -/
noncomputable def Presentation.side {M Query D : Type} [DecidableEq M] [DecidableEq Query]
    [DecidableEq D] [SampleableType D] [Fintype D] {Y N R E : M → Type}
    {hash : Opening.Hash Query D Y N R E}
    (across : Presentation (C := fun l => ComOf I g (lab l)) (E := fun l => EvidenceOf I g (lab l))
      hash.rules (fun l => I.read (lab l)))
    (sound : hash.Sound) (counted : Key) :
    Side I g lab (Query →ₒ D) (Query →ₒ D).randomOracle (Hashed.classes Query counted) where
  rules := across.rules
  reads := rfl
  valid answers occurrence :=
    (simulateQ answers (hash.test (across.item occurrence)).run).run = some ⟨⟩
  separate answers := across.separate answers _ (hash.separate answers)
  tariff l := hash.tariff (across.label l)
  loss count work := Hash.loss D counted hash.weight count work
  bounded count work :=
    across.game hash.tariff count work _ ∅ _ _ (hash.bounded sound counted count work)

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
      have world : (HashService.spec (hash :: hashes)).randomOracle =
          ((hash.Input →ₒ hash.Digest) + HashService.spec hashes).randomOracle := by
        congr 1
        funext asked
        cases asked <;> rfl
      rw [world]
      exact both.bounded count work }

/-- A label that no commitment serves has no commitment. -/
theorem noCom_of_unserved (only : g.Only I) (unserved : ∀ l, g.serves (lab l) = false) (l : L)
    (com : ComOf I g (lab l)) : False := by
  have served := only (lab l) com
  rw [unserved l] at served
  cases served

/-- **Labels that no commitment serves**, over the primitive of no hash: the rules with no
commitment (`unserved`) at the code's read, and no loss, for there is no commitment to break. -/
noncomputable def Side.none (only : g.Only I) (unserved : ∀ l, g.serves (lab l) = false) :
    Side I g lab (HashService.spec (I := I) []) (HashService.spec (I := I) []).randomOracle
      (HashService.classes []) where
  rules := Commitment.unserved _ (fun l => I.read (lab l)) (noCom_of_unserved only unserved)
  reads := rfl
  valid _ _ := True
  separate _ := fun _ => iff_of_true rfl fun _ _ => trivial
  tariff _ := 0
  loss _ _ _ := 0
  bounded := fun count work => by
    have : ∀ l, IsEmpty (ComOf I g (lab l)) := fun l => ⟨noCom_of_unserved only unserved l⟩
    exact Rules.game_bounded_of_isEmpty _ _ _ _ _ _ _

end Table

/-! ## Extraction, and the parts of two sides at a label -/

section Extracts

variable {I g lab}

/-- The rules of a side extract a payload at every label. -/
def Side.Extracts {ι : Type} {prim : OracleSpec.{0, 0} ι}
    {world : QueryImpl prim (StateT prim.QueryCache ProbComp)} {classes : List (Key × (ι → Bool))}
    (side : Side I g lab prim world classes) : Prop :=
  ∀ l, ∃ extract, side.rules.holding l = .extracts extract

/-- The rules of a presentation extract at every label where the rules presented do. -/
theorem Presentation.rules_extracts {ι L M : Type} {prim : OracleSpec.{0, 0} ι}
    {C Y N R E : L → Type} {C' Y' N' R' E' : M → Type} {P : Opening.Rules prim C' Y' N' R' E'}
    {read : ∀ l, Y l → N l → R l} (across : Presentation (C := C) (E := E) P read)
    (every : ∀ m, ∃ extract, P.holding m = .extracts extract) (l : L) :
    ∃ extract, across.rules.holding l = .extracts extract := by
  obtain ⟨extract, equal⟩ := every (across.label l)
  dsimp only [Presentation.rules]
  rw [equal]
  exact ⟨_, rfl⟩

variable {ι κ : Type} {prim₁ : OracleSpec.{0, 0} ι} {prim₂ : OracleSpec.{0, 0} κ}
  [DecidableEq ι] [∀ i, SampleableType (prim₁.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (prim₂.Range i)]
  {classes₁ : List (Key × (ι → Bool))} {classes₂ : List (Key × (κ → Bool))}
  (p : L → Prop) [DecidablePred p]
  {one : Side I g (fun l : { l // p l } => lab l.val) prim₁ prim₁.randomOracle classes₁}
  {two : Side I g (fun l : { l // ¬ p l } => lab l.val) prim₂ prim₂.randomOracle classes₂}

/-- Two sides that extract, extract together. -/
theorem Side.Extracts.beside (first : one.Extracts) (second : two.Extracts) :
    (Side.beside p one two).Extracts := by
  refine Presentation.rules_extracts (Side.presented p one two) fun other => ?_
  rcases other with l | l
  · obtain ⟨extract, equal⟩ := first l
    dsimp only [Rules.separate, Rules.sum, Rules.extend]
    rw [equal]
    exact ⟨_, rfl⟩
  · obtain ⟨extract, equal⟩ := second l
    dsimp only [Rules.separate, Rules.sum, Rules.extend]
    rw [equal]
    exact ⟨_, rfl⟩

/-- The occurrence of two sides at a label of the first side is the first side's. -/
theorem Side.presented_first {l : L} (side : p l)
    (said : ComOf I g (lab l) × QueryPosition I (lab l) × AnswerOf I (lab l) ×
      EvidenceOf I g (lab l)) :
    (Side.presented p one two).item ⟨l, said⟩ = inLeft ⟨⟨l, side⟩, said⟩ := by
  have point := Presentation.sidePoint_first (C := fun l => ComOf I g (lab l))
    (E := fun l => EvidenceOf I g (lab l)) (read := fun l => I.read (lab l)) p
    (Presentation.same one.rules _ one.reads) (Presentation.same two.rules _ two.reads) side
  simp only [Presentation.item, Side.presented, Presentation.bySide]
  rw [point]
  rfl

/-- The occurrence of two sides at a label of the second side is the second side's. -/
theorem Side.presented_second {l : L} (side : ¬ p l)
    (said : ComOf I g (lab l) × QueryPosition I (lab l) × AnswerOf I (lab l) ×
      EvidenceOf I g (lab l)) :
    (Side.presented p one two).item ⟨l, said⟩ = inRight ⟨⟨l, side⟩, said⟩ := by
  have point := Presentation.sidePoint_second (C := fun l => ComOf I g (lab l))
    (E := fun l => EvidenceOf I g (lab l)) (read := fun l => I.read (lab l)) p
    (Presentation.same one.rules _ one.reads) (Presentation.same two.rules _ two.reads) side
  simp only [Presentation.item, Side.presented, Presentation.bySide]
  rw [point]
  rfl

/-- **The condition of two sides at a label of the first side is the first side's**, at its part
of the answers. -/
theorem Side.beside_valid_first (answers : QueryImpl (prim₁ + prim₂) Id) {l : L} (side : p l)
    (said : ComOf I g (lab l) × QueryPosition I (lab l) × AnswerOf I (lab l) ×
      EvidenceOf I g (lab l)) :
    (Side.beside p one two).valid answers ⟨l, said⟩ ↔
      one.valid ⟨fun asked => answers (.inl asked)⟩ ⟨⟨l, side⟩, said⟩ := by
  show sideTest _ _ _ ↔ _
  rw [Side.presented_first p side said]
  rfl

/-- **The condition of two sides at a label of the second side is the second side's**, at its part
of the answers. -/
theorem Side.beside_valid_second (answers : QueryImpl (prim₁ + prim₂) Id) {l : L} (side : ¬ p l)
    (said : ComOf I g (lab l) × QueryPosition I (lab l) × AnswerOf I (lab l) ×
      EvidenceOf I g (lab l)) :
    (Side.beside p one two).valid answers ⟨l, said⟩ ↔
      two.valid ⟨fun asked => answers (.inr asked)⟩ ⟨⟨l, side⟩, said⟩ := by
  show sideTest _ _ _ ↔ _
  rw [Side.presented_second p side said]
  rfl

/-- The tariff of two sides at a label of the first side is the first side's. -/
theorem Side.beside_tariff_first {l : L} (side : p l) :
    (Side.beside p one two).tariff l = one.tariff ⟨l, side⟩ := by
  have point := Presentation.sidePoint_first (C := fun l => ComOf I g (lab l))
    (E := fun l => EvidenceOf I g (lab l)) (read := fun l => I.read (lab l)) p
    (Presentation.same one.rules _ one.reads) (Presentation.same two.rules _ two.reads) side
  simp only [Side.beside, Side.presented, Presentation.bySide]
  rw [point]
  rfl

/-- The tariff of two sides at a label of the second side is the second side's. -/
theorem Side.beside_tariff_second {l : L} (side : ¬ p l) :
    (Side.beside p one two).tariff l = two.tariff ⟨l, side⟩ := by
  have point := Presentation.sidePoint_second (C := fun l => ComOf I g (lab l))
    (E := fun l => EvidenceOf I g (lab l)) (read := fun l => I.read (lab l)) p
    (Presentation.same one.rules _ one.reads) (Presentation.same two.rules _ two.reads) side
  simp only [Side.beside, Side.presented, Presentation.bySide]
  rw [point]
  rfl

end Extracts

section ExtractsTable

variable {I g lab}

/-- The rules at labels that no commitment serves extract. -/
theorem Side.none_extracts (only : g.Only I) (unserved : ∀ l, g.serves (lab l) = false) :
    (Side.none (lab := lab) only unserved).Extracts :=
  fun _ => ⟨_, rfl⟩

/-- A side with one hash before the sides of a list of hashes extracts where both do. -/
theorem Side.Extracts.cons (p : L → Prop) [DecidablePred p] (hash : HashService I)
    (hashes : List (HashService I))
    {side : Side I g (fun l : { l // p l } => lab l.val) (hash.Input →ₒ hash.Digest)
      (hash.Input →ₒ hash.Digest).randomOracle (Hashed.classes hash.Input hash.counted)}
    {rest : Side I g (fun l : { l // ¬ p l } => lab l.val) (HashService.spec hashes)
      (HashService.spec hashes).randomOracle (HashService.classes hashes)}
    (first : side.Extracts) (second : rest.Extracts) :
    (Side.cons p hash hashes side rest).Extracts :=
  Side.Extracts.beside p first second

end ExtractsTable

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
  {one : Side I g (fun l : { l // p l } => lab l.val) prim₁ prim₁.randomOracle classes₁}
  {two : Side I g (fun l : { l // ¬ p l } => lab l.val) prim₂ prim₂.randomOracle classes₂}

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
    exact ⟨verdict, ran, decided.trans (Side.beside_valid_first p answers side said).symm⟩
  · obtain ⟨verdict, ran, decided⟩ := second ⟨l, side⟩ said
    exact ⟨verdict, ran, decided.trans (Side.beside_valid_second p answers side said).symm⟩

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

/-- At labels that no commitment serves the test decides every condition: there is no
occurrence. -/
theorem TestsAt.none {test : Occurrence I g → Process I Bool}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (only : g.Only I) (unserved : ∀ l, g.serves (lab l) = false)
    (valid : AssertionAt I g lab → Prop) : TestsAt (lab := lab) test fixed valid :=
  fun l said => (noCom_of_unserved only unserved l said.1).elim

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

/-- **The prover's side of some labels**: a prover, what it keeps in the type of the code, and
that its honest occurrence meets the side's condition at every function that answers the
primitive, label, payload and position. -/
structure Side.Honest (side : Side I g lab prim world classes) (keeps : OracleLabel → GroundTy)
    where
  /-- The prover. -/
  prover : ProverAt I g lab prim
  /-- What the prover keeps of a payload at a served label, in the type of the code. -/
  keptAs : ∀ l, g.serves (lab l) = true → prover.Kept l → KeptOf I keeps (lab l)
  /-- Its honest occurrence meets the condition of the side. -/
  honest : ∀ answers l payload place, side.valid answers (honestAt prover answers l payload place)

/-- **The two programs of the code run the prover of a side**, at its labels: under fixed
functions, COMMIT is the prover's commitment with what it keeps in the code's type, and PRESENT is
its evidence. Nothing is said of the interaction: `Side.Honest.Runs.commits` asks that the fixed
functions answer nothing of it. -/
structure Side.Honest.Runs {side : Side I g lab prim world classes}
    {keeps : OracleLabel → GroundTy} (A : side.Honest keeps) (programs : Programs I g keeps)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (answers : QueryImpl prim Id) : Prop where
  /-- COMMIT under the fixed answers is the prover's commitment. -/
  commit : ∀ l payload, simulateQ (fixedAll I fixed) (programs.commit (lab l) payload) =
    let made := (simulateQ answers (A.prover.commit l payload)).run
    some (made.1, A.keptAs l payload.property made.2)
  /-- PRESENT under the fixed answers is the prover's evidence. -/
  present : ∀ l payload kept index,
    simulateQ (fixedAll I fixed)
        (programs.present (lab l) payload (A.keptAs l payload.property kept) index) =
      some (simulateQ answers (A.prover.present l payload kept index)).run

end Honest

section HonestBeside

variable {I g lab} {keeps : OracleLabel → GroundTy}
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
    (first : ∀ l, g.serves (lab l.val) = true → A.Kept l → KeptOf I keeps (lab l.val))
    (second : ∀ l, g.serves (lab l.val) = true → B.Kept l → KeptOf I keeps (lab l.val)) (l : L)
    (served : g.serves (lab l) = true) : (proverBeside p A B).Kept l → KeptOf I keeps (lab l)
  | .inl ⟨side, kept⟩ => first ⟨l, side⟩ served kept
  | .inr ⟨side, kept⟩ => second ⟨l, side⟩ served kept

variable {one : Side I g (fun l : { l // p l } => lab l.val) prim₁ prim₁.randomOracle classes₁}
  {two : Side I g (fun l : { l // ¬ p l } => lab l.val) prim₂ prim₂.randomOracle classes₂}

omit [DecidableEq ι] [∀ i, SampleableType (prim₁.Range i)] [DecidableEq κ]
  [∀ i, SampleableType (prim₂.Range i)] in
/-- The honest occurrence of the prover of two sides at a label of the first side is the first
prover's, at its part of the answers. -/
theorem honestAt_first (A : ProverAt I g (fun l : { l // p l } => lab l.val) prim₁)
    (B : ProverAt I g (fun l : { l // ¬ p l } => lab l.val) prim₂)
    (answers : QueryImpl (prim₁ + prim₂) Id) {l : L} (side : p l) (payload : SentOf I g (lab l))
    (place : QueryPosition I (lab l)) :
    honestAt (proverBeside p A B) answers l payload place =
      ⟨l, (honestAt A ⟨fun asked => answers (.inl asked)⟩ ⟨l, side⟩ payload place).2⟩ := by
  simp only [honestAt, proverBeside, side, ↓reduceDIte, simulateQ_map,
    simulateQ_liftComp_restrict, Id.run_map]
  rfl

omit [DecidableEq ι] [∀ i, SampleableType (prim₁.Range i)] [DecidableEq κ]
  [∀ i, SampleableType (prim₂.Range i)] in
/-- The honest occurrence of the prover of two sides at a label of the second side is the second
prover's, at its part of the answers. -/
theorem honestAt_second (A : ProverAt I g (fun l : { l // p l } => lab l.val) prim₁)
    (B : ProverAt I g (fun l : { l // ¬ p l } => lab l.val) prim₂)
    (answers : QueryImpl (prim₁ + prim₂) Id) {l : L} (side : ¬ p l) (payload : SentOf I g (lab l))
    (place : QueryPosition I (lab l)) :
    honestAt (proverBeside p A B) answers l payload place =
      ⟨l, (honestAt B ⟨fun asked => answers (.inr asked)⟩ ⟨l, side⟩ payload place).2⟩ := by
  simp only [honestAt, proverBeside, side, ↓reduceDIte, simulateQ_map,
    simulateQ_liftComp_restrict, Id.run_map]
  rfl

/-- **The honest provers of two sides are the honest prover of the two together.** -/
noncomputable def Side.Honest.beside (A : one.Honest keeps) (B : two.Honest keeps) :
    (Side.beside p one two).Honest keeps where
  prover := proverBeside p A.prover B.prover
  keptAs := keptBeside p A.keptAs B.keptAs
  honest answers l payload place := by
    by_cases side : p l
    · rw [honestAt_first p A.prover B.prover answers side payload place]
      exact (Side.beside_valid_first p answers side _).mpr (A.honest _ ⟨l, side⟩ payload place)
    · rw [honestAt_second p A.prover B.prover answers side payload place]
      exact (Side.beside_valid_second p answers side _).mpr (B.honest _ ⟨l, side⟩ payload place)

/-- **The programs run the prover of two sides where they run the prover of each**, at its part of
the answers. -/
theorem Side.Honest.Runs.beside {A : one.Honest keeps} {B : two.Honest keeps}
    {programs : Programs I g keeps}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl (prim₁ + prim₂) Id)
    (first : A.Runs programs fixed ⟨fun asked => answers (.inl asked)⟩)
    (second : B.Runs programs fixed ⟨fun asked => answers (.inr asked)⟩) :
    (A.beside p B).Runs programs fixed answers where
  commit l payload := by
    by_cases side : p l
    · refine (first.commit ⟨l, side⟩ payload).trans ?_
      simp only [Side.Honest.beside, proverBeside, side, ↓reduceDIte, simulateQ_map,
        simulateQ_liftComp_restrict, Id.run_map]
      rfl
    · refine (second.commit ⟨l, side⟩ payload).trans ?_
      simp only [Side.Honest.beside, proverBeside, side, ↓reduceDIte, simulateQ_map,
        simulateQ_liftComp_restrict, Id.run_map]
      rfl
  present l payload kept index := by
    rcases kept with ⟨side, kept⟩ | ⟨side, kept⟩
    · refine (first.present ⟨l, side⟩ payload kept index).trans ?_
      simp only [Side.Honest.beside, proverBeside, simulateQ_liftComp_restrict]
      rfl
    · refine (second.present ⟨l, side⟩ payload kept index).trans ?_
      simp only [Side.Honest.beside, proverBeside, simulateQ_liftComp_restrict]
      rfl

end HonestBeside

section HonestTable

variable {I g lab} {keeps : OracleLabel → GroundTy}

/-- **The honest prover of a side with one hash before the honest prover of the rest.** -/
noncomputable def Side.Honest.cons (p : L → Prop) [DecidablePred p] (hash : HashService I)
    (hashes : List (HashService I))
    {side : Side I g (fun l : { l // p l } => lab l.val) (hash.Input →ₒ hash.Digest)
      (hash.Input →ₒ hash.Digest).randomOracle (Hashed.classes hash.Input hash.counted)}
    {rest : Side I g (fun l : { l // ¬ p l } => lab l.val) (HashService.spec hashes)
      (HashService.spec hashes).randomOracle (HashService.classes hashes)}
    (A : side.Honest keeps) (B : rest.Honest keeps) :
    (Side.cons p hash hashes side rest).Honest keeps where
  prover := (A.beside p B).prover
  keptAs := (A.beside p B).keptAs
  honest := (A.beside p B).honest

/-- **The programs run the prover of a side with one hash before the sides of a list** where they
run the prover of each, at its part of the answers. -/
theorem Side.Honest.Runs.cons (p : L → Prop) [DecidablePred p] (hash : HashService I)
    (hashes : List (HashService I))
    {side : Side I g (fun l : { l // p l } => lab l.val) (hash.Input →ₒ hash.Digest)
      (hash.Input →ₒ hash.Digest).randomOracle (Hashed.classes hash.Input hash.counted)}
    {rest : Side I g (fun l : { l // ¬ p l } => lab l.val) (HashService.spec hashes)
      (HashService.spec hashes).randomOracle (HashService.classes hashes)}
    {A : side.Honest keeps} {B : rest.Honest keeps} {programs : Programs I g keeps}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl (HashService.spec (hash :: hashes)) Id)
    (first : A.Runs programs fixed ⟨fun asked => answers (.inl asked)⟩)
    (second : B.Runs programs fixed ⟨fun asked => answers (.inr asked)⟩) :
    (Side.Honest.cons p hash hashes A B).Runs programs fixed answers where
  commit := (Side.Honest.Runs.beside p answers first second).commit
  present := (Side.Honest.Runs.beside p answers first second).present

/-- No payload is sent at labels that no commitment serves. -/
theorem noSent_of_unserved (unserved : ∀ l, g.serves (lab l) = false) (l : L)
    (payload : SentOf I g (lab l)) : False := by
  have served := payload.property
  rw [unserved l] at served
  cases served

/-- **At labels that no commitment serves, the prover with nothing to do (`unservedProver`) is
honest.** -/
noncomputable def Side.Honest.none (only : g.Only I)
    (unserved : ∀ l, g.serves (lab l) = false) : (Side.none only unserved).Honest keeps where
  prover := unservedProver _ (noSent_of_unserved unserved)
  keptAs l served _ := absurd served (by rw [unserved l]; decide)
  honest _ l payload _ := (noSent_of_unserved unserved l payload).elim

/-- At labels that no commitment serves every programs run that prover: no payload is sent. -/
theorem Side.Honest.none_runs (only : g.Only I) (unserved : ∀ l, g.serves (lab l) = false)
    (programs : Programs I g keeps)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (answers : QueryImpl (HashService.spec (I := I) []) Id) :
    (Side.Honest.none (lab := lab) only unserved).Runs programs fixed answers where
  commit l payload := (noSent_of_unserved unserved l payload).elim
  present l payload _ _ := (noSent_of_unserved unserved l payload).elim

/-- **The test decides the condition of a side with one hash before the sides of a list** where it
decides each. -/
theorem TestsAt.cons (p : L → Prop) [DecidablePred p] (hash : HashService I)
    (hashes : List (HashService I))
    {side : Side I g (fun l : { l // p l } => lab l.val) (hash.Input →ₒ hash.Digest)
      (hash.Input →ₒ hash.Digest).randomOracle (Hashed.classes hash.Input hash.counted)}
    {rest : Side I g (fun l : { l // ¬ p l } => lab l.val) (HashService.spec hashes)
      (HashService.spec hashes).randomOracle (HashService.classes hashes)}
    {test : Occurrence I g → Process I Bool}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl (HashService.spec (hash :: hashes)) Id)
    (first : TestsAt (lab := fun l : { l // p l } => lab l.val) test fixed
      (side.valid ⟨fun asked => answers (.inl asked)⟩))
    (second : TestsAt (lab := fun l : { l // ¬ p l } => lab l.val) test fixed
      (rest.valid ⟨fun asked => answers (.inr asked)⟩)) :
    TestsAt (lab := lab) test fixed ((Side.cons p hash hashes side rest).valid answers) :=
  TestsAt.beside p answers first second

/-- The tariff of a side with one hash before the sides of a list, at a label of the hash's
side. -/
theorem Side.cons_tariff_first (p : L → Prop) [DecidablePred p] (hash : HashService I)
    (hashes : List (HashService I))
    (side : Side I g (fun l : { l // p l } => lab l.val) (hash.Input →ₒ hash.Digest)
      (hash.Input →ₒ hash.Digest).randomOracle (Hashed.classes hash.Input hash.counted))
    (rest : Side I g (fun l : { l // ¬ p l } => lab l.val) (HashService.spec hashes)
      (HashService.spec hashes).randomOracle (HashService.classes hashes))
    {l : L} (mine : p l) : (Side.cons p hash hashes side rest).tariff l = side.tariff ⟨l, mine⟩ :=
  Side.beside_tariff_first p mine

/-- The tariff of a side with one hash before the sides of a list, at a label of the list's
sides. -/
theorem Side.cons_tariff_second (p : L → Prop) [DecidablePred p] (hash : HashService I)
    (hashes : List (HashService I))
    (side : Side I g (fun l : { l // p l } => lab l.val) (hash.Input →ₒ hash.Digest)
      (hash.Input →ₒ hash.Digest).randomOracle (Hashed.classes hash.Input hash.counted))
    (rest : Side I g (fun l : { l // ¬ p l } => lab l.val) (HashService.spec hashes)
      (HashService.spec hashes).randomOracle (HashService.classes hashes))
    {l : L} (other : ¬ p l) :
    (Side.cons p hash hashes side rest).tariff l = rest.tariff ⟨l, other⟩ :=
  Side.beside_tariff_second p other

end HonestTable

/-! ## A side along a map of labels -/

section Along

variable {I g lab} {keeps : OracleLabel → GroundTy}
variable {ι : Type} {prim : OracleSpec.{0, 0} ι}
  {world : QueryImpl prim (StateT prim.QueryCache ProbComp)} {classes : List (Key × (ι → Bool))}
  {K : Type} (into : K → L) (apart : Function.Injective into)

/-- The rules of a side, presented at labels that go to its labels one to one: every value is
itself. -/
def Side.alongRules (side : Side I g lab prim world classes) :
    Presentation (L := K) (C := fun k => ComOf I g (lab (into k)))
      (E := fun k => EvidenceOf I g (lab (into k))) side.rules
      (fun k => I.read (lab (into k))) where
  label := into
  com _ := id
  position _ := id
  reply _ := id
  evidence _ := id
  back _ := id
  apart := by
    rintro ⟨first, left⟩ ⟨second, right⟩ same
    obtain ⟨labels, values⟩ := Sigma.mk.inj_iff.mp same
    obtain rfl := apart labels
    exact congrArg _ (eq_of_heq values)
  replies _ := fun _ _ same => same
  reads k payload place :=
    (congrFun (congrFun (congrFun side.reads (into k)) payload) place).symm

/-- **A side along a one-to-one map of labels**: a side at some labels is a side at labels that go
to them one to one, with its condition, its tariff and its loss. A commitment states its side at
the labels that its use serves, and a deployment has it at its own type of them. -/
noncomputable def Side.along (side : Side I g lab prim world classes) :
    Side I g (fun k => lab (into k)) prim world classes where
  rules := (side.alongRules into apart).rules
  reads := rfl
  valid answers assertion := side.valid answers ((side.alongRules into apart).item assertion)
  separate answers := (side.alongRules into apart).separate answers _ (side.separate answers)
  tariff k := side.tariff (into k)
  loss := side.loss
  bounded := fun count work =>
    (side.alongRules into apart).game side.tariff count work _ ∅ _ _ (side.bounded count work)

/-- A side that extracts, extracts along a map of labels. -/
theorem Side.Extracts.along {side : Side I g lab prim world classes} (extracts : side.Extracts) :
    (side.along into apart).Extracts :=
  Presentation.rules_extracts _ extracts

/-- The test decides the condition of a side along a map of labels where it decides the side's. -/
theorem TestsAt.along {side : Side I g lab prim world classes}
    {test : Occurrence I g → Process I Bool}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    {answers : QueryImpl prim Id} (decided : TestsAt (lab := lab) test fixed (side.valid answers)) :
    TestsAt (lab := fun k => lab (into k)) test fixed ((side.along into apart).valid answers) :=
  fun k said => decided (into k) said

/-- The honest prover of a side is that of the side along a map of labels. -/
def Side.Honest.along {side : Side I g lab prim world classes} (A : side.Honest keeps) :
    (side.along into apart).Honest keeps where
  prover :=
    { Kept := fun k => A.prover.Kept (into k)
      commit := fun k payload => A.prover.commit (into k) payload
      present := fun k payload kept place => A.prover.present (into k) payload kept place }
  keptAs k := A.keptAs (into k)
  honest answers k payload place := A.honest answers (into k) payload place

/-- The programs run the prover of a side along a map of labels where they run the side's. -/
theorem Side.Honest.Runs.along {side : Side I g lab prim world classes} {A : side.Honest keeps}
    {programs : Programs I g keeps}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    {answers : QueryImpl prim Id} (given : A.Runs programs fixed answers) :
    (A.along into apart).Runs programs fixed answers where
  commit k payload := given.commit (into k) payload
  present k payload kept index := given.present (into k) payload kept index

end Along

section Deployment

variable {I g} {keeps : OracleLabel → GroundTy} {ι : Type} {prim : OracleSpec.{0, 0} ι}
  {world : QueryImpl prim (StateT prim.QueryCache ProbComp)} {classes : List (Key × (ι → Bool))}
  {side : Side I g (fun l : OracleLabel => l) prim world classes}

/-- **The honest prover of a side at every label of code opens the side's rules**, at the payloads
that are sent. -/
theorem Side.Honest.opens (A : side.Honest keeps) (only : g.Only I) :
    Opens (sentRules I only side.rules) A.prover := by
  intro answers items issued
  refine (side.separate answers items).mpr fun a member => ?_
  obtain ⟨l, payload, place, rfl⟩ := issued a member
  have reads := congrFun (congrFun (congrFun side.reads l) payload.val) place
  have same : honestAssertion (sentRules I only side.rules) A.prover answers l payload place =
      honestAt A.prover answers l payload place := by
    simp only [honestAssertion, honestAt, Prover.save, sentRules, reads]
  rw [same]
  exact A.honest answers l payload place

/-- **At every label of code, programs that run the prover of a side are the programs of a
deployment**, at fixed functions with nothing at the interaction
(`Demonstrandum.Opening.Commits`). -/
theorem Side.Honest.Runs.commits {A : side.Honest keeps} {programs : Programs I g keeps}
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    {answers : QueryImpl prim Id}
    (quiet : ∀ operation, Core.isInteraction operation.declaration.key = true →
      fixed operation = Option.none)
    (given : A.Runs programs fixed answers) :
    Commits I g programs A.prover A.keptAs fixed answers where
  quiet := quiet
  commit := given.commit
  present := given.present

end Deployment

end QuodLibrary.Commitment
