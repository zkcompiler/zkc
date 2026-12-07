module

public import Zkc.Core.Scheme.LinesComplete
public import Zkc.Core.Scheme.Line.Kept
import Zkc.Core.Scheme.FunctionStops

@[expose] public section

/-!
What the telling line of a derived scheme keeps.

The line's own computations are defined on valid values that cross, by admission and what the
record's cover gives. A leaf of a table of an admitted program writes every valid value with
valid units (`LeafRef.format_writes`, `Scheme/Leaves.lean`), so the format of a type under the suite's unit layout
writes every value that crosses (`Lines.Derived.format_writes`, from `Format.compose_writes`),
where the unit table has the type's leaves. A label of fewer than `2^64` bytes crosses
(`labelValue_crosses`). The suite's `absorb` and its `squeeze` at a reach that the record has
keep a valid state (`Lines.Derived.takeUnits_valid`, `Lines.Derived.squeezeAt_valid`).

The cover gives the rest: the unit table's leaves for a label, the statement's inputs and
each absorbed type; the plan of a coin that the line derives, with a `squeeze` at its reach;
and the lengths of the labels that the line computes (`Lines.derived_covered`,
`Lines.coin_planned`).

So the line of a derived scheme keeps the invariant "the suite's state is valid" at each
event of the entry's shape that meets what completeness asks there (`Lines.telling_kept`,
with `Lines.Meets`), and its first state is defined and valid where the statement's inputs
cross (`Lines.Derived.first_valid`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

/-- **The value of a label is the label**: the bytes that a line labels an entry with, as a
value of the type of bytes. -/
theorem labelValue_eq (label : List Nat) (bytes : ∀ b, b ∈ label → b < 256) :
    (labelValue M label bytes : List Nat) = label := by
  have read := Ty.read_readLiteral M bytesTy (label.length :: label)
    (bytesLiteral_reads label bytes)
  have known : ∀ (bs : List Nat), (∀ b, b ∈ bs → b < 256) →
      readMany (Ty.read M byteTy) bs.length bs = some (bs, []) := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b bs ih =>
        intro h
        have hb : b < 256 := h b List.mem_cons_self
        simp only [List.length_cons, readMany, Ty.read, byteTy, hb, ↓reduceIte, Option.bind_some,
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), Option.map_some]
  have whole : Ty.read M bytesTy (label.length :: label) = some ((label : List Nat), []) := by
    simp only [Ty.read, bytesTy]
    exact known label bytes
  rw [whole] at read
  exact (Prod.mk.inj (Option.some.inj read)).1.symm

/-- The value of a label of fewer than `2^64` bytes crosses. -/
theorem labelValue_crosses (label : List Nat) (bytes : ∀ b, b ∈ label → b < 256)
    (fits : label.length < Format.naturalBound) :
    Ty.Crosses M.toCarriers bytesTy (labelValue M label bytes) := by
  have valid : M.Valid bytesTy (labelValue M label bytes) :=
    Ty.readLiteral_valid bytesTy _ _
  have read := Ty.read_readLiteral M bytesTy (label.length :: label)
    (bytesLiteral_reads label bytes)
  have length : (labelValue M label bytes : List Nat).length = label.length :=
    readMany_length _ _ _ _ read
  exact ⟨fun v inside => valid.1 v inside, by rw [length]; exact fits⟩

/-- The types of the statement's values are the statement's types. -/
theorem inputsStatement_types (prover verifier : Role) :
    ∀ {ins : List (LTy V)} (values : HList (LVal M) ins),
      (inputsStatement M prover verifier values).map (·.1) =
        ins.filterMap fun a =>
          if prover ∈ a.holders ∧ verifier ∈ a.holders then some a.ty else none
  | [], .nil => rfl
  | a :: _, .cons _ rest => by
      have ih := inputsStatement_types prover verifier rest
      by_cases both : prover ∈ a.holders ∧ verifier ∈ a.holders
      · simp only [inputsStatement, ite_eq_left both, List.map_cons, List.filterMap_cons, ih]
      · simp only [inputsStatement, ite_eq_right both, List.filterMap_cons, ih]

end

namespace Lines

section
variable {V : Vocabulary} (M : Model V) (L : Lines V)

/-! ## The derived line's computations -/

/-- The format of a type under the suite's unit layout writes every value that crosses, with
valid units, where the unit table has the type's leaves. -/
theorem Derived.format_writes (d : L.DerivedPart) (τ : V.Ty)
    (covered : ∀ leaf, leaf ∈ τ.leafTypes → (d.units.find leaf).isSome = true) :
    (d.format M L τ).Writes (M.Valid d.unitTy) (Ty.Crosses M.toCarriers τ) :=
  Format.compose_writes τ (LeafTable.leaves_write L.admitted d.units covered)

/-- A label of fewer than `2^64` bytes has its units, which are valid. -/
theorem Derived.labelUnits_writes (d : L.DerivedPart) (refused : Stop) (label : List Nat)
    (bytes : ∀ b, b ∈ label → b < 256) (fits : label.length < Format.naturalBound)
    (covered : ∀ leaf, leaf ∈ (bytesTy : V.Ty).leafTypes → (d.units.find leaf).isSome = true) :
    ∃ units, d.labelUnits M L refused label bytes = .ok units ∧
      ∀ u, u ∈ units → M.Valid d.unitTy u := by
  obtain ⟨units, wrote, ok⟩ :=
    Derived.format_writes M L d bytesTy covered _ (labelValue_crosses label bytes fits)
  exact ⟨units, by unfold Derived.labelUnits; rw [wrote], ok⟩

/-- A value that crosses has its units under such a label, which are valid. -/
theorem Derived.unitsUnder_writes (d : L.DerivedPart) (refused : Stop) (label : List Nat)
    (bytes : ∀ b, b ∈ label → b < 256) (fits : label.length < Format.naturalBound)
    (labels : ∀ leaf, leaf ∈ (bytesTy : V.Ty).leafTypes → (d.units.find leaf).isSome = true)
    {τ : V.Ty} (x : M.Val τ) (crosses : Ty.Crosses M.toCarriers τ x)
    (covered : ∀ leaf, leaf ∈ τ.leafTypes → (d.units.find leaf).isSome = true) :
    ∃ units, d.unitsUnder M L refused label bytes x = .ok units ∧
      ∀ u, u ∈ units → M.Valid d.unitTy u := by
  obtain ⟨first, labelled, okFirst⟩ :=
    Derived.labelUnits_writes M L d refused label bytes fits labels
  obtain ⟨rest, wrote, okRest⟩ := Derived.format_writes M L d τ covered x crosses
  refine ⟨first ++ rest, by unfold Derived.unitsUnder; rw [labelled]; dsimp only; rw [wrote],
    fun u inside => ?_⟩
  rcases List.mem_append.mp inside with inFirst | inRest
  · exact okFirst u inFirst
  · exact okRest u inRest

/-- The suite's state takes valid units from a valid state to a valid state. -/
theorem Derived.takeUnits_valid (d : L.DerivedPart) (s : M.Val d.stateTy)
    (units : List (M.Val d.unitTy)) (valid : M.Valid d.stateTy s)
    (ok : ∀ u, u ∈ units → M.Valid d.unitTy u) :
    ∃ s', d.takeUnits M L s units = .ok s' ∧ M.Valid d.stateTy s' := by
  obtain ⟨results, ran, good⟩ := TypedFnRef.eval_valid (M := M) L.admitted d.absorb
    (.cons s (.cons (units : List (M.Val d.unitTy)) .nil))
    ⟨valid, ⟨⟨ok, fun _ eq => nomatch eq⟩, trivial⟩⟩
  cases results with
  | cons next rest =>
      cases rest
      exact ⟨next, by unfold Derived.takeUnits; rw [ran]; rfl, good.1⟩

/-- The suite's `squeeze` at a reach that the record has, from a valid state: the units of one
coin, valid and as many as the reach, and a valid state. -/
theorem Derived.squeezeAt_valid (d : L.DerivedPart) (s : M.Val d.stateTy) (count : Nat)
    (found : (d.squeezes.find count).isSome = true) (valid : M.Valid d.stateTy s) :
    ∃ units s', d.squeezeAt M L s count = .ok (units, s') ∧ Draw.UnitsOf M d.unitTy count units ∧
      M.Valid d.stateTy s' := by
  unfold Derived.squeezeAt
  cases at_ : d.squeezes.find count with
  | none => rw [at_] at found; cases found
  | some squeeze =>
      obtain ⟨results, ran, good⟩ := TypedFnRef.eval_valid (M := M) L.admitted squeeze
        (.cons s .nil) ⟨valid, trivial⟩
      cases results with
      | cons out rest =>
          cases rest
          obtain ⟨next, units, _⟩ := out
          dsimp only
          rw [ran]
          exact ⟨units, next, rfl, ⟨good.1.2.1.1, good.1.2.1.2 count rfl⟩, good.1.1⟩

/-- A decoder of an admitted program, on the units of one draw, gives a valid value or
nothing. -/
theorem decodeAt_valid {unitTy τ : V.Ty}
    (decoder : Decoder V L.admitted.program.headers.fns unitTy τ) (units : List (M.Val unitTy))
    (ok : Draw.UnitsOf M unitTy decoder.count units) :
    match decoder.decodeAt M (L.fnTable M) units with
    | .ok (some v) => M.Valid τ v
    | .ok none => True
    | .error _ => False := by
  obtain ⟨results, ran, good⟩ := TypedFnRef.eval_valid (M := M) L.admitted decoder.decode
    (.cons (units : List (M.Val unitTy)) .nil)
    ⟨⟨ok.1, fun _ same => by cases same; exact ok.2⟩, trivial⟩
  cases results with
  | cons choice rest =>
      cases rest
      unfold Decoder.decodeAt
      rw [ran]
      cases choice with
      | inl v => exact good.1
      | inr _ => trivial

/-- The units of each of a list of values that cross, each under the label of its number. -/
theorem Derived.unitsOfEach_writes (d : L.DerivedPart)
    (labels : ∀ leaf, leaf ∈ (bytesTy : V.Ty).leafTypes → (d.units.find leaf).isSome = true) :
    ∀ (statement : List ((τ : V.Ty) × M.Val τ)) (i : Nat),
      (∀ input, input ∈ statement → Ty.Crosses M.toCarriers input.1 input.2) →
      (∀ input, input ∈ statement →
        ∀ leaf, leaf ∈ input.1.leafTypes → (d.units.find leaf).isSome = true) →
      (∀ j, j < statement.length → (stmtLabel (i + j)).length < Format.naturalBound) →
      ∃ all, unitsOfEach (fun i input =>
          d.unitsUnder M L (Lines.refusesStatement i) (stmtLabel i) (stmtLabel_bytes i) input.2)
          i statement = .ok all ∧
        ∀ units, units ∈ all → ∀ u, u ∈ units → M.Valid d.unitTy u
  | [], _, _, _, _ => ⟨[], rfl, fun _ inside => nomatch inside⟩
  | input :: rest, i, crosses, covered, fits => by
      obtain ⟨units, wrote, ok⟩ :=
        Derived.unitsUnder_writes M L d (Lines.refusesStatement i) (stmtLabel i)
          (stmtLabel_bytes i) (fits 0 (Nat.succ_pos _)) labels input.2
          (crosses input List.mem_cons_self) (covered input List.mem_cons_self)
      obtain ⟨more, wroteRest, okRest⟩ :=
        Derived.unitsOfEach_writes d labels rest (i + 1)
          (fun other inside => crosses other (List.mem_cons_of_mem _ inside))
          (fun other inside => covered other (List.mem_cons_of_mem _ inside))
          (fun j below => by
            have := fits (j + 1) (Nat.succ_lt_succ below)
            rwa [Nat.add_assoc, Nat.add_comm 1 j])
      refine ⟨units :: more, by simp only [unitsOfEach, wrote, wroteRest], fun us inside => ?_⟩
      rcases List.mem_cons.mp inside with rfl | later
      · exact ok
      · exact okRest us later

/-- The suite's state takes each of a list of valid units, from a valid state to a valid
state. -/
theorem Derived.takeEach_valid (d : L.DerivedPart) :
    ∀ (all : List (List (M.Val d.unitTy))) (s : M.Val d.stateTy), M.Valid d.stateTy s →
      (∀ units, units ∈ all → ∀ u, u ∈ units → M.Valid d.unitTy u) →
      ∃ s', takeEach (d.takeUnits M L) s all = .ok s' ∧ M.Valid d.stateTy s'
  | [], s, valid, _ => ⟨s, rfl, valid⟩
  | units :: rest, s, valid, ok => by
      obtain ⟨next, taken, again⟩ :=
        Derived.takeUnits_valid M L d s units valid (ok units List.mem_cons_self)
      obtain ⟨last, more, done⟩ := Derived.takeEach_valid d rest next again
        fun us inside => ok us (List.mem_cons_of_mem _ inside)
      exact ⟨last, by simp only [takeEach, taken, more], done⟩

/-- **The suite's state before the run is defined and valid**, where the statement's values
cross, the unit table has their leaves and a label's, and the labels of their numbers are
shorter than `2^64` bytes. -/
theorem Derived.first_valid (d : L.DerivedPart) (statement : List ((τ : V.Ty) × M.Val τ))
    (labels : ∀ leaf, leaf ∈ (bytesTy : V.Ty).leafTypes → (d.units.find leaf).isSome = true)
    (crosses : ∀ input, input ∈ statement → Ty.Crosses M.toCarriers input.1 input.2)
    (covered : ∀ input, input ∈ statement →
      ∀ leaf, leaf ∈ input.1.leafTypes → (d.units.find leaf).isSome = true)
    (fits : ∀ j, j < statement.length → (stmtLabel j).length < Format.naturalBound) :
    ∃ s, d.first M L statement = .ok s ∧ M.Valid d.stateTy s := by
  obtain ⟨all, wrote, ok⟩ := Derived.unitsOfEach_writes M L d labels statement 0 crosses covered
    (fun j below => by rw [Nat.zero_add]; exact fits j below)
  obtain ⟨results, ran, good⟩ := TypedFnRef.eval_valid (M := M) L.admitted d.start
    (.cons (labelValue M d.session d.sessionBytes) .nil)
    ⟨Ty.readLiteral_valid bytesTy _ _, trivial⟩
  cases results with
  | cons s₀ rest =>
      cases rest
      obtain ⟨s, taken, valid⟩ := Derived.takeEach_valid M L d all s₀ good.1 ok
      refine ⟨s, ?_, valid⟩
      unfold Derived.first Derived.statementUnits
      rw [wrote]
      dsimp only
      rw [ran]
      exact taken

/-! ## From the cover -/

/-- **What the cover gives of a derived scheme's transcript**: the unit table has every leaf
type of a label, of each input of the statement and of each absorbed type; the reach of each
derived coin's draw that reads a unit has its `squeeze`; and the label of a message at each absorbed slot,
of a draw at each slot with a plan, and of each input of the statement is shorter than `2^64`
bytes. -/
theorem derived_covered {d : L.DerivedPart} (some_ : L.derived = some d) :
    (∀ τ, τ ∈ bytesTy :: statementOf L.entry L.prover L.verifier ++ d.absorbed.map (·.2.1) →
        ∀ leaf, leaf ∈ τ.leafTypes → (d.units.find leaf).isSome = true) ∧
      (∀ coin, coin ∈ d.derived →
        (Draw.reach coin.2.2.2 ≠ 0 →
            (d.squeezes.find (Draw.reach coin.2.2.2)).isSome = true) ∧
          (drawLabel coin.1.site).length < Format.naturalBound) ∧
      (∀ entry, entry ∈ d.absorbed → (msgLabel entry.1.site).length < Format.naturalBound) ∧
      ∀ i, i < (statementOf L.entry L.prover L.verifier).length →
        (stmtLabel i).length < Format.naturalBound := by
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  have third := covered.1.1.2
  rw [some_] at third
  simp only [Bool.and_eq_true] at third
  obtain ⟨⟨⟨⟨⟨⟨⟨leaves, counts⟩, _⟩, messages⟩, draws⟩, numbers⟩, _⟩, _⟩ := third
  refine ⟨fun τ inside leaf at_ => ?_, fun coin inside => ⟨fun reads => ?_, ?_⟩,
    fun entry inside => ?_, fun i below => ?_⟩
  · exact List.all_eq_true.mp (List.all_eq_true.mp leaves τ inside) leaf at_
  · rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp counts coin inside) with none_ | found
    · exact absurd (of_decide_eq_true none_) reads
    · exact found
  · exact of_decide_eq_true (List.all_eq_true.mp draws coin inside)
  · exact of_decide_eq_true (List.all_eq_true.mp messages entry inside)
  · exact of_decide_eq_true (List.all_eq_true.mp numbers i (List.mem_range.mpr below))

/-- **One type a site**, of the table of what is absorbed: two entries at one site have one
type. A label names the site alone, so this is what lets an entry of a transcript name its
message's type. -/
def Derived.OneTypeASite (d : L.DerivedPart) : Prop :=
  ∀ e, e ∈ d.absorbed → ∀ e', e' ∈ d.absorbed → e.1.site = e'.1.site → e.2.1 = e'.2.1

/-- The cover gives one type a site. -/
theorem derived_oneType {d : L.DerivedPart} (some_ : L.derived = some d) :
    d.OneTypeASite := by
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  have third := covered.1.1.2
  rw [some_] at third
  simp only [Bool.and_eq_true] at third
  intro e inside e' inside'
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp third.1.2 e inside) e' inside')

/-- **One coin a site**, of the table of the derived coins: two entries at one site have one
type, one law and one reach. A coin's question names its site and its reach, so this is what
makes the reach, and the plan, a function of the site. -/
def Derived.OneCoinASite (d : L.DerivedPart) : Prop :=
  ∀ e, e ∈ d.derived → ∀ e', e' ∈ d.derived → e.1.site = e'.1.site →
    e.2.1 = e'.2.1 ∧ e.2.2.1 = e'.2.2.1 ∧ Draw.reach e.2.2.2 = Draw.reach e'.2.2.2

/-- The cover gives one coin a site. -/
theorem derived_oneCoin {d : L.DerivedPart} (some_ : L.derived = some d) :
    d.OneCoinASite := by
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  have third := covered.1.1.2
  rw [some_] at third
  simp only [Bool.and_eq_true] at third
  intro e inside e' inside'
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp third.2 e inside) e' inside')

/-- **A coin that the line of a derived scheme derives has its plan**, at the coin's slot, for
its law, with a `squeeze` at the plan's reach where it reads a unit and a label of its draw
shorter than `2^64` bytes. -/
theorem coin_planned {d : L.DerivedPart} (some_ : L.derived = some d) {e : ShapeEvent V}
    (inside : e ∈ L.entry.shape.events [] id) {law : V.LawKey} {owner : Role}
    {hearers : List Role} (ofClass : e.cls = .given (.coin law) owner hearers)
    (told : owner = L.verifier ∧ L.prover ∈ hearers) :
    ∃ draw, Derived.plan L d (Slot.ofSite e.site) law e.τ = some draw ∧
      (Draw.reach draw ≠ 0 → (d.squeezes.find (Draw.reach draw)).isSome = true) ∧
        (drawLabel e.site).length < Format.naturalBound := by
  obtain ⟨absorbs, mem⟩ := L.events_covered inside
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  have here := List.all_eq_true.mp covered.1.1.1.1 (e, absorbs) mem
  dsimp only at here
  rw [ofClass] at here
  dsimp only at here
  rw [ite_eq_left told] at here
  have first := ((Bool.and_eq_true _ _).mp here).1
  rw [some_] at first
  dsimp only at first
  cases found : d.derived.find (Slot.ofSite e.site) e.τ with
  | none => rw [found] at first; cases first
  | some entry =>
      rw [found] at first
      have same : entry.1 = law := of_decide_eq_true first
      have planned := (L.derived_covered some_).2.1 _
        (SlotTable.mem_of_find d.derived _ _ entry found)
      refine ⟨entry.2, ?_, planned.1, planned.2⟩
      unfold Derived.plan
      rw [found]
      exact ite_eq_left same

/-! ## What completeness asks at an event -/

/-- **What completeness asks of an event of the protocol as written**: a message of the
prover crosses; at a coin that a role hears, every valid value of its type is one that its law
allows there, and crosses; at every other value that the world gives, the source has an
answer. -/
def Meets (source : Source M) : GOp M → Prop
  | .flow _ giver _ _ τ x => giver = L.prover → Ty.Crosses M.toCarriers τ x
  | .given (.coin law) _ (_ :: _) _ ins payload τ =>
      ∀ v, M.Valid τ v → Allows M (.coin law) ins payload τ v ∧ Ty.Crosses M.toCarriers τ v
  | .given _ _ _ at_ _ _ τ => (source at_ τ).isSome = true

/-- At a flow of the entry's shape that meets what completeness asks: its reply is permitted,
no line added its occurrence, and a message of the prover crosses. -/
theorem meets_flow (source : Source M) {kind : FlowKind} {giver : Role} {getters : List Role}
    {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ}
    (meets : L.Meets M source (.flow kind giver getters at_ τ x) ∧
      GOp.OfShapeUnlined (M := M) (L.entry.shape.events [] id)
        (.flow kind giver getters at_ τ x)) :
    Source.Replies M source (.flow kind giver getters at_ τ x) () ∧
      at_.addedByLine = false ∧ (giver = L.prover → Ty.Crosses M.toCarriers τ x) :=
  ⟨trivial, meets.2.1.addedByLine, meets.1⟩

/-- At a coin of the verifier that the prover hears and that meets what completeness asks:
every valid value is a permitted reply, and crosses. -/
theorem meets_heard (source : Source M) {law : V.LawKey} {hearers : List Role}
    {at_ : Occurrence} {ins : List V.Ty} {payload : HList M.Val ins} {τ : V.Ty}
    (meets : L.Meets M source (.given (.coin law) L.verifier hearers at_ ins payload τ))
    (hears : L.prover ∈ hearers) (v : M.Val τ) (valid : M.Valid τ v) :
    Source.Replies M source (.given (.coin law) L.verifier hearers at_ ins payload τ) v ∧
      Ty.Crosses M.toCarriers τ v := by
  cases hearers with
  | nil => exact nomatch hears
  | cons _ _ => exact meets v valid

/-- At every other value that the world gives at an event of the entry's shape that meets what
completeness asks: the source has an answer, which is a permitted reply. -/
theorem meets_others (source : Source M) {kind : GivenKind V} {owner : Role}
    {hearers : List Role} {at_ : Occurrence} {ins : List V.Ty} {payload : HList M.Val ins}
    {τ : V.Ty}
    (meets : L.Meets M source (.given kind owner hearers at_ ins payload τ) ∧
      GOp.OfShapeUnlined (M := M) (L.entry.shape.events [] id)
        (.given kind owner hearers at_ ins payload τ))
    (other : ∀ law, kind = .coin law → ¬(owner = L.verifier ∧ L.prover ∈ hearers)) :
    (source at_ τ).isSome = true ∧
      ∀ v, source at_ τ = some v →
        Source.Replies M source (.given kind owner hearers at_ ins payload τ) v := by
  cases kind with
  | request service => exact ⟨meets.1, fun _ given => given⟩
  | coin law =>
      cases hearers with
      | nil => exact ⟨meets.1, fun _ given => given⟩
      | cons first rest =>
          obtain ⟨e, inside, _, _, ofClass⟩ := meets.2.2
          rcases participants_coin ofClass (L.parties e inside) with nobody | heard
          · cases nobody
          · exact absurd ⟨heard.2.1, heard.2.2⟩ (other law rfl)

/-! ## The line of a derived scheme keeps -/

/-- **The telling line of a derived scheme keeps the invariant "the suite's state is
valid"**, at each event of the entry's shape that meets what completeness asks, with a
`squeeze` of the record at each reach of a plan, whatever the source of the world's
answers: the line's own source computes and asks nothing. -/
theorem telling_kept {d : L.DerivedPart} (some_ : L.derived = some d) (source : Source M) :
    (d.telling M L).Kept L.prover L.verifier (fun s => M.Valid d.stateTy s)
      (fun op => L.Meets M source op ∧
        GOp.OfShapeUnlined (M := M) (L.entry.shape.events [] id) op)
      (fun count => (d.squeezes.find count).isSome = true) source where
  absorbs := by
    intro s kind getters at_ τ x valid meets gets flagged
    obtain ⟨leaves, _, messages, _⟩ := L.derived_covered some_
    cases at' : d.absorbed.find at_.slot τ with
    | none =>
        have none_ : (d.telling M L).absorbs at_.slot kind τ = false := by
          show ((d.absorbed.find at_.slot τ).any fun found => decide (found = kind)) = false
          rw [at']
          rfl
        rw [none_] at flagged
        cases flagged
    | some held =>
        have entry : (at_.slot, (⟨τ, held⟩ : (τ : V.Ty) × FlowKind)) ∈ d.absorbed :=
          SlotTable.mem_of_find d.absorbed at_.slot τ held at'
        have fits : (msgLabel at_.slot.site).length < Format.naturalBound :=
          messages (at_.slot, ⟨τ, held⟩) entry
        have absorbed : τ ∈ d.absorbed.map (·.2.1) :=
          List.mem_map.mpr ⟨(at_.slot, ⟨τ, held⟩), entry, rfl⟩
        obtain ⟨units, wrote, ok⟩ :=
          Derived.unitsUnder_writes M L d (Lines.refusesAt at_) (msgLabel at_.slot.site)
            (msgLabel_bytes at_.slot.site) fits (leaves bytesTy List.mem_cons_self) x
            (meets.1 rfl)
            (leaves τ (List.mem_cons_of_mem _ (List.mem_append_right _ absorbed)))
        obtain ⟨s', taken, again⟩ := Derived.takeUnits_valid M L d s units valid ok
        refine ⟨s', ?_, again⟩
        show (d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
          (msgLabel_bytes at_.slot.site) x >>= fun units => d.takeUnits M L s units) = _
        rw [wrote]
        exact taken
  begins := by
    intro s law hearers at_ ins payload τ valid meets hears
    obtain ⟨leaves, _, _, _⟩ := L.derived_covered some_
    obtain ⟨unlined, e, inside, atSite, rfl, ofClass⟩ := meets.2
    obtain ⟨draw, planned, counts, label⟩ := L.coin_planned some_ inside ofClass ⟨rfl, hears⟩
    have slot : at_.slot = Slot.ofSite e.site :=
      unlined.slot.trans (congrArg Slot.ofSite atSite.symm)
    have fits : (drawLabel at_.slot.site).length < Format.naturalBound := by
      rwa [atSite] at label
    obtain ⟨units, labelled, ok⟩ :=
      Derived.labelUnits_writes M L d (Lines.refusesAt at_) (drawLabel at_.slot.site)
        (drawLabel_bytes at_.slot.site) fits (leaves bytesTy List.mem_cons_self)
    obtain ⟨s', taken, again⟩ := Derived.takeUnits_valid M L d s units valid ok
    refine ⟨draw, s', ?_, again, counts⟩
    have planned' : (d.telling M L).plan at_.slot law e.τ = some draw := by
      rw [slot]
      exact planned
    have labelled' : (d.telling M L).label at_ = .ok units := labelled
    have taken' : (d.telling M L).take s units = .ok s' := taken
    unfold Telling.begin
    rw [planned']
    dsimp only
    rw [labelled']
    show ((d.telling M L).take s units >>= fun next => Except.ok (draw, next)) = _
    rw [taken']
    rfl
  decodes := fun decoder units ok => L.decodeAt_valid M decoder units ok
  draws := by
    intro own hearers at_ state count reads asked valid
    obtain ⟨units, next, gave, ok, more⟩ :=
      Derived.squeezeAt_valid M L d state count asked valid
    have squeezed : (d.telling M L).source = .squeezed (d.squeezeAt M L) := rfl
    unfold Telling.Source.onProtocol
    rw [ite_eq_right reads, squeezed]
    dsimp only
    rw [gave]
    exact ⟨ok, more⟩

end

end Lines

end Zkc.Core
