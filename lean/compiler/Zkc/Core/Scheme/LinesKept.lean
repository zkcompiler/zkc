module

public import Zkc.Core.Scheme.LinesComplete
public import Zkc.Core.Scheme.Line.Kept
import Zkc.Core.Scheme.FunctionStops

@[expose] public section

/-!
What the telling line of a derived scheme keeps.

The line's own computations are defined on valid values that cross, by admission and what the
record's cover gives. A leaf of a table of an admitted program writes every valid value with
valid units (`LeafRef.format_writes`), so the format of a type under the suite's unit layout
writes every value that crosses (`Lines.Derived.format_writes`, from `Format.compose_writes`),
where the unit table has the type's leaves. A label of fewer than `2^64` bytes crosses
(`labelValue_crosses`). The suite's `absorb` and its `squeeze` at a count that the record has
keep a valid state (`Lines.Derived.takeUnits_valid`, `Lines.Derived.squeezeAt_valid`).

The cover gives the rest at an event of the entry's shape: the unit table's leaves for a
label, the statement's inputs and each absorbed type; the plan of a coin that the line
derives, with a `squeeze` at each count that it reads; the labels' lengths
(`Lines.derived_covered`, `Lines.coin_planned`).

So the line of a derived scheme keeps the invariant "the suite's state is valid" at each
event of the entry's shape that meets what completeness asks there (`Lines.telling_kept`,
with `Lines.Meets`), and its first state is defined and valid where the statement's inputs
cross (`Lines.Derived.first_valid`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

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

variable {unitTy : V.Ty}

/-- A leaf of an admitted program writes every valid value, with valid units. -/
theorem LeafRef.format_writes (a : Admitted V) {τ : V.Ty}
    (leaf : LeafRef V a.program.headers.fns unitTy τ) :
    (leaf.format M (Defs.fnTable M a.program.defs)).Writes (M.Valid unitTy) (M.Valid τ) := by
  intro x valid
  obtain ⟨results, ran, ok⟩ := TypedFnRef.eval_valid (M := M) a leaf.write (.cons x .nil)
    ⟨valid, trivial⟩
  cases results with
  | cons units rest =>
      cases rest
      refine ⟨units, ?_, fun u inside => ok.1.1 u inside⟩
      simp only [LeafRef.format, ran]

/-- The leaves of a table of an admitted program write, at the types that the table has. -/
theorem LeafTable.leaves_write (a : Admitted V)
    (table : LeafTable V a.program.headers.fns unitTy) {types : List V.Ty}
    (covered : ∀ τ, τ ∈ types → (table.find τ).isSome = true) :
    (table.leaves M (Defs.fnTable M a.program.defs)).Write (M.Valid unitTy) types := by
  constructor
  · intro bound at_
    have here := covered _ at_
    simp only [LeafTable.leaves]
    cases found : table.find (.fin bound) with
    | none => rw [found] at here; cases here
    | some leaf => exact LeafRef.format_writes a leaf
  · intro key at_
    have here := covered _ at_
    simp only [LeafTable.leaves]
    cases found : table.find (.nominal key) with
    | none => rw [found] at here; cases here
    | some leaf => exact LeafRef.format_writes a leaf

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

/-- The suite's `squeeze` at a count that the record has, from a valid state: the units of one
draw, valid and of that count, and a valid state. -/
theorem Derived.squeezeAt_valid (d : L.DerivedPart) (s : M.Val d.stateTy) (count : Nat)
    (found : (d.squeezes.find count).isSome = true) (valid : M.Valid d.stateTy s) :
    ∃ units s', d.squeezeAt M L s count = .ok (units, s') ∧ UnitsOf M d.unitTy count units ∧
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
    (ok : UnitsOf M unitTy decoder.count units) :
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
type of a label, of each input of the statement and of each absorbed type; each count that a
derived coin's draw reads has its `squeeze`; and the label of each event of the entry and of
each input of the statement is shorter than `2^64` bytes. -/
theorem derived_covered {d : L.DerivedPart} (some_ : L.derived = some d) :
    (∀ τ, τ ∈ bytesTy :: statementOf L.entry L.prover L.verifier ++ d.absorbed.map (·.2.1) →
        ∀ leaf, leaf ∈ τ.leafTypes → (d.units.find leaf).isSome = true) ∧
      (∀ coin, coin ∈ d.derived →
        ∀ count, count ∈ Draw.counts coin.2.2.2 → (d.squeezes.find count).isSome = true) ∧
      (∀ e, e ∈ L.entry.shape.events [] id →
        (msgLabel e.site).length < Format.naturalBound ∧
          (drawLabel e.site).length < Format.naturalBound) ∧
      ∀ i, i < (statementOf L.entry L.prover L.verifier).length →
        (stmtLabel i).length < Format.naturalBound := by
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  have third := covered.1.1.2
  rw [some_] at third
  simp only [Bool.and_eq_true] at third
  obtain ⟨⟨⟨⟨leaves, counts⟩, _⟩, labels⟩, numbers⟩ := third
  refine ⟨fun τ inside leaf at_ => ?_, fun coin inside count at_ => ?_, fun e inside => ?_,
    fun i below => ?_⟩
  · exact List.all_eq_true.mp (List.all_eq_true.mp leaves τ inside) leaf at_
  · exact List.all_eq_true.mp (List.all_eq_true.mp counts coin inside) count at_
  · obtain ⟨absorbs, mem⟩ := L.events_covered inside
    have both := List.all_eq_true.mp labels (e, absorbs) mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at both
    exact both
  · exact of_decide_eq_true (List.all_eq_true.mp numbers i (List.mem_range.mpr below))

/-- **A coin that the line of a derived scheme derives has its plan**, at the coin's slot, for
its law, and a `squeeze` at each count that the plan reads. -/
theorem coin_planned {d : L.DerivedPart} (some_ : L.derived = some d) {e : ShapeEvent V}
    (inside : e ∈ L.entry.shape.events [] id) {law : V.LawKey} {owner : Role}
    {hearers : List Role} (ofClass : e.cls = .given (.coin law) owner hearers)
    (told : owner = L.verifier ∧ L.prover ∈ hearers) :
    ∃ draw, Derived.plan L d (Slot.ofSite e.site) law e.τ = some draw ∧
      ∀ count, count ∈ Draw.counts draw → (d.squeezes.find count).isSome = true := by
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
      refine ⟨entry.2, ?_, fun count at_ => ?_⟩
      · unfold Derived.plan
        rw [found]
        exact ite_eq_left same
      · exact (L.derived_covered some_).2.1 _
          (SlotTable.mem_of_find d.derived _ _ entry found) count at_

/-! ## What completeness asks at an event -/

/-- **What completeness asks of an event of the protocol as written, beside the source's
answer**: a message of the prover crosses; at a coin that a role hears, every valid value of
its type is one that its law allows there, and crosses. -/
def Sends : GOp M → Prop
  | .flow _ giver _ _ τ x => giver = L.prover → Ty.Crosses M.toCarriers τ x
  | .given (.coin law) _ (_ :: _) _ ins payload τ =>
      ∀ v, M.Valid τ v → Allows M (.coin law) ins payload τ v ∧ Ty.Crosses M.toCarriers τ v
  | .given .. => True

/-- **What completeness asks of an event of the protocol as written**: the source has an
answer where a value is asked of it (`Source.Answered`), and what `Lines.Sends` asks. -/
def Meets (source : Source M) (op : GOp M) : Prop :=
  Source.Answered M source op ∧ L.Sends M op

/-- At a flow of the entry's shape that meets what completeness asks: its reply is permitted,
its occurrence is the program's, and a message of the prover crosses. -/
theorem meets_flow (source : Source M) {kind : FlowKind} {giver : Role} {getters : List Role}
    {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ}
    (meets : L.Meets M source (.flow kind giver getters at_ τ x) ∧
      GOp.OfShape (M := M) (L.entry.shape.events [] id) (.flow kind giver getters at_ τ x)) :
    Source.Replies M source (.flow kind giver getters at_ τ x) () ∧
      at_.addedByLine = false ∧ (giver = L.prover → Ty.Crosses M.toCarriers τ x) :=
  ⟨trivial, Occurrence.addedByLine_ofProgram meets.2.1, meets.1.2⟩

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
  | cons _ _ => exact meets.2 v valid

/-- At every other value that the world gives at an event of the entry's shape that meets what
completeness asks: the source has an answer, which is a permitted reply. -/
theorem meets_others (source : Source M) {kind : GivenKind V} {owner : Role}
    {hearers : List Role} {at_ : Occurrence} {ins : List V.Ty} {payload : HList M.Val ins}
    {τ : V.Ty}
    (meets : L.Meets M source (.given kind owner hearers at_ ins payload τ) ∧
      GOp.OfShape (M := M) (L.entry.shape.events [] id)
        (.given kind owner hearers at_ ins payload τ))
    (other : ∀ law, kind = .coin law → ¬(owner = L.verifier ∧ L.prover ∈ hearers)) :
    (source at_ τ).isSome = true ∧
      ∀ v, source at_ τ = some v →
        Source.Replies M source (.given kind owner hearers at_ ins payload τ) v := by
  cases kind with
  | request service => exact ⟨meets.1.1, fun _ given => given⟩
  | coin law =>
      cases hearers with
      | nil => exact ⟨meets.1.1, fun _ given => given⟩
      | cons first rest =>
          obtain ⟨e, inside, _, _, ofClass⟩ := meets.2.2
          rcases participants_coin ofClass (L.parties e inside) with nobody | heard
          · cases nobody
          · exact absurd ⟨heard.2.1, heard.2.2⟩ (other law rfl)

/-! ## The line of a derived scheme keeps -/

/-- **The telling line of a derived scheme keeps the invariant "the suite's state is
valid"**, at each event of the entry's shape that meets what completeness asks, with a
`squeeze` of the record at each count that a plan reads. -/
theorem telling_kept {d : L.DerivedPart} (some_ : L.derived = some d) (source : Source M) :
    (d.telling M L).Kept L.prover L.verifier (fun s => M.Valid d.stateTy s)
      (fun op => L.Meets M source op ∧ GOp.OfShape (M := M) (L.entry.shape.events [] id) op)
      (fun count => (d.squeezes.find count).isSome = true) where
  absorbs := by
    intro s kind getters at_ τ x valid meets gets flagged
    obtain ⟨leaves, _, labels, _⟩ := L.derived_covered some_
    obtain ⟨e, inside, atSite, _, _⟩ := meets.2.2
    have fits : (msgLabel at_.slot.site).length < Format.naturalBound := by
      have := (labels e inside).1
      rwa [atSite] at this
    have absorbed : τ ∈ d.absorbed.map (·.2.1) := by
      have found : (d.absorbed.find at_.slot τ).isSome = true := by
        cases at' : d.absorbed.find at_.slot τ with
        | none =>
            have none_ : (d.telling M L).absorbs at_.slot kind τ = false := by
              show ((d.absorbed.find at_.slot τ).any fun found => decide (found = kind)) = false
              rw [at']
              rfl
            rw [none_] at flagged
            cases flagged
        | some _ => rfl
      cases at' : d.absorbed.find at_.slot τ with
      | none => rw [at'] at found; cases found
      | some held =>
          exact List.mem_map.mpr ⟨_, SlotTable.mem_of_find d.absorbed _ _ held at', rfl⟩
    obtain ⟨units, wrote, ok⟩ :=
      Derived.unitsUnder_writes M L d (Lines.refusesAt at_) (msgLabel at_.slot.site)
        (msgLabel_bytes at_.slot.site) fits (leaves bytesTy List.mem_cons_self) x
        (meets.1.2 rfl)
        (leaves τ (List.mem_cons_of_mem _ (List.mem_append_right _ absorbed)))
    obtain ⟨s', taken, again⟩ := Derived.takeUnits_valid M L d s units valid ok
    refine ⟨s', ?_, again⟩
    show (d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
      (msgLabel_bytes at_.slot.site) x >>= fun units => d.takeUnits M L s units) = _
    rw [wrote]
    exact taken
  begins := by
    intro s law hearers at_ ins payload τ valid meets hears
    obtain ⟨leaves, _, labels, _⟩ := L.derived_covered some_
    obtain ⟨program, e, inside, atSite, rfl, ofClass⟩ := meets.2
    obtain ⟨draw, planned, counts⟩ := L.coin_planned some_ inside ofClass ⟨rfl, hears⟩
    have slot : at_.slot = Slot.ofSite e.site :=
      (Occurrence.slot_ofProgram program).trans (congrArg Slot.ofSite atSite.symm)
    have fits : (drawLabel at_.slot.site).length < Format.naturalBound := by
      have := (labels e inside).2
      rwa [atSite] at this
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
  squeezes :=
    ⟨d.squeezeAt M L, rfl, fun s count asked valid =>
      Derived.squeezeAt_valid M L d s count asked valid⟩

end

end Lines

end Zkc.Core
