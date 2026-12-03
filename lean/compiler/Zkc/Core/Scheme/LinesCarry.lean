module

public import Zkc.Core.Scheme.Lines
public import Zkc.Core.Scheme.Line.TransportRuns

@[expose] public section

/-!
A scheme's transport carries the wire of a run.

The law of a layout is stated on the record (`Lines.LayoutLawful`): each leaf that the
resolution holds reads back what it writes for a valid value (`LeafRef.ReadsBack`), and the
layout's equality holds of a value and itself. No key, header or cast is quantified. The format
of every type that the proof holds then reads back every value that crosses
(`Lines.format_readsBack`), by the composition's theorem (`Format.compose_readsBack`): a law of
the leaves is a law of every type.

Under that law the transport of a layout that is read as it comes carries every wire of values
that cross (`Lines.streaming_carries`): what the writer wrote opens, the reader reads each
message back as the value written and accepts each told coin, and nothing is left.

The transport of a layout that recovers a message carries a wire of values that cross
(`Lines.compact_carries`) under the same law and three conditions on the wire: what the proof
holds of it is the record's `wire` in order, the slots of that are distinct, and each recovered
message is what its definition computes from the statement and what the proof holds. No site
is simulated: the proof is read ahead once, by the same lemma about the layout as before, and
then each value is found at its slot.
-/

namespace Zkc.Core

namespace Lines


section
variable {V : Vocabulary} (M : Model V) (L : Lines V)

/-- **The law of a scheme's layout**, on the record. Each leaf that the record holds reads
back what it writes for a valid value. For a compared entry: the equality holds of a valid
value and itself. -/
structure LayoutLawful : Prop where
  reads : ∀ (τ : V.Ty) (leaf : LeafRef V L.admitted.program.headers.fns L.unitTy τ),
    L.leaves.find τ = some leaf → leaf.ReadsBack M (L.fnTable M)
  equal : ∀ (slot : Slot) (τ : V.Ty)
    (equal : TypedFnRef V L.admitted.program.headers.fns [τ, τ] [.bool]),
    L.compared.find slot τ = some equal → ∀ (x : M.Val τ), M.Valid τ x →
      Local.result (equal.eval M (L.fnTable M) (.cons x (.cons x .nil))) =
        .ok (.cons (true : Bool) .nil)

/-- What a table finds at a slot and a type is an entry of it. -/
theorem SlotTable.mem_of_find {β : V.Ty → Type} :
    ∀ (table : SlotTable V β) (slot : Slot) (τ : V.Ty) (b : β τ),
      SlotTable.find slot τ table = some b → (slot, (⟨τ, b⟩ : (τ : V.Ty) × β τ)) ∈ table
  | [], _, _, _, found => nomatch found
  | (s, ⟨σ, c⟩) :: rest, slot, τ, b, found => by
      unfold SlotTable.find at found
      by_cases same : s = slot ∧ σ = τ
      · rw [dite_eq_left same] at found
        obtain ⟨rfl, rfl⟩ := same
        cases found
        exact List.mem_cons_self
      · rw [dite_eq_right same] at found
        exact List.mem_cons_of_mem _ (SlotTable.mem_of_find rest slot τ b found)

/-- **The layout's law, from a law of the members of the declared layout's module**: the
record holds that its leaves and its equalities are members of that module (`Lines.ofLayout`),
so what holds of every writer with every reader that the module names, and of every equality
that it names, holds of the record's. -/
theorem LayoutLawful.of_members
    (reads : ∀ (τ : V.Ty) (leaf : LeafRef V L.admitted.program.headers.fns L.unitTy τ),
      (LayoutSlot.write, leaf.write.hdr.key) ∈ L.layout.module.members →
      (LayoutSlot.read, leaf.read.hdr.key) ∈ L.layout.module.members →
      leaf.ReadsBack M (L.fnTable M))
    (equal : ∀ (τ : V.Ty) (equal : TypedFnRef V L.admitted.program.headers.fns [τ, τ] [.bool]),
      (LayoutSlot.equal, equal.hdr.key) ∈ L.layout.module.members →
      ∀ (x : M.Val τ), M.Valid τ x →
        Local.result (equal.eval M (L.fnTable M) (.cons x (.cons x .nil))) =
          .ok (.cons (true : Bool) .nil)) :
    L.LayoutLawful M := by
  have tied := L.ofLayout
  unfold Lines.Data.ofLayout at tied
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at tied
  refine ⟨fun τ leaf found => ?_, fun slot τ same at_ x valid => ?_⟩
  · have inside := tied.1 _ (LeafTable.mem_of_find _ found)
    exact reads τ leaf inside.1 inside.2
  · exact equal τ same (tied.2 _ (SlotTable.mem_of_find _ _ _ _ at_)) x valid

/-- Every value of a wire crosses: it is valid, and every `nat` in it and every length of a
collection with no size is below `2^64`. -/
def CrossesWire : Transport.Wire M → Prop
  | [] => True
  | .message _ τ x :: rest => Ty.Crosses M.toCarriers τ x ∧ CrossesWire rest
  | .told _ τ x :: rest => Ty.Crosses M.toCarriers τ x ∧ CrossesWire rest

/-- A wire whose values cross, with a wire after it whose values cross. -/
theorem crossesWire_append :
    ∀ (first second : Transport.Wire M), CrossesWire M first → CrossesWire M second →
      CrossesWire M (first ++ second)
  | [], _, _, later => later
  | .message _ _ _ :: rest, second, ⟨here, more⟩, later =>
      ⟨here, crossesWire_append rest second more later⟩
  | .told _ _ _ :: rest, second, ⟨here, more⟩, later =>
      ⟨here, crossesWire_append rest second more later⟩

variable {M L}

/-- The record has a leaf for every leaf type of a type that the proof holds. -/
theorem leaves_cover {slot : Slot} {τ : V.Ty} (held : (slot, τ) ∈ L.written) :
    ∀ leaf, leaf ∈ τ.leafTypes → (L.leaves.find leaf).isSome = true := by
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  exact fun leaf at_ => List.all_eq_true.mp (List.all_eq_true.mp covered.1.1.1.2 _ held) leaf at_

/-- **The format of a type that the proof holds reads back every value that crosses**, with
the layout's law. -/
theorem format_readsBack (lawful : L.LayoutLawful M) {slot : Slot} {τ : V.Ty}
    (held : (slot, τ) ∈ L.written) :
    (L.format M τ).ReadsBack (Ty.Crosses M.toCarriers τ) :=
  Format.compose_readsBack τ
    (LeafTable.leaves_readBack (fun leaf _ => lawful.reads leaf) (leaves_cover held))

/-- What the transport appends for a value: the units of the format's writer. -/
theorem appendUnits_ok {w written : List (M.Val L.unitTy)} {at_ : Occurrence} {τ : V.Ty}
    {x : M.Val τ} (ok : L.appendUnits M w at_ x = .ok written) :
    ∃ units : List (M.Val L.unitTy), (L.format M τ).write x = .ok units ∧
      written = w ++ units := by
  unfold appendUnits at ok
  cases wrote : (L.format M τ).write x with
  | error why => rw [wrote] at ok; cases ok
  | ok units =>
      rw [wrote] at ok
      exact ⟨units, rfl, (Except.ok.inj ok).symm⟩

/-- A value read from the units that are left, where the format's reader gives it. -/
theorem readWith_ok {r : L.Reading M} {refuse : Stop} {τ : V.Ty} {x : M.Val τ}
    {rest : List (M.Val L.unitTy)} (ok : (L.format M τ).read r.left = .ok (x, rest)) :
    L.readWith M r refuse τ = .ok (x, { r with left := rest }) := by
  unfold readWith
  rw [ok]

/-- What is read does not depend on the stop that units that are not a value would give. -/
theorem readWith_at {r : L.Reading M} {first second : Stop} {τ : V.Ty}
    {out : M.Val τ × L.Reading M} (ok : L.readWith M r first τ = .ok out) :
    L.readWith M r second τ = .ok out := by
  unfold readWith at ok ⊢
  cases read : (L.format M τ).read r.left with
  | error why => rw [read] at ok; cases ok
  | ok got => rw [read] at ok; exact ok

/-- **What was written for a value that crosses is read back**: from the units of the value
followed by any others, the value, and the others are left. -/
theorem reads_written (lawful : L.LayoutLawful M) {slot : Slot} {τ : V.Ty}
    (held : (slot, τ) ∈ L.written) {x : M.Val τ} (crosses : Ty.Crosses M.toCarriers τ x)
    {units : List (M.Val L.unitTy)} (wrote : (L.format M τ).write x = .ok units)
    (rest : List (M.Val L.unitTy)) (ahead : SlotTable V M.Val) (refuse : Stop) :
    L.readWith M ⟨units ++ rest, ahead⟩ refuse τ = .ok (x, ⟨rest, ahead⟩) := by
  obtain ⟨own, wroteOwn, reads⟩ := format_readsBack lawful held x crosses
  rw [wrote] at wroteOwn
  cases wroteOwn
  exact readWith_ok (r := ⟨units ++ rest, ahead⟩) (reads rest)

/-- A told coin against the carried one, where the layout's equality holds of the two. -/
theorem compareCarried_ok {at_ : Occurrence} {τ : V.Ty}
    {equal : TypedFnRef V L.admitted.program.headers.fns [τ, τ] [.bool]} {x y : M.Val τ}
    (ok : Local.result (equal.eval M (L.fnTable M) (.cons x (.cons y .nil))) =
      .ok (.cons (true : Bool) .nil)) :
    L.compareCarried M at_ equal x y = .ok () := by
  unfold compareCarried
  rw [ok]
  rfl

/-- **What the transport that is read as it comes wrote for a wire, it reads back**: from any
units already written, what is written after them is those units and a chunk, and from the
chunk followed by any units the reader reads the wire and is left with those units. -/
theorem streaming_reads (lawful : L.LayoutLawful M) :
    ∀ (wire : Transport.Wire M), CrossesWire M wire → ∀ (w written : List (M.Val L.unitTy)),
      (L.streaming M).writes w wire = .ok written →
      ∃ chunk : List (M.Val L.unitTy), written = w ++ chunk ∧
        ∀ (post : List (M.Val L.unitTy)) (ahead : SlotTable V M.Val),
          (L.streaming M).Reads ⟨chunk ++ post, ahead⟩ wire ⟨post, ahead⟩
  | [], _, w, written, fold => by
      cases fold
      exact ⟨[], (List.append_nil w).symm, fun post ahead => rfl⟩
  | .message at_ τ x :: rest, crosses, w, written, fold => by
      simp only [Transport.writes] at fold
      by_cases held : (at_.slot, τ) ∈ L.written
      · have step : (L.streaming M).write w at_ τ x = L.appendUnits M w at_ x := by
          simp only [streaming, held, ↓reduceIte]
        rw [step] at fold
        cases appended : L.appendUnits M w at_ x with
        | error why => rw [appended] at fold; cases fold
        | ok next =>
            rw [appended] at fold
            obtain ⟨units, wrote, rfl⟩ := appendUnits_ok appended
            obtain ⟨chunk, rfl, reads⟩ :=
              streaming_reads lawful rest crosses.2 (w ++ units) written fold
            refine ⟨units ++ chunk, List.append_assoc w units chunk, fun post ahead =>
              ⟨⟨chunk ++ post, ahead⟩, ?_, reads post ahead⟩⟩
            have read : (L.streaming M).read ⟨units ++ chunk ++ post, ahead⟩ at_ τ =
                L.readWith M ⟨units ++ chunk ++ post, ahead⟩ (Lines.rejectAt at_) τ := by
              simp only [streaming, held, ↓reduceIte]
            rw [read, List.append_assoc]
            exact reads_written lawful held crosses.1 wrote _ _ _
      · have step : (L.streaming M).write w at_ τ x = .error .undefined := by
          simp only [streaming, held, ↓reduceIte]
        rw [step] at fold
        cases fold
  | .told at_ τ x :: rest, crosses, w, written, fold => by
      simp only [Transport.writes] at fold
      cases compared : L.compared.find at_.slot.addedAt τ with
      | none =>
          have step : (L.streaming M).tell w at_ τ x = .ok w := by
            simp only [streaming, compared]
          rw [step] at fold
          obtain ⟨chunk, rfl, reads⟩ := streaming_reads lawful rest crosses.2 w written fold
          refine ⟨chunk, rfl, fun post ahead =>
            ⟨⟨chunk ++ post, ahead⟩, ?_, reads post ahead⟩⟩
          simp only [streaming, compared]
      | some equal =>
          by_cases held : (at_.slot.addedAt, τ) ∈ L.written
          · have step : (L.streaming M).tell w at_ τ x = L.appendUnits M w at_ x := by
              simp only [streaming, compared, held, ↓reduceIte]
            rw [step] at fold
            cases appended : L.appendUnits M w at_ x with
            | error why => rw [appended] at fold; cases fold
            | ok next =>
                rw [appended] at fold
                obtain ⟨units, wrote, rfl⟩ := appendUnits_ok appended
                obtain ⟨chunk, rfl, reads⟩ :=
                  streaming_reads lawful rest crosses.2 (w ++ units) written fold
                refine ⟨units ++ chunk, List.append_assoc w units chunk, fun post ahead =>
                  ⟨⟨chunk ++ post, ahead⟩, ?_, reads post ahead⟩⟩
                have next := reads_written lawful held crosses.1 wrote (chunk ++ post) ahead
                  (Lines.rejectAt at_)
                have same := compareCarried_ok (at_ := at_)
                  (lawful.equal at_.slot.addedAt τ equal compared x
                    (Ty.Crosses.valid _ _ _ crosses.1))
                simp only [streaming, compared, held, ↓reduceIte, List.append_assoc]
                rw [next]
                show (do
                  L.compareCarried M at_ equal x x
                  Except.ok (⟨chunk ++ post, ahead⟩ : L.Reading M)) = _
                rw [same]
                rfl
          · have step : (L.streaming M).tell w at_ τ x = .error .undefined := by
              simp only [streaming, compared, held, ↓reduceIte]
            rw [step] at fold
            cases fold

/-- **Two wires of one run**, the prover's and the verifier's: the same messages at the same
occurrences, and the same told values of the same coins, each told at an occurrence of its own
role (the coin's occurrence under the role's key of the telling line), so that the two tell at
one slot of the coin. -/
def SameWire : Transport.Wire M → Transport.Wire M → Prop
  | [], [] => True
  | .message at₁ τ₁ x₁ :: rest₁, .message at₂ τ₂ x₂ :: rest₂ =>
      at₁ = at₂ ∧ (⟨τ₁, x₁⟩ : (τ : V.Ty) × M.Val τ) = ⟨τ₂, x₂⟩ ∧ SameWire rest₁ rest₂
  | .told at₁ τ₁ x₁ :: rest₁, .told at₂ τ₂ x₂ :: rest₂ =>
      at₁.slot.addedAt = at₂.slot.addedAt ∧
        (⟨τ₁, x₁⟩ : (τ : V.Ty) × M.Val τ) = ⟨τ₂, x₂⟩ ∧ SameWire rest₁ rest₂
  | _, _ => False

/-- Whether a told coin is the carried one does not depend on where it was told. -/
theorem compareCarried_at {at₁ at₂ : Occurrence} {τ : V.Ty}
    {equal : TypedFnRef V L.admitted.program.headers.fns [τ, τ] [.bool]} {x y : M.Val τ}
    (ok : L.compareCarried M at₁ equal x y = .ok ()) :
    L.compareCarried M at₂ equal x y = .ok () := by
  unfold compareCarried at ok ⊢
  cases result : Local.result (equal.eval M (L.fnTable M) (.cons x (.cons y .nil))) with
  | error why => rw [result] at ok; cases ok
  | ok out =>
      obtain ⟨same, rfl⟩ := HList.one out
      rw [result] at ok
      by_cases holds : (same : Bool) = true
      · simp only [bind, Except.bind, holds, ↓reduceIte]
      · simp only [bind, Except.bind, holds] at ok
        cases ok

/-- **The transport that is read as it comes reads the verifier's wire where it reads the
prover's.** -/
theorem streaming_reads_same :
    ∀ (sent received : Transport.Wire M), SameWire sent received →
      ∀ (r last : L.Reading M), (L.streaming M).Reads r sent last →
        (L.streaming M).Reads r received last
  | [], [], _, _, _, reads => reads
  | .message at₁ τ₁ x₁ :: rest₁, .message at₂ τ₂ x₂ :: rest₂, same, r, last, reads => by
      obtain ⟨rfl, value, more⟩ := same
      cases value
      obtain ⟨next, read, later⟩ := reads
      exact ⟨next, read, streaming_reads_same rest₁ rest₂ more next last later⟩
  | .told at₁ τ₁ x₁ :: rest₁, .told at₂ τ₂ x₂ :: rest₂, same, r, last, reads => by
      obtain ⟨slot, value, more⟩ := same
      cases value
      obtain ⟨next, told, later⟩ := reads
      refine ⟨next, ?_, streaming_reads_same rest₁ rest₂ more next last later⟩
      simp only [streaming] at told ⊢
      rw [← slot]
      cases compared : L.compared.find at₁.slot.addedAt τ₁ with
      | none =>
          rw [compared] at told
          exact told
      | some equal =>
          rw [compared] at told
          dsimp only at told ⊢
          by_cases held : (at₁.slot.addedAt, τ₁) ∈ L.written
          · rw [ite_eq_left held] at told ⊢
            cases read : L.readWith M r (Lines.rejectAt at₁) τ₁ with
            | error why =>
                rw [read] at told
                cases told
            | ok out =>
                rw [read] at told
                rw [readWith_at (second := Lines.rejectAt at₂) read]
                cases compare : L.compareCarried M at₁ equal x₁ out.1 with
                | error why =>
                    have stops : (Except.error why : Except Stop (L.Reading M)) = .ok next := by
                      simpa only [bind, Except.bind, compare] using told
                    cases stops
                | ok _ =>
                    have other := compareCarried_at (at₂ := at₂) compare
                    simp only [bind, Except.bind, compare] at told
                    simp only [bind, Except.bind, other]
                    exact told
          · rw [ite_eq_right held] at told
            cases told
  | [], _ :: _, same, _, _, _ => same.elim
  | .message .. :: _, [], same, _, _, _ => same.elim
  | .told .. :: _, [], same, _, _, _ => same.elim
  | .message .. :: _, .told .. :: _, same, _, _, _ => same.elim
  | .told .. :: _, .message .. :: _, same, _, _, _ => same.elim

/-- **The transport of a layout that is read as it comes carries the prover's wire as the
verifier's**, for wires of one run whose values cross, with the layout's law: what the writer
wrote from nothing opens; the reader reads each message back as the value written and accepts
each told coin; and nothing is left. -/
theorem streaming_carries (lawful : L.LayoutLawful M) (sent received : Transport.Wire M)
    (crosses : CrossesWire M sent) (same : SameWire sent received) :
    (L.streaming M).Carries [] sent received := by
  refine Transport.Carries.as _ ?_ (streaming_reads_same sent received same)
  intro written fold
  obtain ⟨chunk, same, reads⟩ := streaming_reads lawful sent crosses [] written fold
  have whole : written = chunk ++ [] := by rw [same, List.nil_append, List.append_nil]
  exact ⟨⟨written, []⟩, ⟨[], []⟩, rfl, whole ▸ reads [] [], rfl⟩

/-! ## A layout that is read whole -/

/-- What the proof holds of a wire under a layout that recovers a message: each message that is
not recovered and each told coin that the layout carries, at its slot, with its value, in the
wire's order. -/
def heldOf (L : Lines V) : Transport.Wire M → SlotTable V M.Val
  | [] => []
  | .message at_ τ x :: rest =>
      if (L.recovered.find at_.slot τ).isSome then heldOf L rest
      else (at_.slot, ⟨τ, x⟩) :: heldOf L rest
  | .told at_ τ x :: rest =>
      if (L.compared.find at_.slot.addedAt τ).isSome then
        (at_.slot.addedAt, ⟨τ, x⟩) :: heldOf L rest
      else heldOf L rest

/-- The entry of a table whose slots are distinct is found at its slot and type. -/
theorem SlotTable.find_of_mem {β : V.Ty → Type} :
    ∀ (table : SlotTable V β) (slot : Slot) (τ : V.Ty) (b : β τ),
      (table.map (·.1)).Nodup → (slot, ⟨τ, b⟩) ∈ table → SlotTable.find slot τ table = some b
  | [], _, _, _, _, inside => nomatch inside
  | (s, ⟨σ, c⟩) :: rest, slot, τ, b, distinct, inside => by
      simp only [List.map_cons, List.nodup_cons] at distinct
      unfold SlotTable.find
      by_cases same : s = slot ∧ σ = τ
      · rw [dite_eq_left same]
        obtain ⟨rfl, rfl⟩ := same
        rcases List.mem_cons.mp inside with here | later
        · cases here; rfl
        · exact (distinct.1 (List.mem_map.mpr ⟨_, later, rfl⟩)).elim
      · rw [dite_eq_right same]
        rcases List.mem_cons.mp inside with here | later
        · cases here; exact (same ⟨rfl, rfl⟩).elim
        · exact SlotTable.find_of_mem rest slot τ b distinct.2 later

/-- **What the transport that is read whole wrote for a wire, it reads ahead**: the values
that the proof holds, at their slots, in the wire's order. -/
theorem compact_readsAhead (lawful : L.LayoutLawful M) (statement : List ((τ : V.Ty) × M.Val τ)) :
    ∀ (wire : Transport.Wire M), CrossesWire M wire → ∀ (w written : List (M.Val L.unitTy)),
      (L.compact M statement).writes w wire = .ok written →
      ∃ chunk : List (M.Val L.unitTy), written = w ++ chunk ∧
        ∀ (post : List (M.Val L.unitTy)) (ahead : SlotTable V M.Val),
          L.readAhead M ⟨chunk ++ post, ahead⟩
              ((heldOf L wire).map fun entry => (entry.1, entry.2.1)) =
            .ok ⟨post, ahead ++ heldOf L wire⟩
  | [], _, w, written, fold => by
      cases fold
      exact ⟨[], (List.append_nil w).symm, fun post ahead => by
        simp [heldOf, readAhead]⟩
  | .message at_ τ x :: rest, crosses, w, written, fold => by
      simp only [Transport.writes] at fold
      cases recovered : L.recovered.find at_.slot τ with
      | some recover =>
          have step : (L.compact M statement).write w at_ τ x = .ok w := by
            simp only [compact, recovered]
          rw [step] at fold
          obtain ⟨chunk, rfl, reads⟩ :=
            compact_readsAhead lawful statement rest crosses.2 w written fold
          refine ⟨chunk, rfl, fun post ahead => ?_⟩
          simp only [heldOf, recovered, Option.isSome_some, ite_true]
          exact reads post ahead
      | none =>
          by_cases held : (at_.slot, τ) ∈ L.written
          · have step : (L.compact M statement).write w at_ τ x = L.appendUnits M w at_ x := by
              simp only [compact, recovered, held, ↓reduceIte]
            rw [step] at fold
            cases appended : L.appendUnits M w at_ x with
            | error why => rw [appended] at fold; cases fold
            | ok next =>
                rw [appended] at fold
                obtain ⟨units, wrote, rfl⟩ := appendUnits_ok appended
                obtain ⟨chunk, rfl, reads⟩ :=
                  compact_readsAhead lawful statement rest crosses.2 (w ++ units) written fold
                refine ⟨units ++ chunk, List.append_assoc w units chunk, fun post ahead => ?_⟩
                have next := reads_written lawful held crosses.1 wrote (chunk ++ post) ahead
                  Lines.rejectWhole
                have more := reads post (ahead ++ [(at_.slot, ⟨τ, x⟩)])
                simp only [heldOf, recovered, Option.isSome_none, Bool.false_eq_true,
                  List.map_cons, readAhead, held, ↓reduceIte, List.append_assoc]
                rw [next]
                simp only [List.append_assoc, List.singleton_append] at more
                exact more
          · have step : (L.compact M statement).write w at_ τ x = .error .undefined := by
              simp only [compact, recovered, held, ↓reduceIte]
            rw [step] at fold
            cases fold
  | .told at_ τ x :: rest, crosses, w, written, fold => by
      simp only [Transport.writes] at fold
      cases compared : L.compared.find at_.slot.addedAt τ with
      | none =>
          have step : (L.compact M statement).tell w at_ τ x = .ok w := by
            simp only [compact, compared]
          rw [step] at fold
          obtain ⟨chunk, rfl, reads⟩ :=
            compact_readsAhead lawful statement rest crosses.2 w written fold
          refine ⟨chunk, rfl, fun post ahead => ?_⟩
          simp only [heldOf, compared, Option.isSome_none, Bool.false_eq_true, ite_false]
          exact reads post ahead
      | some equal =>
          by_cases held : (at_.slot.addedAt, τ) ∈ L.written
          · have step : (L.compact M statement).tell w at_ τ x = L.appendUnits M w at_ x := by
              simp only [compact, compared, held, ↓reduceIte]
            rw [step] at fold
            cases appended : L.appendUnits M w at_ x with
            | error why => rw [appended] at fold; cases fold
            | ok next =>
                rw [appended] at fold
                obtain ⟨units, wrote, rfl⟩ := appendUnits_ok appended
                obtain ⟨chunk, rfl, reads⟩ :=
                  compact_readsAhead lawful statement rest crosses.2 (w ++ units) written fold
                refine ⟨units ++ chunk, List.append_assoc w units chunk, fun post ahead => ?_⟩
                have next := reads_written lawful held crosses.1 wrote (chunk ++ post) ahead
                  Lines.rejectWhole
                have more := reads post (ahead ++ [(at_.slot.addedAt, ⟨τ, x⟩)])
                simp only [heldOf, compared, Option.isSome_some, List.map_cons,
                  readAhead, held, ↓reduceIte, List.append_assoc]
                rw [next]
                simp only [List.append_assoc, List.singleton_append] at more
                exact more
          · have step : (L.compact M statement).tell w at_ τ x = .error .undefined := by
              simp only [compact, compared, held, ↓reduceIte]
            rw [step] at fold
            cases fold

/-- What the proof holds of the rest of a wire, it holds of the wire. -/
theorem heldOf_rest (entry : Transport.Entry M) (rest : Transport.Wire M) :
    ∀ held ∈ heldOf L rest, held ∈ heldOf L (entry :: rest) := by
  intro held inside
  cases entry with
  | message at_ τ x =>
      unfold heldOf
      split
      · exact inside
      · exact List.mem_cons_of_mem _ inside
  | told at_ τ x =>
      unfold heldOf
      split
      · exact List.mem_cons_of_mem _ inside
      · exact inside

/-- A message of a wire that is not recovered is among what the proof holds. -/
theorem mem_heldOf_message {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ}
    (kept : L.recovered.find at_.slot τ = none) :
    ∀ (wire : Transport.Wire M), Transport.Entry.message at_ τ x ∈ wire →
      (at_.slot, (⟨τ, x⟩ : (τ : V.Ty) × M.Val τ)) ∈ heldOf L wire
  | [], inside => nomatch inside
  | entry :: rest, inside => by
      rcases List.mem_cons.mp inside with here | later
      · subst here
        simp only [heldOf, kept, Option.isSome_none, Bool.false_eq_true, ite_false]
        exact List.mem_cons_self
      · exact heldOf_rest entry rest _ (mem_heldOf_message kept rest later)

/-- A told coin of a wire that the layout carries is among what the proof holds. -/
theorem mem_heldOf_told {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ}
    {equal : TypedFnRef V L.admitted.program.headers.fns [τ, τ] [.bool]}
    (carried : L.compared.find at_.slot.addedAt τ = some equal) :
    ∀ (wire : Transport.Wire M), Transport.Entry.told at_ τ x ∈ wire →
      (at_.slot.addedAt, (⟨τ, x⟩ : (τ : V.Ty) × M.Val τ)) ∈ heldOf L wire
  | [], inside => nomatch inside
  | entry :: rest, inside => by
      rcases List.mem_cons.mp inside with here | later
      · subst here
        simp only [heldOf, carried, Option.isSome_some, ite_true]
        exact List.mem_cons_self
      · exact heldOf_rest entry rest _ (mem_heldOf_told carried rest later)

/-- **The transport that is read whole reads a wire from what it read ahead**: a message that
the proof holds and a carried coin are the values at their slots, which are distinct, and a
recovered message is what its definition computes, where it computes the wire's value. -/
theorem compact_reads (lawful : L.LayoutLawful M) (statement : List ((τ : V.Ty) × M.Val τ))
    {wire : Transport.Wire M} (r : L.Reading M) (holds : r.ahead = heldOf L wire)
    (distinct : ((heldOf L wire).map (·.1)).Nodup)
    (recovers : ∀ (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ) recover,
      Transport.Entry.message at_ τ x ∈ wire → L.recovered.find at_.slot τ = some recover →
        L.recoverMessage M statement r recover = .ok x) :
    ∀ (sub : Transport.Wire M), (∀ entry ∈ sub, entry ∈ wire) → CrossesWire M sub →
      (L.compact M statement).Reads r sub r
  | [], _, _ => rfl
  | .message at_ τ x :: rest, within, valid => by
      refine ⟨r, ?_, compact_reads lawful statement r holds distinct recovers rest
        (fun entry inside => within entry (List.mem_cons_of_mem _ inside)) valid.2⟩
      cases recovered : L.recovered.find at_.slot τ with
      | some recover =>
          have computed := recovers at_ τ x recover (within _ List.mem_cons_self) recovered
          simp only [compact, recovered]
          rw [computed]
          rfl
      | none =>
          have found : r.ahead.find at_.slot τ = some x :=
            SlotTable.find_of_mem _ _ _ _ (holds ▸ distinct)
              (holds ▸ mem_heldOf_message recovered wire (within _ List.mem_cons_self))
          simp only [compact, recovered, found]
  | .told at_ τ x :: rest, within, valid => by
      refine ⟨r, ?_, compact_reads lawful statement r holds distinct recovers rest
        (fun entry inside => within entry (List.mem_cons_of_mem _ inside)) valid.2⟩
      cases compared : L.compared.find at_.slot.addedAt τ with
      | none => simp only [compact, compared]
      | some equal =>
          have found : r.ahead.find at_.slot.addedAt τ = some x :=
            SlotTable.find_of_mem _ _ _ _ (holds ▸ distinct)
              (holds ▸ mem_heldOf_told compared wire (within _ List.mem_cons_self))
          have same := compareCarried_ok (at_ := at_)
            (lawful.equal at_.slot.addedAt τ equal compared x
              (Ty.Crosses.valid _ _ _ valid.1))
          simp only [compact, compared, found]
          rw [same]
          rfl

/-- **The transport of a layout that recovers a message carries a wire of values that cross**,
with the layout's law, where: what the proof holds of the wire is the record's `wire`, slot by
slot in order (the order in which the proof is read whole); those slots are distinct; and each
recovered message of the wire is what its definition computes from the statement and what the
proof holds. The first is the order of a straight shape's events, the second a check of the
layout's sites, and the third the scheme's own algebra. -/
theorem compact_carries_own (lawful : L.LayoutLawful M)
    (statement : List ((τ : V.Ty) × M.Val τ))
    (wire : Transport.Wire M) (crosses : CrossesWire M wire)
    (ordered : ((heldOf L wire).map fun entry => (entry.1, entry.2.1)) = L.wire)
    (distinct : (L.wire.map (·.1)).Nodup)
    (recovers : ∀ (r : L.Reading M), r.ahead = heldOf L wire →
      ∀ (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ) recover,
        Transport.Entry.message at_ τ x ∈ wire → L.recovered.find at_.slot τ = some recover →
          L.recoverMessage M statement r recover = .ok x) :
    (L.compact M statement).Carries [] wire wire := by
  intro written fold
  obtain ⟨chunk, same, ahead⟩ :=
    compact_readsAhead lawful statement wire crosses [] written fold
  have whole : written = chunk ++ [] := by rw [same, List.nil_append, List.append_nil]
  have read : L.readAhead M ⟨written, []⟩
      ((heldOf L wire).map fun entry => (entry.1, entry.2.1)) =
        .ok ⟨[], [] ++ heldOf L wire⟩ := whole ▸ ahead [] []
  rw [ordered] at read
  have slots : ((heldOf L wire).map (·.1)).Nodup := by
    have mapped : (heldOf L wire).map (·.1) = L.wire.map (·.1) := by
      rw [← ordered, List.map_map]; rfl
    rw [mapped]; exact distinct
  refine ⟨⟨[], [] ++ heldOf L wire⟩, ⟨[], [] ++ heldOf L wire⟩, ?_, ?_, rfl⟩
  · show (do
      let r ← L.readAhead M ⟨written, []⟩ L.wire
      L.readOut M r
      Except.ok r) = _
    rw [read]
    rfl
  · exact compact_reads lawful statement _ (List.nil_append _) slots
      (recovers _ (List.nil_append _)) wire (fun _ inside => inside) crosses

/-- **The transport that is read whole reads the verifier's wire where it reads the
prover's.** -/
theorem compact_reads_same (statement : List ((τ : V.Ty) × M.Val τ)) :
    ∀ (sent received : Transport.Wire M), SameWire sent received →
      ∀ (r last : L.Reading M), (L.compact M statement).Reads r sent last →
        (L.compact M statement).Reads r received last
  | [], [], _, _, _, reads => reads
  | .message at₁ τ₁ x₁ :: rest₁, .message at₂ τ₂ x₂ :: rest₂, same, r, last, reads => by
      obtain ⟨rfl, value, more⟩ := same
      cases value
      obtain ⟨next, read, later⟩ := reads
      exact ⟨next, read, compact_reads_same statement rest₁ rest₂ more next last later⟩
  | .told at₁ τ₁ x₁ :: rest₁, .told at₂ τ₂ x₂ :: rest₂, same, r, last, reads => by
      obtain ⟨slot, value, more⟩ := same
      cases value
      obtain ⟨next, told, later⟩ := reads
      refine ⟨next, ?_, compact_reads_same statement rest₁ rest₂ more next last later⟩
      simp only [compact] at told ⊢
      rw [← slot]
      cases compared : L.compared.find at₁.slot.addedAt τ₁ with
      | none =>
          rw [compared] at told
          exact told
      | some equal =>
          rw [compared] at told
          dsimp only at told ⊢
          cases found : r.ahead.find at₁.slot.addedAt τ₁ with
          | none =>
              rw [found] at told
              cases told
          | some carried =>
              rw [found] at told
              dsimp only at told ⊢
              cases compare : L.compareCarried M at₁ equal x₁ carried with
              | error why =>
                  have stops : (Except.error why : Except Stop (L.Reading M)) = .ok next := by
                    simpa only [bind, Except.bind, compare] using told
                  cases stops
              | ok _ =>
                  have other := compareCarried_at (at₂ := at₂) compare
                  simp only [bind, Except.bind, compare] at told
                  simp only [bind, Except.bind, other]
                  exact told
  | [], _ :: _, same, _, _, _ => same.elim
  | .message .. :: _, [], same, _, _, _ => same.elim
  | .told .. :: _, [], same, _, _, _ => same.elim
  | .message .. :: _, .told .. :: _, same, _, _, _ => same.elim
  | .told .. :: _, .message .. :: _, same, _, _, _ => same.elim

/-- **The transport of a layout that recovers a message carries the prover's wire as the
verifier's**, for wires of one run, under the conditions of `compact_carries_own` on the
prover's wire. -/
theorem compact_carries (lawful : L.LayoutLawful M) (statement : List ((τ : V.Ty) × M.Val τ))
    (sent received : Transport.Wire M) (crosses : CrossesWire M sent)
    (same : SameWire sent received)
    (ordered : ((heldOf L sent).map fun entry => (entry.1, entry.2.1)) = L.wire)
    (distinct : (L.wire.map (·.1)).Nodup)
    (recovers : ∀ (r : L.Reading M), r.ahead = heldOf L sent →
      ∀ (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ) recover,
        Transport.Entry.message at_ τ x ∈ sent → L.recovered.find at_.slot τ = some recover →
          L.recoverMessage M statement r recover = .ok x) :
    (L.compact M statement).Carries [] sent received :=
  Transport.Carries.as _
    (compact_carries_own lawful statement sent crosses ordered distinct recovers)
    (compact_reads_same statement sent received same)

end

end Lines

end Zkc.Core
