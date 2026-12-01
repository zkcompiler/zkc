module

public import Zkc.Core.Scheme.Lines
public import Zkc.Core.Scheme.Line.TransportRuns

@[expose] public section

/-!
A scheme's transport carries the wire of a run.

The law of a layout is stated on the record, at the entries that the resolution holds
(`Lines.LayoutLawful`): what the layout's write gives for a valid value, its read gives back
at the place where it stands in the units, whatever is before and after; and its equality
holds of a value and itself. No key, header or cast is quantified.

Under that law the transport of a layout that is read as it comes carries every wire of valid
values (`Lines.streaming_carries`): what the writer wrote opens, the reader reads each message
back as the value written and accepts each told coin, and nothing is left.

The transport of a layout that recovers a message carries a wire of valid values
(`Lines.compact_carries`) under the same law and three conditions on the wire: what the proof
holds of it is the record's `wire` in order, the slots of that are distinct, and each recovered
message is what its definition computes from the statement and what the proof holds. No site
is simulated: the proof is read ahead once, by the same lemma about the layout as before, and
then each value is found at its slot.
-/

namespace Zkc.Core

namespace Lines

open LayerBuild

section
variable {V : Vocabulary} (M : Model V) (L : Lines V)

/-- **The law of a scheme's layout**, at the entries of the record. For a written entry: where
the write gives units for a valid value, the read at the place of those units, among any
units before and after, gives the value and the place after them. For a compared entry: the
equality holds of a valid value and itself. -/
structure LayoutLawful : Prop where
  reads : ∀ (slot : Slot) (τ : V.Ty)
    (found : TypedFnRef V L.admitted.program.headers.fns [τ] [.seq L.unitTy none] ×
      SafeFnRef V L.admitted.program.headers.fns [.seq L.unitTy none, .nat] [τ, .nat]),
    L.written.find slot τ = some found →
    ∀ (x : M.Val τ) (units pre post : List (M.Val L.unitTy)), M.Valid τ x →
      Local.result (found.1.eval M (L.fnTable M) (.cons x .nil)) = .ok (.cons units .nil) →
      Local.result (found.2.eval M (L.fnTable M)
          (.cons (pre ++ units ++ post : List (M.Val L.unitTy))
            (.cons (pre.length : Nat) .nil))) =
        .ok (.cons x (.cons (pre.length + units.length : Nat) .nil))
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
record holds that its transport's tables are members of that module (`Lines.ofLayout`), so
what holds of every write with every read that the module names, and of every equality that
it names, holds of the record's entries. -/
theorem LayoutLawful.of_members
    (reads : ∀ (τ : V.Ty)
      (write : TypedFnRef V L.admitted.program.headers.fns [τ] [.seq L.unitTy none])
      (read : SafeFnRef V L.admitted.program.headers.fns [.seq L.unitTy none, .nat] [τ, .nat]),
      (LayoutSlot.write, write.hdr.key) ∈ L.layout.module.members →
      (LayoutSlot.read, read.hdr.key) ∈ L.layout.module.members →
      ∀ (x : M.Val τ) (units pre post : List (M.Val L.unitTy)), M.Valid τ x →
        Local.result (write.eval M (L.fnTable M) (.cons x .nil)) = .ok (.cons units .nil) →
        Local.result (read.eval M (L.fnTable M)
            (.cons (pre ++ units ++ post : List (M.Val L.unitTy))
              (.cons (pre.length : Nat) .nil))) =
          .ok (.cons x (.cons (pre.length + units.length : Nat) .nil)))
    (equal : ∀ (τ : V.Ty) (equal : TypedFnRef V L.admitted.program.headers.fns [τ, τ] [.bool]),
      (LayoutSlot.equal, equal.hdr.key) ∈ L.layout.module.members →
      ∀ (x : M.Val τ), M.Valid τ x →
        Local.result (equal.eval M (L.fnTable M) (.cons x (.cons x .nil))) =
          .ok (.cons (true : Bool) .nil)) :
    L.LayoutLawful M := by
  have tied := L.ofLayout
  unfold Lines.Data.ofLayout at tied
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at tied
  refine ⟨fun slot τ found at_ x units pre post valid gives => ?_,
    fun slot τ same at_ x valid => ?_⟩
  · have inside := tied.1 _ (SlotTable.mem_of_find _ _ _ _ at_)
    exact reads τ found.1 found.2 inside.1 inside.2 x units pre post valid gives
  · exact equal τ same (tied.2 _ (SlotTable.mem_of_find _ _ _ _ at_)) x valid

/-- Every value of a wire is valid. -/
def ValidWire : Transport.Wire M → Prop
  | [] => True
  | .message _ τ x :: rest => M.Valid τ x ∧ ValidWire rest
  | .told _ τ x :: rest => M.Valid τ x ∧ ValidWire rest

variable {M L}

/-- What the layout's write appends: its units, where it gives them. -/
theorem appendUnits_ok {w written : List (M.Val L.unitTy)} {τ : V.Ty}
    {write : TypedFnRef V L.admitted.program.headers.fns [τ] [.seq L.unitTy none]} {x : M.Val τ}
    (ok : L.appendUnits M w write x = .ok written) :
    ∃ units : List (M.Val L.unitTy),
      Local.result (write.eval M (L.fnTable M) (.cons x .nil)) = .ok (.cons units .nil) ∧
        written = w ++ units := by
  unfold appendUnits at ok
  cases result : Local.result (write.eval M (L.fnTable M) (.cons x .nil)) with
  | error why => rw [result] at ok; cases ok
  | ok out =>
      obtain ⟨units, rfl⟩ := HList.one out
      rw [result] at ok
      exact ⟨units, rfl, (Except.ok.inj ok).symm⟩

/-- A value read at the place reached, where the layout's read gives it. -/
theorem readNext_ok {r : L.Reading M} {τ : V.Ty}
    {read : SafeFnRef V L.admitted.program.headers.fns [.seq L.unitTy none, .nat] [τ, .nat]}
    {x : M.Val τ} {place : Nat}
    (ok : Local.result (read.eval M (L.fnTable M)
      (.cons (r.cells : List (M.Val L.unitTy)) (.cons (r.place : Nat) .nil))) =
        .ok (.cons x (.cons place .nil))) :
    L.readNext M r read = .ok (x, { r with place := place }) := by
  unfold readNext
  rw [ok]
  rfl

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
place after those units the reader reads the wire, among any units after the chunk, and
stands after the chunk. -/
theorem streaming_reads (lawful : L.LayoutLawful M) :
    ∀ (wire : Transport.Wire M), ValidWire M wire → ∀ (w written : List (M.Val L.unitTy)),
      (L.streaming M).writes w wire = .ok written →
      ∃ chunk : List (M.Val L.unitTy), written = w ++ chunk ∧
        ∀ (cells post : List (M.Val L.unitTy)) (ahead : SlotTable V M.Val),
          cells = w ++ chunk ++ post →
          (L.streaming M).Reads ⟨cells, w.length, ahead⟩ wire
            ⟨cells, w.length + chunk.length, ahead⟩
  | [], _, w, written, fold => by
      cases fold
      exact ⟨[], (List.append_nil w).symm, fun cells post ahead _ => rfl⟩
  | .message at_ τ x :: rest, valid, w, written, fold => by
      simp only [Transport.writes] at fold
      cases found : L.written.find at_.slot τ with
      | none =>
          have step : (L.streaming M).write w at_ τ x = .error .undefined := by
            simp only [streaming, found]
          rw [step] at fold
          cases fold
      | some entry =>
          have step : (L.streaming M).write w at_ τ x = L.appendUnits M w entry.1 x := by
            simp only [streaming, found]
          rw [step] at fold
          cases appended : L.appendUnits M w entry.1 x with
          | error why => rw [appended] at fold; cases fold
          | ok next =>
              rw [appended] at fold
              obtain ⟨units, gives, rfl⟩ := appendUnits_ok appended
              obtain ⟨chunk, rfl, reads⟩ :=
                streaming_reads lawful rest valid.2 (w ++ units) written fold
              refine ⟨units ++ chunk, List.append_assoc w units chunk, fun cells post ahead same => ?_⟩
              have back := lawful.reads at_.slot τ entry found x units w (chunk ++ post) valid.1
                gives
              have here : cells = w ++ units ++ (chunk ++ post) := by
                rw [same]; simp only [List.append_assoc]
              refine ⟨⟨cells, w.length + units.length, ahead⟩, ?_, ?_⟩
              · have read : (L.streaming M).read ⟨cells, w.length, ahead⟩ at_ τ =
                    L.readNext M ⟨cells, w.length, ahead⟩ entry.2 := by
                  simp only [streaming, found]
                rw [read]
                exact readNext_ok (r := ⟨cells, w.length, ahead⟩) (here ▸ back)
              · have more := reads cells post ahead (by rw [same]; simp only [List.append_assoc])
                rw [List.length_append] at more
                rw [List.length_append, ← Nat.add_assoc]
                exact more
  | .told at_ τ x :: rest, valid, w, written, fold => by
      simp only [Transport.writes] at fold
      cases compared : L.compared.find at_.slot.addedAt τ with
      | none =>
          have step : (L.streaming M).tell w at_ τ x = .ok w := by
            simp only [streaming, compared]
          rw [step] at fold
          obtain ⟨chunk, rfl, reads⟩ := streaming_reads lawful rest valid.2 w written fold
          refine ⟨chunk, rfl, fun cells post ahead same =>
            ⟨⟨cells, w.length, ahead⟩, ?_, reads cells post ahead same⟩⟩
          simp only [streaming, compared]
      | some equal =>
          cases found : L.written.find at_.slot.addedAt τ with
          | none =>
              have step : (L.streaming M).tell w at_ τ x = .error .undefined := by
                simp only [streaming, compared, found]
              rw [step] at fold
              cases fold
          | some entry =>
              have step : (L.streaming M).tell w at_ τ x = L.appendUnits M w entry.1 x := by
                simp only [streaming, compared, found]
              rw [step] at fold
              cases appended : L.appendUnits M w entry.1 x with
              | error why => rw [appended] at fold; cases fold
              | ok next =>
                  rw [appended] at fold
                  obtain ⟨units, gives, rfl⟩ := appendUnits_ok appended
                  obtain ⟨chunk, rfl, reads⟩ :=
                    streaming_reads lawful rest valid.2 (w ++ units) written fold
                  refine ⟨units ++ chunk, List.append_assoc w units chunk,
                    fun cells post ahead same => ?_⟩
                  have back := lawful.reads at_.slot.addedAt τ entry found x units w
                    (chunk ++ post) valid.1 gives
                  have here : cells = w ++ units ++ (chunk ++ post) := by
                    rw [same]; simp only [List.append_assoc]
                  refine ⟨⟨cells, w.length + units.length, ahead⟩, ?_, ?_⟩
                  · have next := readNext_ok (r := ⟨cells, w.length, ahead⟩) (read := entry.2)
                      (here ▸ back)
                    have same' := compareCarried_ok (at_ := at_)
                      (lawful.equal at_.slot.addedAt τ equal compared x valid.1)
                    simp only [streaming, compared, found]
                    rw [next]
                    show (do
                      L.compareCarried M at_ equal x x
                      Except.ok (⟨cells, w.length + units.length, ahead⟩ : L.Reading M)) = _
                    rw [same']
                    rfl
                  · have more := reads cells post ahead
                      (by rw [same]; simp only [List.append_assoc])
                    rw [List.length_append] at more
                    rw [List.length_append, ← Nat.add_assoc]
                    exact more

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
          cases found : L.written.find at₁.slot.addedAt τ₁ with
          | none =>
              rw [compared, found] at told
              cases told
          | some entry =>
              rw [compared, found] at told
              dsimp only at told ⊢
              cases read : L.readNext M r entry.2 with
              | error why =>
                  rw [read] at told
                  cases told
              | ok out =>
                  rw [read] at told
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
  | [], _ :: _, same, _, _, _ => same.elim
  | .message .. :: _, [], same, _, _, _ => same.elim
  | .told .. :: _, [], same, _, _, _ => same.elim
  | .message .. :: _, .told .. :: _, same, _, _, _ => same.elim
  | .told .. :: _, .message .. :: _, same, _, _, _ => same.elim

/-- **The transport of a layout that is read as it comes carries the prover's wire as the
verifier's**, for wires of valid values of one run, with the layout's law: what the writer
wrote from nothing opens; the reader reads each message back as the value written and accepts
each told coin; and nothing is left. -/
theorem streaming_carries (lawful : L.LayoutLawful M) (sent received : Transport.Wire M)
    (valid : ValidWire M sent) (same : SameWire sent received) :
    (L.streaming M).Carries [] sent received := by
  refine Transport.Carries.as _ ?_ (streaming_reads_same sent received same)
  intro written fold
  obtain ⟨chunk, same, reads⟩ := streaming_reads lawful sent valid [] written fold
  have whole : written = chunk := by rw [same, List.nil_append]
  refine ⟨⟨written, 0, []⟩, ⟨written, 0 + chunk.length, []⟩, rfl,
    reads written [] [] (by rw [whole, List.nil_append, List.append_nil]), ?_⟩
  show L.readOut M _ = .ok ()
  simp [readOut, whole]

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
    ∀ (wire : Transport.Wire M), ValidWire M wire → ∀ (w written : List (M.Val L.unitTy)),
      (L.compact M statement).writes w wire = .ok written →
      ∃ chunk : List (M.Val L.unitTy), written = w ++ chunk ∧
        ∀ (cells post : List (M.Val L.unitTy)) (ahead : SlotTable V M.Val),
          cells = w ++ chunk ++ post →
          L.readAhead M ⟨cells, w.length, ahead⟩
              ((heldOf L wire).map fun entry => (entry.1, entry.2.1)) =
            .ok ⟨cells, w.length + chunk.length, ahead ++ heldOf L wire⟩
  | [], _, w, written, fold => by
      cases fold
      exact ⟨[], (List.append_nil w).symm, fun cells post ahead _ => by
        simp [heldOf, readAhead]⟩
  | .message at_ τ x :: rest, valid, w, written, fold => by
      simp only [Transport.writes] at fold
      cases recovered : L.recovered.find at_.slot τ with
      | some recover =>
          have step : (L.compact M statement).write w at_ τ x = .ok w := by
            simp only [compact, recovered]
          rw [step] at fold
          obtain ⟨chunk, rfl, reads⟩ :=
            compact_readsAhead lawful statement rest valid.2 w written fold
          refine ⟨chunk, rfl, fun cells post ahead same => ?_⟩
          simp only [heldOf, recovered, Option.isSome_some, ite_true]
          exact reads cells post ahead same
      | none =>
          cases found : L.written.find at_.slot τ with
          | none =>
              have step : (L.compact M statement).write w at_ τ x = .error .undefined := by
                simp only [compact, recovered, found]
              rw [step] at fold
              cases fold
          | some entry =>
              have step : (L.compact M statement).write w at_ τ x =
                  L.appendUnits M w entry.1 x := by
                simp only [compact, recovered, found]
              rw [step] at fold
              cases appended : L.appendUnits M w entry.1 x with
              | error why => rw [appended] at fold; cases fold
              | ok next =>
                  rw [appended] at fold
                  obtain ⟨units, gives, rfl⟩ := appendUnits_ok appended
                  obtain ⟨chunk, rfl, reads⟩ :=
                    compact_readsAhead lawful statement rest valid.2 (w ++ units) written fold
                  refine ⟨units ++ chunk, List.append_assoc w units chunk,
                    fun cells post ahead same => ?_⟩
                  have back := lawful.reads at_.slot τ entry found x units w (chunk ++ post)
                    valid.1 gives
                  have here : cells = w ++ units ++ (chunk ++ post) := by
                    rw [same]; simp only [List.append_assoc]
                  have next := readNext_ok (r := ⟨cells, w.length, ahead⟩) (read := entry.2)
                    (here ▸ back)
                  have more := reads cells post (ahead ++ [(at_.slot, ⟨τ, x⟩)])
                    (by rw [same]; simp only [List.append_assoc])
                  simp only [heldOf, recovered, Option.isSome_none, Bool.false_eq_true, ite_false,
                    List.map_cons, readAhead, found]
                  rw [next]
                  rw [List.length_append] at more
                  rw [List.length_append, ← Nat.add_assoc]
                  simp only [List.append_assoc, List.singleton_append] at more
                  exact more
  | .told at_ τ x :: rest, valid, w, written, fold => by
      simp only [Transport.writes] at fold
      cases compared : L.compared.find at_.slot.addedAt τ with
      | none =>
          have step : (L.compact M statement).tell w at_ τ x = .ok w := by
            simp only [compact, compared]
          rw [step] at fold
          obtain ⟨chunk, rfl, reads⟩ :=
            compact_readsAhead lawful statement rest valid.2 w written fold
          refine ⟨chunk, rfl, fun cells post ahead same => ?_⟩
          simp only [heldOf, compared, Option.isSome_none, Bool.false_eq_true, ite_false]
          exact reads cells post ahead same
      | some equal =>
          cases found : L.written.find at_.slot.addedAt τ with
          | none =>
              have step : (L.compact M statement).tell w at_ τ x = .error .undefined := by
                simp only [compact, compared, found]
              rw [step] at fold
              cases fold
          | some entry =>
              have step : (L.compact M statement).tell w at_ τ x =
                  L.appendUnits M w entry.1 x := by
                simp only [compact, compared, found]
              rw [step] at fold
              cases appended : L.appendUnits M w entry.1 x with
              | error why => rw [appended] at fold; cases fold
              | ok next =>
                  rw [appended] at fold
                  obtain ⟨units, gives, rfl⟩ := appendUnits_ok appended
                  obtain ⟨chunk, rfl, reads⟩ :=
                    compact_readsAhead lawful statement rest valid.2 (w ++ units) written fold
                  refine ⟨units ++ chunk, List.append_assoc w units chunk,
                    fun cells post ahead same => ?_⟩
                  have back := lawful.reads at_.slot.addedAt τ entry found x units w
                    (chunk ++ post) valid.1 gives
                  have here : cells = w ++ units ++ (chunk ++ post) := by
                    rw [same]; simp only [List.append_assoc]
                  have next := readNext_ok (r := ⟨cells, w.length, ahead⟩) (read := entry.2)
                    (here ▸ back)
                  have more := reads cells post (ahead ++ [(at_.slot.addedAt, ⟨τ, x⟩)])
                    (by rw [same]; simp only [List.append_assoc])
                  simp only [heldOf, compared, Option.isSome_some, ite_true, List.map_cons,
                    readAhead, found]
                  rw [next]
                  rw [List.length_append] at more
                  rw [List.length_append, ← Nat.add_assoc]
                  simp only [List.append_assoc, List.singleton_append] at more
                  exact more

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
    ∀ (sub : Transport.Wire M), (∀ entry ∈ sub, entry ∈ wire) → ValidWire M sub →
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
            (lawful.equal at_.slot.addedAt τ equal compared x valid.1)
          simp only [compact, compared, found]
          rw [same]
          rfl

/-- **The transport of a layout that recovers a message carries a wire of valid values**, with
the layout's law, where: what the proof holds of the wire is the record's `wire`, slot by slot
in order (the order in which the proof is read whole); those slots are distinct; and each
recovered message of the wire is what its definition computes from the statement and what the
proof holds. The first is the order of a straight shape's events, the second a check of the
layout's sites, and the third the scheme's own algebra. -/
theorem compact_carries_own (lawful : L.LayoutLawful M)
    (statement : List ((τ : V.Ty) × M.Val τ))
    (wire : Transport.Wire M) (valid : ValidWire M wire)
    (ordered : ((heldOf L wire).map fun entry => (entry.1, entry.2.1)) = L.wire)
    (distinct : (L.wire.map (·.1)).Nodup)
    (recovers : ∀ (r : L.Reading M), r.ahead = heldOf L wire →
      ∀ (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ) recover,
        Transport.Entry.message at_ τ x ∈ wire → L.recovered.find at_.slot τ = some recover →
          L.recoverMessage M statement r recover = .ok x) :
    (L.compact M statement).Carries [] wire wire := by
  intro written fold
  obtain ⟨chunk, same, ahead⟩ := compact_readsAhead lawful statement wire valid [] written fold
  have whole : written = chunk := by rw [same, List.nil_append]
  have read : L.readAhead M ⟨written, 0, []⟩
      ((heldOf L wire).map fun entry => (entry.1, entry.2.1)) =
        .ok ⟨written, 0 + chunk.length, [] ++ heldOf L wire⟩ :=
    ahead written [] [] (by rw [whole, List.nil_append, List.append_nil])
  rw [ordered] at read
  have slots : ((heldOf L wire).map (·.1)).Nodup := by
    have mapped : (heldOf L wire).map (·.1) = L.wire.map (·.1) := by
      rw [← ordered, List.map_map]; rfl
    rw [mapped]; exact distinct
  refine ⟨⟨written, 0 + chunk.length, [] ++ heldOf L wire⟩,
    ⟨written, 0 + chunk.length, [] ++ heldOf L wire⟩, ?_, ?_, rfl⟩
  · show (do
      let r ← L.readAhead M ⟨written, 0, []⟩ L.wire
      L.readOut M r
      Except.ok r) = _
    rw [read]
    have out : L.readOut M ⟨written, 0 + chunk.length, [] ++ heldOf L wire⟩ = .ok () := by
      simp [readOut, whole]
    show (do
      L.readOut M ⟨written, 0 + chunk.length, [] ++ heldOf L wire⟩
      Except.ok (⟨written, 0 + chunk.length, [] ++ heldOf L wire⟩ : L.Reading M)) = _
    rw [out]
    rfl
  · exact compact_reads lawful statement _ (List.nil_append _) slots
      (recovers _ (List.nil_append _)) wire (fun _ inside => inside) valid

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
    (sent received : Transport.Wire M) (valid : ValidWire M sent)
    (same : SameWire sent received)
    (ordered : ((heldOf L sent).map fun entry => (entry.1, entry.2.1)) = L.wire)
    (distinct : (L.wire.map (·.1)).Nodup)
    (recovers : ∀ (r : L.Reading M), r.ahead = heldOf L sent →
      ∀ (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ) recover,
        Transport.Entry.message at_ τ x ∈ sent → L.recovered.find at_.slot τ = some recover →
          L.recoverMessage M statement r recover = .ok x) :
    (L.compact M statement).Carries [] sent received :=
  Transport.Carries.as _
    (compact_carries_own lawful statement sent valid ordered distinct recovers)
    (compact_reads_same statement sent received same)

end

end Lines

end Zkc.Core
