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

/-- **The transport of a layout that is read as it comes carries every wire of valid values**,
with the layout's law: what the writer wrote from nothing opens; the reader reads each message
back as the value written and accepts each told coin; and nothing is left. -/
theorem streaming_carries (lawful : L.LayoutLawful M) (wire : Transport.Wire M)
    (valid : ValidWire M wire) : (L.streaming M).Carries [] wire := by
  intro written fold
  obtain ⟨chunk, same, reads⟩ := streaming_reads lawful wire valid [] written fold
  have whole : written = chunk := by rw [same, List.nil_append]
  refine ⟨⟨written, 0, []⟩, ⟨written, 0 + chunk.length, []⟩, rfl,
    reads written [] [] (by rw [whole, List.nil_append, List.append_nil]), ?_⟩
  show L.readOut M _ = .ok ()
  simp [readOut, whole]

end

end Lines

end Zkc.Core
