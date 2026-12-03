module

public import Zkc.Core.Scheme.Lines
public import Zkc.Core.Scheme.Line.AboveRetry
import Zkc.Core.Scheme.FunctionStops
import Zkc.Core.Scheme.AbortsInside

@[expose] public section

/-!
A scheme's lines above its retry.

The prover of a scheme with a retry is the retry around its meaning under the lines and the
transport's writer (`Lines.provesUnder`). The lines and the writer are channels; the retry is a
function on the process under them. This module reaches the retried prover from the prover's
own meaning at each number of its attempt, under the same lines and writer
(`Lines.provesAt`): where the earlier attempts stop there with the reason `abort` and the
attempt `k` returns, the retried prover returns the same (`Lines.provesUnder_returns`). It is
`Program.retry_returns_at` on the process under the channels, with the two properties of each
channel (`Scheme/Line/AboveRetry.lean`).

The hypotheses are on the lines given, and on the prover's meaning: its attempt at the retried
site begins once and every abort is the body's (`Program.AbortsInside`). For a scheme's own
lines in either world, and its transport of either layout, the two properties hold
(`Lines.proverLines_through`, `Lines.proverLines_noAbort`, `Lines.transport_writes`), so the
statement for a scheme's own lines asks them of nothing (`Lines.provesOwn_returns`). That no
line aborts is from the record: the resolution checked that no function of the program has a
guard of the reason `abort` (`Lines.fnTable_noAbort`, by `Defs.fnTable_noAbort`), and what a
line stops with beside a function's stop is `undefined`.

The prover's meaning meets `Program.AbortsInside` at the retried site where the entry's shape
reaches the retried attempt at most once on a path (`Lines.prover_abortsInside`, by
`roleMeaning_abortsInside`): the record's checks give that the prover alone owns the attempt,
that every guard of the reason `abort` is inside it and that no function has such a guard, and
`Shape.atMostOnce` is a decision on the shape that the resolution does not make, since a
scheme whose retried attempt is in a loop has lines. For such a scheme no statement here
reaches the retried prover.

Not here: the runs that the hypotheses speak of are the prover's alone; that they are the
parts of runs of the protocol at the number is the statement of completeness with a retry.
-/

namespace Zkc.Core


section
variable {V : Vocabulary}

/-- What a scheme with a proof was checked for includes that no function of its program has a
guard of the reason `abort`. -/
theorem runsAndBinds_functions {program : Typed V} {entry : ProtocolHeader V}
    {declaration : Declaration} {prover verifier : Role} {bound : Bool}
    (passed : runsAndBinds program entry declaration prover verifier bound = none) :
    program.defs.fnsNoAbort = true := by
  cases fns : program.defs.fnsNoAbort with
  | true => rfl
  | false =>
      unfold runsAndBinds at passed
      rw [fns] at passed
      split at passed
      · cases passed
      · split at passed <;> cases passed

variable (M : Model V)

namespace Lines

variable (L : Lines V)

/-! ## No line of a scheme aborts -/

/-- **No function of a scheme's program stops with the reason `abort`**: the record holds that
none has a guard of that reason. -/
theorem fnTable_noAbort :
    ∀ hdr (c : Member L.admitted.program.headers.fns hdr) args,
      (L.fnTable M hdr c args).Stops fun why => why.isAbort = false :=
  Defs.fnTable_noAbort M L.admitted.program.defs (runsAndBinds_functions L.closed)

/-- An absorption under a label does not abort. -/
theorem Derived.absorbUnder_noAbort (d : Lines.Derived V L.admitted.program.headers.fns)
    {s : M.Val d.stateTy} {label : List Nat} {bytes : ∀ b, b ∈ label → b < 256} {τ : V.Ty}
    {encode : TypedFnRef V L.admitted.program.headers.fns [τ] [.seq d.unitTy none]}
    {x : M.Val τ} {why : Stop}
    (failed : d.absorbUnder M L s label bytes encode x = .error why) : why.isAbort = false := by
  unfold Derived.absorbUnder at failed
  cases first : Local.result (encode.eval M (L.fnTable M) (.cons x .nil)) with
  | error stop =>
      rw [first] at failed
      cases failed
      exact Local.result_stop (encode.eval_stops (L.fnTable_noAbort M) _) first
  | ok out =>
      obtain ⟨units, rfl⟩ := HList.one out
      rw [first] at failed
      cases second : Local.result (d.absorb.eval M (L.fnTable M)
          (.cons s (.cons (labelValue M label bytes) (.cons units .nil)))) with
      | error stop =>
          simp only [bind, Except.bind, second] at failed
          cases failed
          exact Local.result_stop (d.absorb.eval_stops (L.fnTable_noAbort M) _) second
      | ok out =>
          obtain ⟨next, rfl⟩ := HList.one out
          simp only [bind, Except.bind, second] at failed
          cases failed

/-- **The telling line of a derived scheme does not abort**: an absorption and a derivation
stop as the suite's members do, or `undefined`. -/
theorem Derived.telling_noAbort (d : Lines.Derived V L.admitted.program.headers.fns) :
    (d.telling M L).StopsOnly fun why => why.isAbort = false := by
  refine ⟨fun s slot τ x why failed => ?_, fun derive step s slot law τ why failed => ?_⟩
  · change (match d.absorbed.find slot τ with
      | some found => d.absorbUnder M L s (msgLabel slot.site) (msgLabel_bytes slot.site)
          found.2 x
      | none => .error .undefined) = .error why at failed
    split at failed
    · exact d.absorbUnder_noAbort M L failed
    · cases failed; rfl
  · cases step
    dsimp only at failed
    split at failed
    · next found _ =>
        split at failed
        · cases result : Local.result (found.2.eval M (L.fnTable M)
              (.cons s (.cons (labelValue M (drawLabel slot.site) (drawLabel_bytes slot.site))
                .nil))) with
          | error stop =>
              simp only [bind, Except.bind, result] at failed
              cases failed
              exact Local.result_stop (found.2.eval_stops (L.fnTable_noAbort M) _) result
          | ok out =>
              obtain ⟨v, next, rfl⟩ := HList.two out
              simp only [bind, Except.bind, result] at failed
              cases failed
        · cases failed; rfl
    · cases failed; rfl

/-- The statement absorbed does not abort. -/
theorem Derived.first_go_noAbort (d : Lines.Derived V L.admitted.program.headers.fns) :
    ∀ (encoders : List ((τ : V.Ty) ×
        TypedFnRef V L.admitted.program.headers.fns [τ] [.seq d.unitTy none]))
      (statement : List ((τ : V.Ty) × M.Val τ)) (s : M.Val d.stateTy) (i : Nat) (why : Stop),
      Derived.first.go M L d s i encoders statement = .error why → why.isAbort = false
  | [], [], _, _, _, failed => nomatch failed
  | [], _ :: _, _, _, _, failed => by cases failed; rfl
  | _ :: _, [], _, _, _, failed => by cases failed; rfl
  | ⟨σ, encode⟩ :: encoders, ⟨τ, x⟩ :: rest, s, i, why, failed => by
      unfold Derived.first.go at failed
      split at failed
      · next same =>
          cases absorbed : d.absorbUnder M L s (stmtLabel i) (stmtLabel_bytes i)
              (same ▸ encode) x with
          | error stop =>
              simp only [bind, Except.bind, absorbed] at failed
              cases failed
              exact d.absorbUnder_noAbort M L absorbed
          | ok next =>
              simp only [bind, Except.bind, absorbed] at failed
              exact Derived.first_go_noAbort d encoders rest next (i + 1) why failed
      · cases failed; rfl

/-- **The start of a derived scheme's telling line does not abort.** -/
theorem Derived.first_noAbort (d : Lines.Derived V L.admitted.program.headers.fns)
    (statement : List ((τ : V.Ty) × M.Val τ)) {why : Stop}
    (failed : d.first M L statement = .error why) : why.isAbort = false := by
  unfold Derived.first at failed
  cases started : Local.result (d.start.eval M (L.fnTable M)
      (.cons (labelValue M d.session d.sessionBytes) .nil)) with
  | error stop =>
      simp only [bind, Except.bind, started] at failed
      cases failed
      exact Local.result_stop (d.start.eval_stops (L.fnTable_noAbort M) _) started
  | ok out =>
      obtain ⟨s, rfl⟩ := HList.one out
      simp only [bind, Except.bind, started] at failed
      exact d.first_go_noAbort M L _ _ s 0 why failed

/-- A leaf of the record refuses with no abort: its functions are the program's. -/
theorem leaf_calm {τ : V.Ty} (leaf : LeafRef V L.admitted.program.headers.fns L.unitTy τ) :
    (leaf.format M (L.fnTable M)).Refuses LayoutRefusal.Calm := by
  constructor
  · intro x why failed
    simp only [LeafRef.format] at failed
    cases result : Local.result (leaf.write.eval M (L.fnTable M) (.cons x .nil)) with
    | error stop =>
        rw [result] at failed
        cases failed
        exact Local.result_stop (leaf.write.eval_stops (L.fnTable_noAbort M) _) result
    | ok out =>
        obtain ⟨units, rfl⟩ := HList.one out
        rw [result] at failed
        cases failed
  · intro units why failed
    simp only [LeafRef.format] at failed
    cases result : Local.result (leaf.read.eval M (L.fnTable M)
        (.cons (units : List (M.Val L.unitTy)) .nil)) with
    | error stop =>
        rw [result] at failed
        cases failed
        exact Local.result_stop (leaf.read.eval_stops (L.fnTable_noAbort M) _) result
    | ok out =>
        obtain ⟨read, rfl⟩ := HList.one out
        rw [result] at failed
        cases read with
        | inl some_ =>
            obtain ⟨x, count, ⟨⟩⟩ := some_
            change (if count ≤ units.length then Except.ok (x, units.drop count)
              else Except.error LayoutRefusal.unread) = Except.error why at failed
            by_cases fits : count ≤ units.length
            · rw [ite_eq_left fits] at failed
              cases failed
            · rw [ite_eq_right fits] at failed
              cases failed
              trivial
        | inr none_ => cases failed; trivial

/-- The record's leaves refuse with no abort. -/
theorem leaves_calm (types : List V.Ty) :
    (L.leaves.leaves M (L.fnTable M)).Refuse LayoutRefusal.Calm types := by
  refine .of_all (fun bound => ?_) (fun key => ?_) types
  · simp only [LeafTable.leaves]
    split
    · exact L.leaf_calm M _
    · exact ⟨fun _ _ failed => by cases failed; rfl, fun _ _ failed => by cases failed; rfl⟩
  · simp only [LeafTable.leaves]
    split
    · exact L.leaf_calm M _
    · exact ⟨fun _ _ failed => by cases failed; rfl, fun _ _ failed => by cases failed; rfl⟩

/-- **The format of a type under a scheme's layout refuses with no abort.** -/
theorem format_calm (τ : V.Ty) : (L.format M τ).Refuses LayoutRefusal.Calm :=
  Format.compose_refuses (unfit := LayoutRefusal.unfit) (refuse := LayoutRefusal.unread)
    (ok := LayoutRefusal.Calm)
    True.intro True.intro τ (L.leaves_calm M _)

/-- What the transport appends for a value does not abort. -/
theorem appendUnits_noAbort {w : List (M.Val L.unitTy)} {at_ : Occurrence} {τ : V.Ty}
    {x : M.Val τ} {why : Stop} (failed : L.appendUnits M w at_ x = .error why) :
    why.isAbort = false := by
  unfold appendUnits at failed
  cases wrote : (L.format M τ).write x with
  | error refusal =>
      rw [wrote] at failed
      cases failed
      exact ((L.format_calm M τ).1 x refusal wrote).stop rfl rfl
  | ok units => rw [wrote] at failed; cases failed

/-- **What a scheme's transport does for the prover does not abort**, under either layout: a
write and a told value stop as the format's writer does, or `undefined`. -/
theorem transport_writes (statement : List ((τ : V.Ty) × M.Val τ)) :
    (L.transport M statement).WritesOnly fun why => why.isAbort = false := by
  unfold transport
  split
  · refine ⟨fun w at_ τ x why failed => ?_, fun w at_ τ x why failed => ?_⟩
    · change (if (at_.slot, τ) ∈ L.written then L.appendUnits M w at_ x
        else .error .undefined) = .error why at failed
      split at failed
      · exact L.appendUnits_noAbort M failed
      · cases failed; rfl
    · change (match L.compared.find at_.slot.addedAt τ with
        | some _ =>
            if (at_.slot.addedAt, τ) ∈ L.written then L.appendUnits M w at_ x
            else .error .undefined
        | none => .ok w) = .error why at failed
      split at failed
      · split at failed
        · exact L.appendUnits_noAbort M failed
        · cases failed; rfl
      · cases failed
  · refine ⟨fun w at_ τ x why failed => ?_, fun w at_ τ x why failed => ?_⟩
    · change (match L.recovered.find at_.slot τ with
        | some _ => Except.ok w
        | none =>
            if (at_.slot, τ) ∈ L.written then L.appendUnits M w at_ x
            else .error .undefined) = .error why at failed
      split at failed
      · cases failed
      · split at failed
        · exact L.appendUnits_noAbort M failed
        · cases failed; rfl
    · change (match L.compared.find at_.slot.addedAt τ with
        | some _ =>
            if (at_.slot.addedAt, τ) ∈ L.written then L.appendUnits M w at_ x
            else .error .undefined
        | none => .ok w) = .error why at failed
      split at failed
      · split at failed
        · exact L.appendUnits_noAbort M failed
        · cases failed; rfl
      · cases failed

/-! ## A scheme's own lines -/

/-- **The prover's sides of a scheme's own lines let attempts through**, in either world. -/
theorem proverLines_through (world : Challenge) (ins : HList (RV M L.prover) L.entry.ins) :
    ∀ l ∈ L.proverLines M world ins, l.channel.LetsAttemptsThrough := by
  unfold proverLines
  cases L.derived with
  | none => intro l mem; cases mem
  | some d =>
      cases world with
      | derived =>
          intro l mem
          obtain rfl := List.mem_singleton.mp mem
          exact Telling.onProver_through _ _ _
      | asked service =>
          intro l mem
          obtain rfl := List.mem_singleton.mp mem
          exact Telling.onProver_through _ _ _

/-- **And none of them aborts**: the derived line by the record's check of the functions, the
asked line because it computes nothing. -/
theorem proverLines_noAbort (world : Challenge) (ins : HList (RV M L.prover) L.entry.ins) :
    ∀ l ∈ L.proverLines M world ins, l.StopsOnly fun why => why.isAbort = false := by
  unfold proverLines
  cases L.derived with
  | none => intro l mem; cases mem
  | some d =>
      cases world with
      | derived =>
          intro l mem
          obtain rfl := List.mem_singleton.mp mem
          exact Telling.proverLine_stops _ _ _ (d.telling_noAbort M L)
            fun why failed => d.first_noAbort M L _ failed
      | asked service =>
          intro l mem
          obtain rfl := List.mem_singleton.mp mem
          exact Telling.proverLine_stops _ _ _
            ⟨fun _ _ _ _ _ failed => (nomatch failed), fun _ step => (nomatch step)⟩
            fun _ failed => nomatch failed

/-! ## The retried prover, from its attempts under the lines -/

/-- **The prover's attempt at a number, under a list of lines and the writer**: its meaning at
the numbering that gives the attempt at `site` the number `j`, under the lines, under the
transport's writer. No retry is in it. -/
def provesAt (ins : HList (RV M L.prover) L.entry.ins) (lines : List (RoleLine M)) (site : Site)
    (j : Nat) : Program M (HList (RV M L.prover) L.entry.outs × List (M.Val L.unitTy)) :=
  ((L.transport M (statementValues M L.prover L.prover L.verifier ins)).writer L.verifier).run
    (underRoles lines (Program.atAttempts M site (fun _ => j)
      (roleMeaning M L.admitted.program L.callee L.prover [] ins))) []

/-- **The prover of a scheme with a retry returns where its attempts under the lines do.** For
lines that let attempts through and do not abort, and a prover whose attempt at the retried
site begins once with every abort the body's: if alone against a source the prover's attempts
at the numbers `0 … k − 1`, under the lines and the writer, stop with the reason `abort`, and
the attempt at `k` returns, with `k` below the bound, then the prover of the scheme under the
lines, with its retry, returns the same. -/
theorem provesUnder_returns (ins : HList (RV M L.prover) L.entry.ins)
    (lines : List (RoleLine M)) (through : ∀ l ∈ lines, l.channel.LetsAttemptsThrough)
    (quiet : ∀ l ∈ lines, l.StopsOnly fun why => why.isAbort = false)
    {bound : Nat} {site : Site} (declared : L.declaration.retry = some (bound, site))
    (once : Program.AbortsInside M site
      (roleMeaning M L.admitted.program L.callee L.prover [] ins))
    {source : Source M} {k : Nat} (within : k < bound)
    {b : HList (RV M L.prover) L.entry.outs × List (M.Val L.unitTy)}
    (aborts : ∀ j, j < k → ∃ record why,
      Alone M source L.prover (L.provesAt M ins lines site j) record (.stopped why) ∧
        why.isAbort = true)
    (returns : ∃ record,
      Alone M source L.prover (L.provesAt M ins lines site k) record (.returned b)) :
    ∃ record, Alone M source L.prover (L.provesUnder M ins lines) record (.returned b) := by
  have writer :=
    Transport.writer_through (L.transport M (statementValues M L.prover L.prover L.verifier ins))
      L.verifier
  have at_ : ∀ j, Program.atAttempts M site (fun _ => j)
      (((L.transport M (statementValues M L.prover L.prover L.verifier ins)).writer
        L.verifier).run
        (underRoles lines (roleMeaning M L.admitted.program L.callee L.prover [] ins)) []) =
      L.provesAt M ins lines site j := fun j => by
    rw [writer.atAttempts, underRoles_atAttempts site _ lines through]
    rfl
  obtain ⟨record, alone⟩ := Program.retry_returns_at site within
    (Program.Phased.under writer
      (Transport.writer_stops _ _ (L.transport_writes M _)) site _ []
      (underRoles_beginsOnce site lines through quiet once))
    (fun j below => by rw [at_ j]; exact aborts j below) (by rw [at_ k]; exact returns)
  have retried : L.provesUnder M ins lines =
      Program.plain M (Program.retry M site bound
        (((L.transport M (statementValues M L.prover L.prover L.verifier ins)).writer
          L.verifier).run
          (underRoles lines (roleMeaning M L.admitted.program L.callee L.prover [] ins))
          [])) := by
    unfold provesUnder retried
    rw [declared]
  rw [retried]
  exact Alone.plain alone

/-- **The prover's meaning begins the retried attempt once, with every abort inside its
body**, where the entry's shape reaches that attempt at most once on a path. The record gives
the rest: the prover alone owns the attempt and every guard of the reason `abort` is inside it
(`Lines.inScope`), and no function of the program has such a guard (`Lines.closed`). -/
theorem prover_abortsInside (ins : HList (RV M L.prover) L.entry.ins)
    {bound : Nat} {site : Site} (declared : L.declaration.retry = some (bound, site))
    (once : L.entry.shape.atMostOnce site [] = true) :
    Program.AbortsInside M site (roleMeaning M L.admitted.program L.callee L.prover [] ins) := by
  obtain ⟨_, _, owns, inside⟩ := checkNonInteractiveScope_retry L.inScope declared
  exact roleMeaning_abortsInside L.admitted.program L.callee L.prover ins site
    (runsAndBinds_functions L.closed) once owns inside

/-- **For a scheme's own lines, in either world**: the two properties of the lines hold, and
the prover's meaning begins the retried attempt once with every abort inside its body where
the shape reaches that attempt at most once on a path, so the prover under the lines with its
retry returns where its attempts under them do. -/
theorem provesOwn_returns (world : Challenge) (ins : HList (RV M L.prover) L.entry.ins)
    {bound : Nat} {site : Site} (declared : L.declaration.retry = some (bound, site))
    (once : L.entry.shape.atMostOnce site [] = true)
    {source : Source M} {k : Nat} (within : k < bound)
    {b : HList (RV M L.prover) L.entry.outs × List (M.Val L.unitTy)}
    (aborts : ∀ j, j < k → ∃ record why,
      Alone M source L.prover (L.provesAt M ins (L.proverLines M world ins) site j) record
        (.stopped why) ∧ why.isAbort = true)
    (returns : ∃ record,
      Alone M source L.prover (L.provesAt M ins (L.proverLines M world ins) site k) record
        (.returned b)) :
    ∃ record,
      Alone M source L.prover (L.provesUnder M ins (L.proverLines M world ins)) record
        (.returned b) :=
  L.provesUnder_returns M ins _ (L.proverLines_through M world ins)
    (L.proverLines_noAbort M world ins) declared (L.prover_abortsInside M ins declared once)
    within aborts returns

end Lines

end

end Zkc.Core
