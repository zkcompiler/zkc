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
line stops with beside a function's stop is `undefined`, a refusal of a value that does not
cross, or `exhausted` where a coin's draws ran out.

The prover's meaning meets `Program.AbortsInside` at the retried site where the entry's shape
reaches the retried attempt at most once on a path (`Lines.prover_abortsInside`, by
`roleMeaning_abortsInside`): the record's checks give that the prover alone owns the attempt,
that every guard of the reason `abort` is inside it and that no function has such a guard, and
`Shape.atMostOnce` is a decision on the shape that the resolution does not make, since a
scheme whose retried attempt is in a loop has lines. For such a scheme no statement here
reaches the retried prover.

The runs that the hypotheses speak of are the prover's alone. That they are the prover's parts
of runs of the protocol at the number is in `Scheme/LinesComplete.lean`, where completeness on
a run reaches the retried prover through `Lines.provesOwn_returns`.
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

/-- A leaf over the program's functions refuses with no abort. -/
theorem leaf_calm {unitTy τ : V.Ty}
    (leaf : LeafRef V L.admitted.program.headers.fns unitTy τ) :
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
        (.cons (units : List (M.Val unitTy)) .nil)) with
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

/-- The leaves of a table over the program's functions refuse with no abort. -/
theorem leaves_calm {unitTy : V.Ty}
    (table : LeafTable V L.admitted.program.headers.fns unitTy) (types : List V.Ty) :
    (table.leaves M (L.fnTable M)).Refuse LayoutRefusal.Calm types := by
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
    True.intro True.intro τ (L.leaves_calm M L.leaves _)

/-- And the format of a type under the suite's unit layout. -/
theorem Derived.format_calm (d : L.DerivedPart) (τ : V.Ty) :
    (d.format M L τ).Refuses LayoutRefusal.Calm :=
  Format.compose_refuses (unfit := LayoutRefusal.unfit) (refuse := LayoutRefusal.unread)
    (ok := LayoutRefusal.Calm)
    True.intro True.intro τ (L.leaves_calm M d.units _)

/-- The units of a label stop with no abort, where the given stop is none. -/
theorem Derived.labelUnits_noAbort (d : L.DerivedPart)
    {refused : Stop} (calm : refused.isAbort = false) {label : List Nat}
    {bytes : ∀ b, b ∈ label → b < 256} {why : Stop}
    (failed : d.labelUnits M L refused label bytes = .error why) : why.isAbort = false := by
  unfold Derived.labelUnits at failed
  cases wrote : (d.format M L bytesTy).write (labelValue M label bytes) with
  | ok units => rw [wrote] at failed; cases failed
  | error refusal =>
      rw [wrote] at failed
      cases failed
      exact ((d.format_calm M L bytesTy).1 _ refusal wrote).stop calm calm

/-- The units of a value under a label stop with no abort, where the given stop is none. -/
theorem Derived.unitsUnder_noAbort (d : L.DerivedPart)
    {refused : Stop} (calm : refused.isAbort = false) {label : List Nat}
    {bytes : ∀ b, b ∈ label → b < 256} {τ : V.Ty} {x : M.Val τ} {why : Stop}
    (failed : d.unitsUnder M L refused label bytes x = .error why) : why.isAbort = false := by
  unfold Derived.unitsUnder at failed
  cases first : d.labelUnits M L refused label bytes with
  | error stop =>
      rw [first] at failed
      cases failed
      exact d.labelUnits_noAbort M L calm first
  | ok units =>
      rw [first] at failed
      dsimp only at failed
      cases wrote : (d.format M L τ).write x with
      | ok rest => rw [wrote] at failed; cases failed
      | error refusal =>
          rw [wrote] at failed
          cases failed
          exact ((d.format_calm M L τ).1 _ refusal wrote).stop calm calm

/-- The suite's `absorb` does not abort. -/
theorem Derived.takeUnits_noAbort (d : L.DerivedPart)
    {s : M.Val d.stateTy} {units : List (M.Val d.unitTy)} {why : Stop}
    (failed : d.takeUnits M L s units = .error why) : why.isAbort = false := by
  unfold Derived.takeUnits at failed
  cases result : Local.result (d.absorb.eval M (L.fnTable M)
      (.cons s (.cons (units : List (M.Val d.unitTy)) .nil))) with
  | error stop =>
      rw [result] at failed
      cases failed
      exact Local.result_stop (d.absorb.eval_stops (L.fnTable_noAbort M) _) result
  | ok out =>
      obtain ⟨next, rfl⟩ := HList.one out
      rw [result] at failed
      cases failed

/-- The suite's `squeeze` does not abort. -/
theorem Derived.squeezeAt_noAbort (d : L.DerivedPart)
    {s : M.Val d.stateTy} {count : Nat} {why : Stop}
    (failed : d.squeezeAt M L s count = .error why) : why.isAbort = false := by
  unfold Derived.squeezeAt at failed
  cases found : d.squeezes.find count with
  | none => rw [found] at failed; cases failed; rfl
  | some squeeze =>
      rw [found] at failed
      dsimp only at failed
      cases result : Local.result (squeeze.eval M (L.fnTable M) (.cons s .nil)) with
      | error stop =>
          rw [result] at failed
          cases failed
          exact Local.result_stop (squeeze.eval_stops (L.fnTable_noAbort M) _) result
      | ok out =>
          obtain ⟨⟨next, units, ⟨⟩⟩, rfl⟩ := HList.one out
          rw [result] at failed
          cases failed

/-- A decoder over the program's functions does not abort. -/
theorem decodeAt_noAbort {unitTy τ : V.Ty}
    (decoder : Decoder V L.admitted.program.headers.fns unitTy τ)
    (units : List (M.Val unitTy)) (why : Stop)
    (failed : decoder.decodeAt M (L.fnTable M) units = .error why) : why.isAbort = false := by
  unfold Decoder.decodeAt at failed
  cases result : Local.result (decoder.decode.eval M (L.fnTable M)
      (.cons (units : List (M.Val unitTy)) .nil)) with
  | error stop =>
      rw [result] at failed
      cases failed
      exact Local.result_stop (decoder.decode.eval_stops (L.fnTable_noAbort M) _) result
  | ok out =>
      obtain ⟨found, rfl⟩ := HList.one out
      rw [result] at failed
      cases found <;> cases failed

/-- **The telling line of a derived scheme does not abort**, where its coins are derived: what
it computes stops as the suite's members do, with a refusal, `undefined` or `exhausted`. -/
theorem Derived.telling_noAbort (d : L.DerivedPart) :
    (d.telling M L).StopsOnly fun why => why.isAbort = false where
  units := fun _ _ _ _ failed => d.unitsUnder_noAbort M L rfl failed
  take := fun _ _ _ failed => d.takeUnits_noAbort M L failed
  label := fun _ _ failed => d.labelUnits_noAbort M L rfl failed
  decoders := fun decoder units why failed => L.decodeAt_noAbort M decoder units why failed
  squeezes := fun squeeze source s count why failed => by
    have same : d.squeezeAt M L = squeeze := Telling.Source.squeezed.inj source
    rw [← same] at failed
    exact d.squeezeAt_noAbort M L failed
  undefined := rfl
  exhausted := fun _ _ => rfl

/-- **And where they are asked.** -/
theorem Derived.asking_noAbort (d : L.DerivedPart)
    (service : Key) : (d.asking M L service).StopsOnly fun why => why.isAbort = false where
  units := fun _ _ _ _ failed => d.unitsUnder_noAbort M L rfl failed
  take := fun _ _ _ failed => nomatch failed
  label := fun _ _ failed => d.labelUnits_noAbort M L rfl failed
  decoders := fun decoder units why failed => L.decodeAt_noAbort M decoder units why failed
  squeezes := fun _ source => nomatch source
  undefined := rfl
  exhausted := fun _ _ => rfl

/-- The units of each item stop as the units of one do. -/
theorem unitsOfEach_stops {α U : Type} {one : Nat → α → Except Stop (List U)}
    {outside : Stop → Prop} (quiet : ∀ i item why, one i item = .error why → outside why) :
    ∀ (items : List α) (i : Nat) (why : Stop),
      unitsOfEach one i items = .error why → outside why
  | [], _, _, failed => by
      unfold unitsOfEach at failed
      cases failed
  | item :: rest, i, why, failed => by
      unfold unitsOfEach at failed
      cases first : one i item with
      | error stop =>
          rw [first] at failed
          cases failed
          exact quiet _ _ _ first
      | ok units =>
          rw [first] at failed
          dsimp only at failed
          cases more : unitsOfEach one (i + 1) rest with
          | error stop =>
              rw [more] at failed
              cases failed
              exact unitsOfEach_stops quiet rest (i + 1) _ more
          | ok others => rw [more] at failed; cases failed

/-- The units of the statement stop with no abort. -/
theorem Derived.statementUnits_noAbort (d : L.DerivedPart)
    (statement : List ((τ : V.Ty) × M.Val τ)) (why : Stop)
    (failed : d.statementUnits M L statement = .error why) : why.isAbort = false :=
  unitsOfEach_stops (fun _ _ _ refused => d.unitsUnder_noAbort M L rfl refused) statement 0 why
    failed

/-- A state after each list of units stops as the taking does. -/
theorem takeEach_stops {σ U : Type} {take : σ → List U → Except Stop σ} {outside : Stop → Prop}
    (quiet : ∀ s units why, take s units = .error why → outside why) :
    ∀ (all : List (List U)) (s : σ) (why : Stop),
      takeEach take s all = .error why → outside why
  | [], _, _, failed => by
      unfold takeEach at failed
      cases failed
  | units :: rest, s, why, failed => by
      unfold takeEach at failed
      cases taken : take s units with
      | error stop =>
          rw [taken] at failed
          cases failed
          exact quiet _ _ _ taken
      | ok next =>
          rw [taken] at failed
          exact takeEach_stops quiet rest next why failed

/-- **The start of a derived scheme's telling line does not abort.** -/
theorem Derived.first_noAbort (d : L.DerivedPart)
    (statement : List ((τ : V.Ty) × M.Val τ)) {why : Stop}
    (failed : d.first M L statement = .error why) : why.isAbort = false := by
  unfold Derived.first at failed
  cases made : d.statementUnits M L statement with
  | error stop =>
      rw [made] at failed
      cases failed
      exact d.statementUnits_noAbort M L statement _ made
  | ok inputs =>
      rw [made] at failed
      dsimp only at failed
      cases started : Local.result (d.start.eval M (L.fnTable M)
          (.cons (labelValue M d.session d.sessionBytes) .nil)) with
      | error stop =>
          rw [started] at failed
          cases failed
          exact Local.result_stop (d.start.eval_stops (L.fnTable_noAbort M) _) started
      | ok out =>
          obtain ⟨s, rfl⟩ := HList.one out
          rw [started] at failed
          exact takeEach_stops (fun _ _ _ taken => d.takeUnits_noAbort M L taken) inputs s why
            failed

/-- **And the transcript before the run, where the coins are asked.** -/
theorem Derived.firstAsked_noAbort (d : L.DerivedPart)
    (statement : List ((τ : V.Ty) × M.Val τ)) {why : Stop}
    (failed : d.firstAsked M L statement = .error why) : why.isAbort = false := by
  unfold Derived.firstAsked at failed
  cases made : d.statementUnits M L statement with
  | error stop =>
      rw [made] at failed
      cases failed
      exact d.statementUnits_noAbort M L statement _ made
  | ok inputs => rw [made] at failed; cases failed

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
          exact Telling.onProver_through _ _ _ _
      | asked service =>
          intro l mem
          obtain rfl := List.mem_singleton.mp mem
          exact Telling.onProver_through _ _ _ _

/-- **And none of them aborts**, in either world, by the record's check of the functions. -/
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
          exact Telling.proverLine_stops _ _ _ _ (d.telling_noAbort M L)
            fun why failed => d.first_noAbort M L _ failed
      | asked service =>
          intro l mem
          obtain rfl := List.mem_singleton.mp mem
          exact Telling.proverLine_stops _ _ _ _ (d.asking_noAbort M L service)
            fun why failed => d.firstAsked_noAbort M L _ failed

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
