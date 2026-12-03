module

public import Zkc.Core.Projection.AtAttempt
public import Zkc.Core.World.Restricted
public import Zkc.Core.Process.Follows

@[expose] public section

/-!
The retry of an attempt, as a function on a role's process, and the resolution of the marks
that no retry takes.

`Program.plain` answers every mark of an attempt as the protocol as written does, a beginning
with `0`, and asks none (`Program.plain_asks_no_mark`): a role of a scheme under its lines
(`Lines.provesUnder`, `Lines.verifiesUnder`) is under it, so the marks of an attempt that its
retry does not take do not reach the world.

`Program.retry site bound` runs the body of every attempt at `site` again, at the numbers
`0, 1, …`, while it stops inside the body with the reason `abort` and attempts are left; when
none is left it stops with `exhausted` at the attempt. Inside a body the effects are answered
by the clause of the numbering at that number (`Numbering.onRole`): the owner's private coins
under the frame of the number, the end at the site closing the body. So the retry and the
process at a numbering have one rule for a body. After the end of a body the rest runs once,
under the retry.

`Program.firstAttemptAt site bound k` is the process with its first attempt at the site taken at
the number `k`: stops inside that body are marked `true`, and the rest runs under the retry.
`Program.retry_returns`: for a role alone against a source, if the attempts `0 … k − 1` stop
inside the body with `abort` and the attempt `k` returns, with `k` below the bound, then the
retry returns the same. It is about one process, and names no channel and no protocol.

Where nothing begins the attempt again after the first body, the attempt at `k`, its marks of
stops dropped, is the process at the numbering that gives every beginning the number `k`
(`Program.firstAttemptAt_eq_atAttempts`). So the attempt that returns is the process that the
statement at a numbering of `Projection/AtAttempt.lean` is about. The earlier attempts are not
reached by that step: the theorem asks that they stop inside the body, and the process at a
numbering does not say where a stop is (an `abort` after the end of the body is not retried).
For a process that begins the attempt again after its end (an attempt in a loop) the step is
not proved: the first theorem then speaks of the first beginning, with the rest under the retry.
The theorem is about a role alone, to which nothing gives a message: a process that gets one
waits and does not return.

Where the attempt begins once and each stop outside its body, before it or after its end, is no
abort (`Program.AbortsInside`: the three conditions `Program.BeginsOnce`, `Program.EndsOnce`
and `Program.NoBegin` with that condition on the stops outside), a stop with `abort` of the
process at a number is inside the body (`Program.AbortsInside.inside`). So the retry returns
where the process at the numbers before `k` stops with `abort` and at `k` returns
(`Program.retry_returns_at`): both hypotheses are about the process under the numbering's
channel, and neither says where a stop is. A run alone of a process with its marks resolved
ends as the process's does (`Alone.plain`).

`Proj.retry_returns` joins these to a protocol, with `Proj.restricted`: a role's process whose
attempt begins once and which at the constant numbering `k` is a projection of a protocol, a run
of that protocol that returns and in which the role gets no message, and the role's earlier
attempts aborting inside the body give that the role's retry, alone against the source, returns
a result that the projection relates to the protocol's.

A deployment applies the retry to a role's process under its lines. A line above the retry (the
retry of the role under the line) starts each attempt in the state that the line had at the
attempt's beginning, since the body holds it. These are the lines that the statements here
reach: such a line and a numbering are two pairs of channels, composed, and a role's channel
that lets attempts through commutes with a numbering (`World/AttemptsThrough.lean`). A line below the retry
sees every attempt, each private coin under its frame, and its state at the attempt that returns
holds what the failed attempts did; no statement here relates such a line to the protocol at a
numbering, where a line starts from one state.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-! ## The retry -/

/-- Attempts `i, i + 1, …` of a body, at most `n` of them: an attempt that stops inside its
body (`(true, why)`) with the reason `abort` is followed by the next; when none is left the
stop is `exhausted`. Any other stop is the stop. -/
def Program.attempts {A : Type} (exhausted : Stop) (body : Nat → Process (RSig M) (Bool × Stop) A) :
    Nat → Nat → Program M A
  | 0, _ => .halt exhausted
  | n + 1, i => (body i).recover fun stop =>
      if stop.1 && stop.2.isAbort then Program.attempts exhausted body n (i + 1)
      else .halt stop.2

mutual
  /-- **The retry of the attempts at `site`**, at most `bound` attempts of each. -/
  def Program.retry (site : Site) (bound : Nat) {A : Type} : Program M A → Program M A
    | .done a => .done a
    | .halt why => .halt why
    | .call (.begin at_) c =>
        if at_.site = site then
          Program.attempts M (.declared .exhausted at_)
            (fun i => Program.retryBody site bound i (c i)) bound 0
        else .call (.begin at_) fun n => Program.retry site bound (c n)
    | .call op c => .call op fun x => Program.retry site bound (c x)
  /-- Inside the body of the attempt `i`: each effect is answered by the numbering's clause at
  the number `i`, and a stop is marked `true`. When the clause closes the body, the rest runs
  under the retry, its stops marked `false`. -/
  def Program.retryBody (site : Site) (bound : Nat) (i : Nat) {A : Type} :
      Program M A → Process (RSig M) (Bool × Stop) A
    | .done a => .done a
    | .halt why => .halt (true, why)
    | .call op c =>
        (((Numbering.onRole M site fun _ => i).clause op (some i)).mapHalt
            fun why => (true, why)).bind fun out =>
          match out.2 with
          | some _ => Program.retryBody site bound i (c out.1)
          | none => (Program.retry site bound (c out.1)).mapHalt fun why => (false, why)
end

/-- **A role's process with the marks of its attempts resolved as the protocol as written does**:
a beginning is the number `0` and an end is nothing; neither is asked. A deployed role is
under this after its retry, so that the marks of an attempt that no retry takes do not reach
the world, which would be free to answer a beginning with any number. -/
def Program.plain {A : Type} : Program M A → Program M A
  | .done a => .done a
  | .halt why => .halt why
  | .call (.begin _) k => Program.plain (k 0)
  | .call (.settle _) k => Program.plain (k ())
  | .call (.give kind getters at_ τ x) k =>
      .call (.give kind getters at_ τ x) fun u => Program.plain (k u)
  | .call (.get kind giver at_ τ) k => .call (.get kind giver at_ τ) fun x => Program.plain (k x)
  | .call (.own kind hearers at_ ins payload τ) k =>
      .call (.own kind hearers at_ ins payload τ) fun v => Program.plain (k v)
  | .call (.hear kind owner at_ τ) k =>
      .call (.hear kind owner at_ τ) fun v => Program.plain (k v)

/-- Whether an effect is a mark of an attempt. -/
def ROp.isMark : ROp M → Bool
  | .begin _ => true
  | .settle _ => true
  | _ => false

/-- **No mark is left**: a role's process with its marks resolved asks none. -/
theorem Program.plain_asks_no_mark {A : Type} :
    ∀ p : Program M A,
      (Program.plain M p).Each (fun _ _ => True) (fun op => ROp.isMark M op = false)
        (fun _ => True) (fun _ => True)
  | .done _ => trivial
  | .halt _ => trivial
  | .call (.begin _) k => Program.plain_asks_no_mark (k 0)
  | .call (.settle _) k => Program.plain_asks_no_mark (k ())
  | .call (.give ..) k => ⟨rfl, fun u _ => Program.plain_asks_no_mark (k u)⟩
  | .call (.get ..) k => ⟨rfl, fun x _ => Program.plain_asks_no_mark (k x)⟩
  | .call (.own ..) k => ⟨rfl, fun v _ => Program.plain_asks_no_mark (k v)⟩
  | .call (.hear ..) k => ⟨rfl, fun v _ => Program.plain_asks_no_mark (k v)⟩

/-- **The process with its first attempt at `site` taken at the number `k`**: stops inside that
body are marked `true`, every other `false`; after the body the rest runs under the retry. -/
def Program.firstAttemptAt (site : Site) (bound : Nat) (k : Nat) {A : Type} :
    Program M A → Process (RSig M) (Bool × Stop) A
  | .done a => .done a
  | .halt why => .halt (false, why)
  | .call (.begin at_) c =>
      if at_.site = site then Program.retryBody M site bound k (c k)
      else .call (.begin at_) fun n => Program.firstAttemptAt site bound k (c n)
  | .call op c => .call op fun x => Program.firstAttemptAt site bound k (c x)

variable {M}

/-! ## The retry returns when an attempt returns -/

section
variable {source : Source M} {r : Role}

/-- The attempts: when attempts `i … i + k − 1` stop with `abort` inside their bodies and
attempt `i + k` returns, with `k` below the attempts left, the attempts return the same. -/
theorem Program.attempts_return {A : Type} (exhausted : Stop)
    (bodies : Nat → Process (RSig M) (Bool × Stop) A) {b : A} :
    ∀ (k n i : Nat), k < n →
      (∀ j, j < k → ∃ record why,
        Alone M source r (bodies (i + j)) record (.stopped (true, why)) ∧ why.isAbort = true) →
      (∃ record, Alone M source r ((bodies (i + k)).mapHalt Prod.snd) record (.returned b)) →
      ∃ record, Alone M source r (Program.attempts M exhausted bodies n i) record (.returned b)
  | 0, n + 1, i, _, _, ⟨record, alone⟩ =>
      ⟨record, by
        simp only [Program.attempts]
        exact Alone.recover_returned (Alone.of_mapHalt_returned _ _ alone)⟩
  | k + 1, n + 1, i, within, aborts, returns => by
      obtain ⟨first, why, stopped, isAbort⟩ := aborts 0 (Nat.succ_pos k)
      obtain ⟨rest, alone⟩ := Program.attempts_return exhausted bodies k n (i + 1) (by omega)
        (fun j hj => by
          obtain ⟨record, why, h, a⟩ := aborts (j + 1) (by omega)
          exact ⟨record, why, by rw [show i + 1 + j = i + (j + 1) by omega]; exact h, a⟩)
        (by rw [show i + 1 + k = i + (k + 1) by omega]; exact returns)
      refine ⟨first ++ rest, ?_⟩
      simp only [Program.attempts]
      refine Alone.recover_stopped stopped ?_
      simp only [Bool.true_and, isAbort, ite_true]
      exact alone
  | _, 0, _, within, _, _ => absurd within (Nat.not_lt_zero _)

/-- **The retry returns when an attempt returns.** For a role alone against a source: if the
process with its first attempt at the numbers `0 … k − 1` stops inside the body with `abort`,
and with it at the number `k` returns, with `k` below the bound, then the retry of the process
returns the same. -/
theorem Program.retry_returns (site : Site) {bound k : Nat} (within : k < bound) {A : Type}
    (p : Program M A) {b : A}
    (aborts : ∀ j, j < k → ∃ record why,
      Alone M source r (Program.firstAttemptAt M site bound j p) record (.stopped (true, why)) ∧
        why.isAbort = true)
    (returns : ∃ record,
      Alone M source r ((Program.firstAttemptAt M site bound k p).mapHalt Prod.snd) record
        (.returned b)) :
    ∃ record, Alone M source r (Program.retry M site bound p) record (.returned b) := by
  induction p with
  | done a =>
      obtain ⟨_, h⟩ := returns
      simp only [Program.firstAttemptAt, Process.mapHalt] at h
      cases h
      exact ⟨_, by simp only [Program.retry]; exact .done⟩
  | halt why =>
      obtain ⟨_, h⟩ := returns
      simp only [Program.firstAttemptAt, Process.mapHalt] at h
      cases h
  | call op c ih =>
      obtain ⟨_, h⟩ := returns
      cases op with
      | «begin» at_ =>
          by_cases here : at_.site = site
          · simp only [Program.retry, here, ite_true]
            simp only [Program.firstAttemptAt, here, ite_true] at h
            refine Program.attempts_return _ _ k bound 0 within (fun j hj => ?_) ?_
            · obtain ⟨record, why, stopped, isAbort⟩ := aborts j hj
              simp only [Program.firstAttemptAt, here, ite_true] at stopped
              exact ⟨record, why, by rw [Nat.zero_add]; exact stopped, isAbort⟩
            · rw [Nat.zero_add]; exact ⟨_, h⟩
          · simp only [Program.retry, here, ite_false]
            simp only [Program.firstAttemptAt, here, ite_false, Process.mapHalt] at h
            cases h with
            | «begin» rest =>
                obtain ⟨record, alone⟩ := ih 0
                  (fun j hj => by
                    obtain ⟨_, why, stopped, isAbort⟩ := aborts j hj
                    simp only [Program.firstAttemptAt, here, ite_false] at stopped
                    cases stopped with
                    | «begin» rest' => exact ⟨_, why, rest', isAbort⟩)
                  ⟨_, rest⟩
                exact ⟨_, .begin alone⟩
      | give kind getters at_ τ x =>
          simp only [Program.retry]
          simp only [Program.firstAttemptAt, Process.mapHalt] at h
          cases h with
          | give rest =>
              obtain ⟨record, alone⟩ := ih ()
                (fun j hj => by
                  obtain ⟨_, why, stopped, isAbort⟩ := aborts j hj
                  simp only [Program.firstAttemptAt] at stopped
                  cases stopped with
                  | give rest' => exact ⟨_, why, rest', isAbort⟩)
                ⟨_, rest⟩
              exact ⟨_, .give alone⟩
      | get kind giver at_ τ =>
          simp only [Program.firstAttemptAt, Process.mapHalt] at h
          cases h
      | own kind hearers at_ ins payload τ =>
          simp only [Program.retry]
          simp only [Program.firstAttemptAt, Process.mapHalt] at h
          cases h with
          | own from_ rest =>
              obtain ⟨record, alone⟩ := ih _
                (fun j hj => by
                  obtain ⟨_, why, stopped, isAbort⟩ := aborts j hj
                  simp only [Program.firstAttemptAt] at stopped
                  cases stopped with
                  | own from' rest' =>
                      cases from_.symm.trans from'
                      exact ⟨_, why, rest', isAbort⟩)
                ⟨_, rest⟩
              exact ⟨_, .own from_ alone⟩
      | hear kind owner at_ τ =>
          simp only [Program.retry]
          simp only [Program.firstAttemptAt, Process.mapHalt] at h
          cases h with
          | hear from_ rest =>
              obtain ⟨record, alone⟩ := ih _
                (fun j hj => by
                  obtain ⟨_, why, stopped, isAbort⟩ := aborts j hj
                  simp only [Program.firstAttemptAt] at stopped
                  cases stopped with
                  | hear from' rest' =>
                      cases from_.symm.trans from'
                      exact ⟨_, why, rest', isAbort⟩)
                ⟨_, rest⟩
              exact ⟨_, .hear from_ alone⟩
      | settle at_ =>
          simp only [Program.retry]
          simp only [Program.firstAttemptAt, Process.mapHalt] at h
          cases h with
          | settle rest =>
              obtain ⟨record, alone⟩ := ih ()
                (fun j hj => by
                  obtain ⟨_, why, stopped, isAbort⟩ := aborts j hj
                  simp only [Program.firstAttemptAt] at stopped
                  cases stopped with
                  | settle rest' => exact ⟨_, why, rest', isAbort⟩)
                ⟨_, rest⟩
              exact ⟨_, .settle alone⟩

end

/-! ## One beginning: the attempt at `k` is the process at a numbering -/

variable (M)

/-- Where a path of a role's process is, by the attempt at a site: before its first body,
inside it, or after its end. -/
inductive Program.Phase where
  | before
  | inside
  | after
deriving DecidableEq

/-- **The automaton of an attempt that begins once.** Before the first body, its beginning
moves inside; inside, its end moves after; after, the attempt may not begin again. Every other
effect keeps the phase: a beginning at the site inside the body is not excluded, since neither
the retry nor a numbering resolves it there. -/
def Program.Phase.step (site : Site) : Program.Phase → ROp M → Option Program.Phase
  | .before, .begin at_ => if at_.site = site then some .inside else some .before
  | .inside, .settle at_ => if at_.site = site then some .after else some .inside
  | .after, .begin at_ => if at_.site = site then none else some .after
  | phase, _ => some phase

/-- Whether the automaton allows an effect from a phase. -/
def Program.Phase.allows (site : Site) (phase : Program.Phase) (op : ROp M) : Prop :=
  (Program.Phase.step M site phase op).isSome = true

/-- The phase that an allowed effect moves to. -/
def Program.Phase.moved (site : Site) (phase : Program.Phase) (op : ROp M) : Program.Phase :=
  (Program.Phase.step M site phase op).getD phase

/-- An effect that is neither the beginning nor the end of an attempt at `site`. -/
def ROp.OtherThanMarkAt (site : Site) : ROp M → Prop
  | .begin at_ => at_.site ≠ site
  | .settle at_ => at_.site ≠ site
  | _ => True

variable {M} in
/-- An effect that is no mark at the site keeps the phase of the site's attempt. -/
theorem Program.Phase.step_notMark (site : Site) (phase : Program.Phase) {op : ROp M}
    (notMark : ROp.OtherThanMarkAt M site op) :
    Program.Phase.step M site phase op = some phase := by
  cases op with
  | «begin» at_ =>
      have apart : at_.site ≠ site := notMark
      cases phase <;> first | rfl | simp [Program.Phase.step, apart]
  | settle at_ =>
      have apart : at_.site ≠ site := notMark
      cases phase <;> first | rfl | simp [Program.Phase.step, apart]
  | _ => cases phase <;> rfl

/-- A stop inside the body is any; before the body or after its end it meets `outside`. -/
def Program.Phase.stops {H : Type} (outside : H → Prop) : Program.Phase → H → Prop
  | .inside, _ => True
  | _, why => outside why

/-- **A process follows the automaton of the attempt at `site`, from a phase**
(`Process.Follows`): after the end of the first body nothing begins the attempt again, and
each stop outside that body meets `outside`. -/
def Program.Phased (site : Site) {H A : Type} (outside : H → Prop) (phase : Program.Phase)
    (p : Process (RSig M) H A) : Prop :=
  Process.Follows (fun _ _ => True) (Program.Phase.allows M site)
    (fun phase op _ => Program.Phase.moved M site phase op) (fun _ _ => True)
    (Program.Phase.stops outside) phase p

/-- No beginning of the attempt at `site`, on any path, and each stop meets `outside`: the
process from the phase after the body. -/
abbrev Program.NoBegin (site : Site) {H A : Type} (outside : H → Prop)
    (p : Process (RSig M) H A) : Prop :=
  Program.Phased M site outside .after p

/-- Inside the first body, where a stop is any: after its end, no beginning of the attempt, and
each stop meets `outside`. -/
abbrev Program.EndsOnce (site : Site) (outside : Stop → Prop) {A : Type} (p : Program M A) :
    Prop :=
  Program.Phased M site outside .inside p

/-- **After the end of the first body of the attempt at `site`, nothing begins it again, and
each stop outside that body meets `outside`**: a stop before the body or after its end. With
no condition on those stops this says that the attempt begins once; with the condition that
the reason is not `abort` (`Program.AbortsInside`), that every abort is the body's. -/
abbrev Program.BeginsOnce (site : Site) (outside : Stop → Prop) {A : Type} (p : Program M A) :
    Prop :=
  Program.Phased M site outside .before p

/-- **The attempt at `site` begins once and every stop with the reason `abort` is inside its
body.** What a retry needs of the process that it retries: an abort before the body or after
its end is not run again. -/
abbrev Program.AbortsInside (site : Site) {A : Type} (p : Program M A) : Prop :=
  Program.BeginsOnce M site (fun why => why.isAbort = false) p

variable {M}

/-! ### The automaton, effect by effect -/

section
variable {site : Site} {H A : Type} {outside : H → Prop}

/-- At an effect that the automaton allows from a phase: the rest follows from the phase that
it moves to, for every reply. -/
theorem Program.Phased.call_iff {phase : Program.Phase} {op : ROp M}
    {c : (RSig M).Reply op → Process (RSig M) H A} {next : Program.Phase}
    (moved : Program.Phase.step M site phase op = some next) :
    Program.Phased M site outside phase (.call op c) ↔
      ∀ x, Program.Phased M site outside next (c x) := by
  unfold Program.Phased
  rw [Process.Follows, Program.Phase.allows, Program.Phase.moved, moved]
  exact ⟨fun rest x => rest.2 x trivial, fun rest => ⟨rfl, fun x _ => rest x⟩⟩

/-- An effect that the automaton does not allow from a phase is not followed. -/
theorem Program.Phased.not_call {phase : Program.Phase} {op : ROp M}
    {c : (RSig M).Reply op → Process (RSig M) H A}
    (refused : Program.Phase.step M site phase op = none) :
    ¬ Program.Phased M site outside phase (.call op c) := by
  unfold Program.Phased
  rw [Process.Follows, Program.Phase.allows, refused]
  exact fun follows => nomatch follows.1

/-- After the body: an effect is no beginning of the attempt, and the rest begins none. -/
theorem Program.noBegin_call {op : ROp M} {c : (RSig M).Reply op → Process (RSig M) H A} :
    Program.NoBegin M site outside (.call op c) ↔
      (∀ at_, op = .begin at_ → at_.site ≠ site) ∧ ∀ x, Program.NoBegin M site outside (c x) := by
  cases op with
  | «begin» at_ =>
      by_cases here : at_.site = site
      · exact ⟨fun follows => absurd follows
            (Program.Phased.not_call (by simp [Program.Phase.step, here])),
          fun ⟨apart, _⟩ => absurd here (apart at_ rfl)⟩
      · exact (Program.Phased.call_iff (next := .after) (by simp [Program.Phase.step, here])).trans
          ⟨fun rest => ⟨fun _ eq => by cases eq; exact here, rest⟩, fun rest => rest.2⟩
  | _ =>
      exact (Program.Phased.call_iff (next := .after) rfl).trans
        ⟨fun rest => ⟨fun _ eq => (nomatch eq), rest⟩, fun rest => rest.2⟩

/-- After the body, each stop on a path meets `outside`. -/
theorem Program.NoBegin.every : ∀ {p : Process (RSig M) H A},
    Program.NoBegin M site outside p → p.Every (fun _ _ => True) (fun _ => True) outside
  | .done _, _ => trivial
  | .halt _, h => h
  | .call _ _, h => fun x _ => Program.NoBegin.every ((Program.noBegin_call.mp h).2 x)

end

section
variable {site : Site} {A : Type} {outside : Stop → Prop}

/-- Inside the body, at an end: the end of the attempt at the site moves after the body. -/
theorem Program.endsOnce_settle {at_ : Occurrence} {c : Unit → Program M A} :
    Program.EndsOnce M site outside (.call (.settle at_) c) ↔
      if at_.site = site then Program.NoBegin M site outside (c ())
      else Program.EndsOnce M site outside (c ()) := by
  by_cases here : at_.site = site
  · rw [ite_eq_left here]
    exact (Program.Phased.call_iff (next := .after) (by simp [Program.Phase.step, here])).trans
      ⟨fun rest => rest (), fun rest _ => rest⟩
  · rw [ite_eq_right here]
    exact (Program.Phased.call_iff (next := .inside) (by simp [Program.Phase.step, here])).trans
      ⟨fun rest => rest (), fun rest _ => rest⟩

/-- Inside the body, at another effect than an end: the rest is inside the body. -/
theorem Program.endsOnce_call {op : ROp M} {c : (RSig M).Reply op → Program M A}
    (other : ∀ at_, op ≠ .settle at_) :
    Program.EndsOnce M site outside (.call op c) ↔
      ∀ x, Program.EndsOnce M site outside (c x) :=
  Program.Phased.call_iff (by
    cases op with
    | settle at_ => exact absurd rfl (other at_)
    | _ => rfl)

/-- Before the body, at a beginning: the beginning of the attempt at the site moves inside. -/
theorem Program.beginsOnce_begin {at_ : Occurrence} {c : Nat → Program M A} :
    Program.BeginsOnce M site outside (.call (.begin at_) c) ↔
      if at_.site = site then ∀ n, Program.EndsOnce M site outside (c n)
      else ∀ n, Program.BeginsOnce M site outside (c n) := by
  by_cases here : at_.site = site
  · rw [ite_eq_left here]
    exact Program.Phased.call_iff (by simp [Program.Phase.step, here])
  · rw [ite_eq_right here]
    exact Program.Phased.call_iff (by simp [Program.Phase.step, here])

/-- Before the body, at another effect than a beginning: the rest is before the body. -/
theorem Program.beginsOnce_call {op : ROp M} {c : (RSig M).Reply op → Program M A}
    (other : ∀ at_, op ≠ .begin at_) :
    Program.BeginsOnce M site outside (.call op c) ↔
      ∀ x, Program.BeginsOnce M site outside (c x) :=
  Program.Phased.call_iff (by
    cases op with
    | «begin» at_ => exact absurd rfl (other at_)
    | _ => rfl)

end

/-- Where nothing begins the attempt, the retry is the process. -/
theorem Program.retry_of_noBegin (site : Site) (bound : Nat) {A : Type} {p : Program M A}
    {outside : Stop → Prop} (none_ : Program.NoBegin M site outside p) :
    Program.retry M site bound p = p := by
  induction p with
  | done => simp only [Program.retry]
  | halt => simp only [Program.retry]
  | call op c ih =>
      obtain ⟨here, rest⟩ := Program.noBegin_call.mp none_
      cases op with
      | «begin» at_ =>
          simp only [Program.retry, here at_ rfl, ite_false]
          exact congrArg _ (funext fun n => ih n (rest n))
      | _ =>
          simp only [Program.retry]
          exact congrArg _ (funext fun x => ih x (rest x))

/-- Where nothing begins the attempt, the numbering's run from outside a body is the process. -/
theorem Numbering.run_of_noBegin (site : Site) (ν : Occurrence → Nat) {A : Type}
    {p : Program M A} {outside : Stop → Prop} (none_ : Program.NoBegin M site outside p) :
    (Numbering.onRole M site ν).run p none = p.map fun a => (a, none) := by
  induction p with
  | done => rfl
  | halt => rfl
  | call op c ih =>
      obtain ⟨here, rest⟩ := Program.noBegin_call.mp none_
      cases op with
      | «begin» at_ =>
          simp only [Channel.run, Numbering.onRole, here at_ rfl, and_false, ite_false,
            Process.bind, Process.map]
          exact congrArg _ (funext fun n => ih n (rest n))
      | _ =>
          simp only [Channel.run, Numbering.onRole, Numbering.occurrence_none, Process.bind,
            Process.map]
          exact congrArg _ (funext fun x => ih x (rest x))

/-- Inside the first body, with nothing beginning the attempt after its end: the retry's body
at the number `k` is the numbering's run from inside the body of `k`. -/
theorem Program.retryBody_eq_run (site : Site) (bound k : Nat) {A : Type} {q : Program M A}
    {outside : Stop → Prop} (once : Program.EndsOnce M site outside q) :
    (Program.retryBody M site bound k q).mapHalt Prod.snd =
      ((Numbering.onRole M site fun _ => k).run q (some k)).map Prod.fst := by
  induction q with
  | done => rfl
  | halt => rfl
  | call op c ih =>
      cases op with
      | settle at_ =>
          by_cases here : at_.site = site
          · replace once := Program.endsOnce_settle.mp once
            rw [ite_eq_left here] at once
            simp only [Program.retryBody, Channel.run, Numbering.onRole, here, Option.isSome_some,
              and_self, ite_true, Process.mapHalt, Process.bind]
            rw [Process.mapHalt_snd_mk, Program.retry_of_noBegin site bound once]
            have run := Numbering.run_of_noBegin site (fun _ => k) once
            exact ((congrArg (Process.map Prod.fst) run).trans
              ((Process.map_map _ _ _).trans (Process.map_id' _))).symm
          · replace once := Program.endsOnce_settle.mp once
            rw [ite_eq_right here] at once
            simp only [Program.retryBody, Channel.run, Numbering.onRole, here, and_false,
              ite_false, Process.mapHalt, Process.bind, Process.map]
            exact congrArg _ (funext fun u => ih u once)
      | own kind hearers at_ ins payload τ =>
          replace once := (Program.endsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
            Process.bind, Process.map]
          exact congrArg _ (funext fun v => ih v (once v))
      | give kind getters at_ τ x =>
          replace once := (Program.endsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
            Process.bind, Process.map]
          exact congrArg _ (funext fun u => ih u (once u))
      | get kind giver at_ τ =>
          replace once := (Program.endsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
            Process.bind, Process.map]
          exact congrArg _ (funext fun x => ih x (once x))
      | hear kind owner at_ τ =>
          replace once := (Program.endsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
            Process.bind, Process.map]
          exact congrArg _ (funext fun v => ih v (once v))
      | «begin» at_ =>
          replace once := (Program.endsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Option.isNone_some,
            Bool.false_eq_true, false_and, ite_false, Process.mapHalt, Process.bind, Process.map]
          exact congrArg _ (funext fun n => ih n (once n))

/-- **Where the attempt begins once, the process with its attempt at the number `k` is the
process at the numbering that gives every beginning the number `k`.** So the attempt that
returns is the process that the statements at a numbering (`projectionAt`) are about. The
earlier attempts are not: `Program.retry_returns` asks that they stop inside the body, which
the process at a numbering does not say. -/
theorem Program.firstAttemptAt_eq_atAttempts (site : Site) (bound k : Nat) {A : Type}
    {p : Program M A} {outside : Stop → Prop} (once : Program.BeginsOnce M site outside p) :
    (Program.firstAttemptAt M site bound k p).mapHalt Prod.snd =
      Program.atAttempts M site (fun _ => k) p := by
  unfold Program.atAttempts
  induction p with
  | done => rfl
  | halt => rfl
  | call op c ih =>
      cases op with
      | «begin» at_ =>
          by_cases here : at_.site = site
          · replace once := Program.beginsOnce_begin.mp once
            rw [ite_eq_left here] at once
            simp only [Program.firstAttemptAt, Channel.run, Numbering.onRole, here,
              Option.isNone_none, and_self, ite_true, Process.bind]
            exact Program.retryBody_eq_run site bound k (once k)
          · replace once := Program.beginsOnce_begin.mp once
            rw [ite_eq_right here] at once
            simp only [Program.firstAttemptAt, Channel.run, Numbering.onRole, here, and_false,
              ite_false, Process.mapHalt, Process.bind, Process.map]
            exact congrArg _ (funext fun n => ih n (once n))
      | _ =>
          replace once := (Program.beginsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.firstAttemptAt, Channel.run, Numbering.onRole,
            Numbering.occurrence_none, Process.mapHalt, Process.bind, Process.map]
          exact congrArg _ (funext fun x => ih x (once x))


/-! ## Every abort inside the body -/

section
variable {source : Source M} {r : Role}

/-- Inside the body of the attempt `i` of a process whose stops after the body's end are no
abort: a stop with the reason `abort` is inside the body. -/
theorem Program.retryBody_abort_inside (site : Site) (bound i : Nat) {A : Type}
    {q : Program M A} (once : Program.EndsOnce M site (fun why => why.isAbort = false) q)
    {record : List (Happened M)} {inside : Bool} {why : Stop}
    (alone : Alone M source r (Program.retryBody M site bound i q) record
      (.stopped (inside, why)))
    (isAbort : why.isAbort = true) : inside = true := by
  induction q generalizing record with
  | done => simp only [Program.retryBody] at alone; cases alone
  | halt => simp only [Program.retryBody] at alone; cases alone; rfl
  | call op c ih =>
      cases op with
      | settle at_ =>
          by_cases here : at_.site = site
          · replace once := Program.endsOnce_settle.mp once
            rw [ite_eq_left here] at once
            simp only [Program.retryBody, Numbering.onRole, here, Option.isSome_some, and_self,
              ite_true, Process.mapHalt, Process.bind] at alone
            rw [Program.retry_of_noBegin site bound once] at alone
            obtain ⟨stop, same, rest⟩ := Alone.of_mapHalt_stopped _ _ alone
            cases same
            exact absurd isAbort (by rw [Alone.stop_meets once.every rest]; decide)
          · replace once := Program.endsOnce_settle.mp once
            rw [ite_eq_right here] at once
            simp only [Program.retryBody, Numbering.onRole, here, and_false, ite_false,
              Process.mapHalt, Process.bind] at alone
            cases alone with | settle rest => exact ih () once rest
      | own kind hearers at_ ins payload τ =>
          replace once := (Program.endsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.retryBody, Numbering.onRole, Process.mapHalt, Process.bind] at alone
          cases alone with | own _ rest => exact ih _ (once _) rest
      | give kind getters at_ τ x =>
          replace once := (Program.endsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.retryBody, Numbering.onRole, Process.mapHalt, Process.bind] at alone
          cases alone with | give rest => exact ih () (once ()) rest
      | get kind giver at_ τ =>
          simp only [Program.retryBody, Numbering.onRole, Process.mapHalt, Process.bind] at alone
          cases alone
      | hear kind owner at_ τ =>
          replace once := (Program.endsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.retryBody, Numbering.onRole, Process.mapHalt, Process.bind] at alone
          cases alone with | hear _ rest => exact ih _ (once _) rest
      | «begin» at_ =>
          replace once := (Program.endsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.retryBody, Numbering.onRole, Option.isNone_some,
            Bool.false_eq_true, false_and, ite_false, Process.mapHalt, Process.bind] at alone
          cases alone with | «begin» rest => exact ih 0 (once 0) rest

/-- **Where every abort is the body's, an attempt that stops with `abort` stops inside the
body.** For a process whose attempt begins once and whose stops outside the body are no abort:
if the process with its attempt at the number `j`, the marks of its stops dropped, stops alone
with the reason `abort`, then the stop is one inside the body. So what
`Program.retry_returns` asks of an earlier attempt follows from a stop of the process at the
number, which says nothing of where a stop is. -/
theorem Program.AbortsInside.inside (site : Site) (bound j : Nat) {A : Type} {p : Program M A}
    (once : Program.AbortsInside M site p) {record : List (Happened M)} {why : Stop}
    (alone : Alone M source r ((Program.firstAttemptAt M site bound j p).mapHalt Prod.snd) record
      (.stopped why))
    (isAbort : why.isAbort = true) :
    Alone M source r (Program.firstAttemptAt M site bound j p) record (.stopped (true, why)) := by
  obtain ⟨⟨inside, why'⟩, same, tagged⟩ := Alone.of_mapHalt_stopped _ _ alone
  cases same
  suffices inside = true by subst this; exact tagged
  clear alone
  induction p generalizing record with
  | done => simp only [Program.firstAttemptAt] at tagged; cases tagged
  | halt stop =>
      have quiet : stop.isAbort = false := once
      simp only [Program.firstAttemptAt] at tagged
      cases tagged
      exact absurd (quiet.symm.trans isAbort) (by decide)
  | call op c ih =>
      cases op with
      | «begin» at_ =>
          by_cases here : at_.site = site
          · replace once := Program.beginsOnce_begin.mp once
            rw [ite_eq_left here] at once
            simp only [Program.firstAttemptAt, here, ite_true] at tagged
            exact Program.retryBody_abort_inside site bound j (once j) tagged isAbort
          · replace once := Program.beginsOnce_begin.mp once
            rw [ite_eq_right here] at once
            simp only [Program.firstAttemptAt, here, ite_false] at tagged
            cases tagged with | «begin» rest => exact ih 0 (once 0) rest
      | give kind getters at_ τ x =>
          replace once := (Program.beginsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.firstAttemptAt] at tagged
          cases tagged with | give rest => exact ih () (once ()) rest
      | get kind giver at_ τ =>
          simp only [Program.firstAttemptAt] at tagged
          cases tagged
      | own kind hearers at_ ins payload τ =>
          replace once := (Program.beginsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.firstAttemptAt] at tagged
          cases tagged with | own _ rest => exact ih _ (once _) rest
      | hear kind owner at_ τ =>
          replace once := (Program.beginsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.firstAttemptAt] at tagged
          cases tagged with | hear _ rest => exact ih _ (once _) rest
      | settle at_ =>
          replace once := (Program.beginsOnce_call (by intro _ eq; cases eq)).mp once
          simp only [Program.firstAttemptAt] at tagged
          cases tagged with | settle rest => exact ih () (once ()) rest

/-- **The retry returns when the process at a number returns.** For a role alone against a
source, and a process whose attempt at the site begins once and whose every abort is the
body's: if the process at the numbers `0 … k − 1` of its attempt stops with the reason
`abort`, and at the number `k` returns, with `k` below the bound, then the retry of the process
returns the same. The process at a number is the process under the numbering's channel
(`Program.atAttempts`), so nothing here speaks of where a stop is. -/
theorem Program.retry_returns_at (site : Site) {bound k : Nat} (within : k < bound) {A : Type}
    {p : Program M A} {b : A} (once : Program.AbortsInside M site p)
    (aborts : ∀ j, j < k → ∃ record why,
      Alone M source r (Program.atAttempts M site (fun _ => j) p) record (.stopped why) ∧
        why.isAbort = true)
    (returns : ∃ record,
      Alone M source r (Program.atAttempts M site (fun _ => k) p) record (.returned b)) :
    ∃ record, Alone M source r (Program.retry M site bound p) record (.returned b) := by
  refine Program.retry_returns site within p (fun j below => ?_) ?_
  · obtain ⟨record, why, stopped, isAbort⟩ := aborts j below
    rw [← Program.firstAttemptAt_eq_atAttempts site bound j once] at stopped
    exact ⟨record, why, Program.AbortsInside.inside site bound j once stopped isAbort, isAbort⟩
  · rw [Program.firstAttemptAt_eq_atAttempts site bound k once]
    exact returns

/-- **A run alone of a process with its marks resolved as written**: `Alone` answers a
beginning with `0` and an end with nothing, as `Program.plain` does, so the process with its
marks resolved ends as the process does. The record differs: it has no mark. -/
theorem Alone.plain {A : Type} :
    ∀ {p : Program M A} {record : List (Happened M)} {e : Ending A Stop},
      Alone M source r p record e → ∃ record', Alone M source r (Program.plain M p) record' e
  | .done _, _, _, h => by cases h; exact ⟨_, .done⟩
  | .halt _, _, _, h => by cases h; exact ⟨_, .halt⟩
  | .call (.give ..) _, _, _, h => by
      cases h with
      | give rest =>
          obtain ⟨_, alone⟩ := Alone.plain rest
          exact ⟨_, by simp only [Program.plain]; exact .give alone⟩
  | .call (.get ..) _, _, _, h => by
      cases h with | waits => exact ⟨_, by simp only [Program.plain]; exact .waits⟩
  | .call (.own ..) _, _, _, h => by
      cases h with
      | own from_ rest =>
          obtain ⟨_, alone⟩ := Alone.plain rest
          exact ⟨_, by simp only [Program.plain]; exact .own from_ alone⟩
  | .call (.hear ..) _, _, _, h => by
      cases h with
      | hear from_ rest =>
          obtain ⟨_, alone⟩ := Alone.plain rest
          exact ⟨_, by simp only [Program.plain]; exact .hear from_ alone⟩
  | .call (.begin _) _, _, _, h => by
      cases h with
      | «begin» rest =>
          obtain ⟨_, alone⟩ := Alone.plain rest
          exact ⟨_, by simp only [Program.plain]; exact alone⟩
  | .call (.settle _) _, _, _, h => by
      cases h with
      | settle rest =>
          obtain ⟨_, alone⟩ := Alone.plain rest
          exact ⟨_, by simp only [Program.plain]; exact alone⟩

end

/-! ## From the protocol at a numbering to the retry -/

/-- **The retry returns what the protocol at a numbering returns.** A role's process whose
attempt begins once and which, at the constant numbering `k`, is a projection of a protocol; a
run of that protocol against a source that returns `a` and in which the role gets no message;
the attempts `0 … k − 1` of the role stopping inside the body with `abort`: then the retry of
the role's process, alone against the source, returns a result that the projection relates to
`a`. The earlier attempts are asked on the role's own process, since the protocol at a
numbering does not say where a stop is. -/
theorem Proj.retry_returns {r : Role} {A B : Type} {post : A → B → Prop} {p : Protocol M A}
    {q : Program M B} {site : Site} {bound k : Nat} {source : Source M}
    (projects : Proj M r post p (Program.atAttempts M site (fun _ => k) q))
    {outside : Stop → Prop} (once : Program.BeginsOnce M site outside q) (within : k < bound)
    {events : List (Event M)} {a : A} (run : GRun M source p events (.returned a))
    (noGet : ∀ item ∈ Event.partOf r events, item.isGave = true)
    (aborts : ∀ j, j < k → ∃ record why,
      Alone M source r (Program.firstAttemptAt M site bound j q) record (.stopped (true, why)) ∧
        why.isAbort = true) :
    ∃ b, post a b ∧
      ∃ record, Alone M source r (Program.retry M site bound q) record (.returned b) := by
  obtain ⟨b, served, related⟩ := projects.restricted run
  rw [← Program.firstAttemptAt_eq_atAttempts site bound k once] at served
  exact ⟨b, related, Program.retry_returns site within q aborts (served.alone noGet)⟩

end

end Zkc.Core
