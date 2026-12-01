module

public import Zkc.Core.Projection.AtAttempt
public import Zkc.Core.World.Restricted

@[expose] public section

/-!
The retry of an attempt, as a function on a role's process, and the resolution of the marks
that no retry takes.

`Program.plain` answers every mark of an attempt as the protocol as written does, a beginning
with `0`, and asks none (`Program.plain_asks_no_mark`): a role of a scheme under its lines
(`Lines.provesUnder`, `Lines.verifiesUnder`) is under it, so the marks of an attempt that its
retry does not take do not reach the world. The roles of the deployment's layers are not.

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

`Proj.retry_returns` joins these to a protocol, with `Proj.restricted`: a role's process whose
attempt begins once and which at the constant numbering `k` is a projection of a protocol, a run
of that protocol that returns and in which the role gets no message, and the role's earlier
attempts aborting inside the body give that the role's retry, alone against the source, returns
a result that the projection relates to the protocol's.

A deployment applies the retry to a role's process under its lines. A line above the retry (the
retry of the role under the line) starts each attempt in the state that the line had at the
attempt's beginning, since the body holds it. These are the lines that the statements here
reach: such a line and a numbering are two pairs of channels, composed. A line below the retry
sees every attempt, each private coin under its frame, and its state at the attempt that returns
holds what the failed attempts did; no statement here relates such a line to the protocol at a
numbering, where a line starts from one state. A handler's `again` computes the state of the
next attempt from its number, the state at the attempt and the state where the last attempt
stopped, so it is not in general a place of a line: one that gives back the state at the
attempt behaves as a line above the retry on the process of the tests, which is not proved for
every process, and one that keeps part of the stopped state and sets another part has no
counterpart here. That this function is the retry inside the run of the handler that asks
everything below is `World/RetryAgrees.lean`.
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

/-- No beginning of the attempt at `site`, on any path: at each effect, it is not one. -/
abbrev Program.NoBegin (site : Site) {H A : Type} (p : Process (RSig M) H A) : Prop :=
  p.Each (fun _ _ => True) (fun op : ROp M => ∀ at_, op = .begin at_ → at_.site ≠ site)
    (fun _ => True) (fun _ => True)

/-- Inside the first body: after its end, no beginning of the attempt. -/
def Program.EndsOnce (site : Site) {A : Type} : Program M A → Prop
  | .done _ => True
  | .halt _ => True
  | .call (.settle at_) c =>
      if at_.site = site then Program.NoBegin M site (c ()) else Program.EndsOnce site (c ())
  | .call _ c => ∀ x, Program.EndsOnce site (c x)

/-- **After the end of the first body of the attempt at `site`, nothing begins it again.** A
beginning at the site inside that body is not excluded: neither the retry nor a numbering
resolves it there, so it stays an effect on both sides. -/
def Program.BeginsOnce (site : Site) {A : Type} : Program M A → Prop
  | .done _ => True
  | .halt _ => True
  | .call (.begin at_) c =>
      if at_.site = site then ∀ n, Program.EndsOnce M site (c n)
      else ∀ n, Program.BeginsOnce site (c n)
  | .call _ c => ∀ x, Program.BeginsOnce site (c x)

variable {M}

/-- Where nothing begins the attempt, the retry is the process. -/
theorem Program.retry_of_noBegin (site : Site) (bound : Nat) {A : Type} {p : Program M A}
    (none_ : Program.NoBegin M site p) : Program.retry M site bound p = p := by
  induction p with
  | done => simp only [Program.retry]
  | halt => simp only [Program.retry]
  | call op c ih =>
      obtain ⟨here, rest⟩ := none_
      cases op with
      | «begin» at_ =>
          simp only [Program.retry, here at_ rfl, ite_false]
          exact congrArg _ (funext fun n => ih n (rest n trivial))
      | _ =>
          simp only [Program.retry]
          exact congrArg _ (funext fun x => ih x (rest x trivial))

/-- Where nothing begins the attempt, the numbering's run from outside a body is the process. -/
theorem Numbering.run_of_noBegin (site : Site) (ν : Occurrence → Nat) {A : Type}
    {p : Program M A} (none_ : Program.NoBegin M site p) :
    (Numbering.onRole M site ν).run p none = p.map fun a => (a, none) := by
  induction p with
  | done => rfl
  | halt => rfl
  | call op c ih =>
      obtain ⟨here, rest⟩ := none_
      cases op with
      | «begin» at_ =>
          simp only [Channel.run, Numbering.onRole, here at_ rfl, and_false, ite_false,
            Process.bind, Process.map]
          exact congrArg _ (funext fun n => ih n (rest n trivial))
      | _ =>
          simp only [Channel.run, Numbering.onRole, Numbering.occurrence_none, Process.bind,
            Process.map]
          exact congrArg _ (funext fun x => ih x (rest x trivial))

/-- Inside the first body, with nothing beginning the attempt after its end: the retry's body
at the number `k` is the numbering's run from inside the body of `k`. -/
theorem Program.retryBody_eq_run (site : Site) (bound k : Nat) {A : Type} {q : Program M A}
    (once : Program.EndsOnce M site q) :
    (Program.retryBody M site bound k q).mapHalt Prod.snd =
      ((Numbering.onRole M site fun _ => k).run q (some k)).map Prod.fst := by
  induction q with
  | done => rfl
  | halt => rfl
  | call op c ih =>
      cases op with
      | settle at_ =>
          by_cases here : at_.site = site
          · simp only [Program.EndsOnce, here, ite_true] at once
            simp only [Program.retryBody, Channel.run, Numbering.onRole, here, Option.isSome_some,
              and_self, ite_true, Process.mapHalt, Process.bind]
            rw [Process.mapHalt_snd_mk, Program.retry_of_noBegin site bound once]
            have run := Numbering.run_of_noBegin site (fun _ => k) once
            exact ((congrArg (Process.map Prod.fst) run).trans
              ((Process.map_map _ _ _).trans (Process.map_id' _))).symm
          · simp only [Program.EndsOnce, here, ite_false] at once
            simp only [Program.retryBody, Channel.run, Numbering.onRole, here, and_false,
              ite_false, Process.mapHalt, Process.bind, Process.map]
            exact congrArg _ (funext fun u => ih u once)
      | own kind hearers at_ ins payload τ =>
          simp only [Program.EndsOnce] at once
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
            Process.bind, Process.map]
          exact congrArg _ (funext fun v => ih v (once v))
      | give kind getters at_ τ x =>
          simp only [Program.EndsOnce] at once
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
            Process.bind, Process.map]
          exact congrArg _ (funext fun u => ih u (once u))
      | get kind giver at_ τ =>
          simp only [Program.EndsOnce] at once
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
            Process.bind, Process.map]
          exact congrArg _ (funext fun x => ih x (once x))
      | hear kind owner at_ τ =>
          simp only [Program.EndsOnce] at once
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
            Process.bind, Process.map]
          exact congrArg _ (funext fun v => ih v (once v))
      | «begin» at_ =>
          simp only [Program.EndsOnce] at once
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Option.isNone_some,
            Bool.false_eq_true, false_and, ite_false, Process.mapHalt, Process.bind, Process.map]
          exact congrArg _ (funext fun n => ih n (once n))

/-- **Where the attempt begins once, the process with its attempt at the number `k` is the
process at the numbering that gives every beginning the number `k`.** So the attempt that
returns is the process that the statements at a numbering (`projectionAt`) are about. The
earlier attempts are not: `Program.retry_returns` asks that they stop inside the body, which
the process at a numbering does not say. -/
theorem Program.firstAttemptAt_eq_atAttempts (site : Site) (bound k : Nat) {A : Type}
    {p : Program M A} (once : Program.BeginsOnce M site p) :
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
          · simp only [Program.BeginsOnce, here, ite_true] at once
            simp only [Program.firstAttemptAt, Channel.run, Numbering.onRole, here,
              Option.isNone_none, and_self, ite_true, Process.bind]
            exact Program.retryBody_eq_run site bound k (once k)
          · simp only [Program.BeginsOnce, here, ite_false] at once
            simp only [Program.firstAttemptAt, Channel.run, Numbering.onRole, here, and_false,
              ite_false, Process.mapHalt, Process.bind, Process.map]
            exact congrArg _ (funext fun n => ih n (once n))
      | _ =>
          simp only [Program.BeginsOnce] at once
          simp only [Program.firstAttemptAt, Channel.run, Numbering.onRole,
            Numbering.occurrence_none, Process.mapHalt, Process.bind, Process.map]
          exact congrArg _ (funext fun x => ih x (once x))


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
    (once : Program.BeginsOnce M site q) (within : k < bound)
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
