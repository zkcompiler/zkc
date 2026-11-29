module

public import Zkc.Core.Projection.AtAttempt
public import Zkc.Core.World.Runs

@[expose] public section

/-!
The retry of an attempt, as a function on a role's process.

`Program.retry site bound` runs the body of every attempt at `site` again, at the numbers
`0, 1, …`, while it stops inside the body with the reason `abort` and attempts are left; when
none is left it stops with `exhausted` at the attempt. Inside a body the effects are answered
by the clause of the numbering at that number (`Numbering.onRole`): the owner's private coins
under the frame of the number, the end at the site closing the body. So the retry and the
process at a numbering have one rule for a body. After the end of a body the rest runs once,
under the retry.

`Program.attemptAt site bound k` is the process with its first attempt at the site taken at
the number `k`: stops inside that body are marked `true`, and the rest runs under the retry.
`Program.retry_returns`: for a role alone against a source, if the attempts `0 … k − 1` stop
inside the body with `abort` and the attempt `k` returns, with `k` below the bound, then the
retry returns the same. It is about one process, and names no channel and no protocol.

Where nothing begins the attempt again after the first body, the attempt at `k`, its marks of
stops dropped, is the process at the numbering that gives every beginning the number `k`
(`Program.attemptAt_eq_atAttempts`). So the attempt that returns is the process that the
statement at a numbering of `Projection/AtAttempt.lean` is about. The earlier attempts are not
reached by that step: the theorem asks that they stop inside the body, and the process at a
numbering does not say where a stop is (an `abort` after the end of the body is not retried).
For a process that begins the attempt again after its end (an attempt in a loop) the step is
not proved: the first theorem then speaks of the first beginning, with the rest under the retry.
The theorem is about a role alone, to which nothing gives a message: a process that gets one
waits and does not return.

A deployment applies the retry to a role's process under some of its lines. A line above the
retry starts each attempt in the state that it had at the attempt, since the attempt's body
holds it; a line below the retry sees every attempt, each coin under its frame, and keeps what
the failed attempts did. So a line that must keep something from a failed attempt (a count of
the samples drawn) is placed below the retry, and a line that needs both is two lines. That
this function is the retry inside a handler's run is `World/RetryAgrees.lean`.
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

/-- **The process with its first attempt at `site` taken at the number `k`**: stops inside that
body are marked `true`, every other `false`; after the body the rest runs under the retry. -/
def Program.attemptAt (site : Site) (bound : Nat) (k : Nat) {A : Type} :
    Program M A → Process (RSig M) (Bool × Stop) A
  | .done a => .done a
  | .halt why => .halt (false, why)
  | .call (.begin at_) c =>
      if at_.site = site then Program.retryBody M site bound k (c k)
      else .call (.begin at_) fun n => Program.attemptAt site bound k (c n)
  | .call op c => .call op fun x => Program.attemptAt site bound k (c x)

variable {M}

/-! ## A run alone, through recovery and a change of stops -/

section
variable {source : Source M} {r : Role}

theorem Alone.recover_returned {H H' A : Type} {p : Process (RSig M) H A}
    {f : H → Process (RSig M) H' A} {record : List (Happened M)} {b : A}
    (h : Alone M source r p record (.returned b)) :
    Alone M source r (p.recover f) record (.returned b) := by
  generalize e : Ending.returned b = end_ at h
  induction h with
  | done => cases e; exact .done
  | halt => cases e
  | waits => cases e
  | give _ ih => exact .give (ih e)
  | own from_ _ ih => exact .own from_ (ih e)
  | hear from_ _ ih => exact .hear from_ (ih e)
  | «begin» _ ih => exact .begin (ih e)
  | settle _ ih => exact .settle (ih e)

theorem Alone.recover_stopped {H H' A : Type} {p : Process (RSig M) H A}
    {f : H → Process (RSig M) H' A} {why : H} {first rest : List (Happened M)}
    {e : Ending A H'} (h : Alone M source r p first (.stopped why))
    (next : Alone M source r (f why) rest e) :
    Alone M source r (p.recover f) (first ++ rest) e := by
  generalize e' : Ending.stopped why = end_ at h
  induction h with
  | done => cases e'
  | halt => cases e'; exact next
  | waits => cases e'
  | give _ ih => exact .give (ih e')
  | own from_ _ ih => exact .own from_ (ih e')
  | hear from_ _ ih => exact .hear from_ (ih e')
  | «begin» _ ih => exact .begin (ih e')
  | settle _ ih => exact .settle (ih e')

/-- A run alone that returns, under a change of the stops. -/
theorem Alone.of_mapHalt_returned {H H' A : Type} (f : H → H') :
    ∀ (p : Process (RSig M) H A) {record : List (Happened M)} {b : A},
      Alone M source r (p.mapHalt f) record (.returned b) →
      Alone M source r p record (.returned b)
  | .done _, _, _, h => by cases h; exact .done
  | .halt _, _, _, h => by cases h
  | .call (.give ..) k, _, _, h => by
      cases h with | give rest => exact .give (Alone.of_mapHalt_returned f (k ()) rest)
  | .call (.get ..) _, _, _, h => by cases h
  | .call (.own ..) k, _, _, h => by
      cases h with | own from_ rest => exact .own from_ (Alone.of_mapHalt_returned f (k _) rest)
  | .call (.hear ..) k, _, _, h => by
      cases h with | hear from_ rest => exact .hear from_ (Alone.of_mapHalt_returned f (k _) rest)
  | .call (.begin _) k, _, _, h => by
      cases h with | «begin» rest => exact .begin (Alone.of_mapHalt_returned f (k 0) rest)
  | .call (.settle _) k, _, _, h => by
      cases h with | settle rest => exact .settle (Alone.of_mapHalt_returned f (k ()) rest)

/-! ## The retry returns when an attempt returns -/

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
      Alone M source r (Program.attemptAt M site bound j p) record (.stopped (true, why)) ∧
        why.isAbort = true)
    (returns : ∃ record,
      Alone M source r ((Program.attemptAt M site bound k p).mapHalt Prod.snd) record
        (.returned b)) :
    ∃ record, Alone M source r (Program.retry M site bound p) record (.returned b) := by
  induction p with
  | done a =>
      obtain ⟨_, h⟩ := returns
      simp only [Program.attemptAt, Process.mapHalt] at h
      cases h
      exact ⟨_, by simp only [Program.retry]; exact .done⟩
  | halt why =>
      obtain ⟨_, h⟩ := returns
      simp only [Program.attemptAt, Process.mapHalt] at h
      cases h
  | call op c ih =>
      obtain ⟨_, h⟩ := returns
      cases op with
      | «begin» at_ =>
          by_cases here : at_.site = site
          · simp only [Program.retry, here, ite_true]
            simp only [Program.attemptAt, here, ite_true] at h
            refine Program.attempts_return _ _ k bound 0 within (fun j hj => ?_) ?_
            · obtain ⟨record, why, stopped, isAbort⟩ := aborts j hj
              simp only [Program.attemptAt, here, ite_true] at stopped
              exact ⟨record, why, by rw [Nat.zero_add]; exact stopped, isAbort⟩
            · rw [Nat.zero_add]; exact ⟨_, h⟩
          · simp only [Program.retry, here, ite_false]
            simp only [Program.attemptAt, here, ite_false, Process.mapHalt] at h
            cases h with
            | «begin» rest =>
                obtain ⟨record, alone⟩ := ih 0
                  (fun j hj => by
                    obtain ⟨_, why, stopped, isAbort⟩ := aborts j hj
                    simp only [Program.attemptAt, here, ite_false] at stopped
                    cases stopped with
                    | «begin» rest' => exact ⟨_, why, rest', isAbort⟩)
                  ⟨_, rest⟩
                exact ⟨_, .begin alone⟩
      | give kind getters at_ τ x =>
          simp only [Program.retry]
          simp only [Program.attemptAt, Process.mapHalt] at h
          cases h with
          | give rest =>
              obtain ⟨record, alone⟩ := ih ()
                (fun j hj => by
                  obtain ⟨_, why, stopped, isAbort⟩ := aborts j hj
                  simp only [Program.attemptAt] at stopped
                  cases stopped with
                  | give rest' => exact ⟨_, why, rest', isAbort⟩)
                ⟨_, rest⟩
              exact ⟨_, .give alone⟩
      | get kind giver at_ τ =>
          simp only [Program.attemptAt, Process.mapHalt] at h
          cases h
      | own kind hearers at_ ins payload τ =>
          simp only [Program.retry]
          simp only [Program.attemptAt, Process.mapHalt] at h
          cases h with
          | own from_ rest =>
              obtain ⟨record, alone⟩ := ih _
                (fun j hj => by
                  obtain ⟨_, why, stopped, isAbort⟩ := aborts j hj
                  simp only [Program.attemptAt] at stopped
                  cases stopped with
                  | own from' rest' =>
                      cases from_.symm.trans from'
                      exact ⟨_, why, rest', isAbort⟩)
                ⟨_, rest⟩
              exact ⟨_, .own from_ alone⟩
      | hear kind owner at_ τ =>
          simp only [Program.retry]
          simp only [Program.attemptAt, Process.mapHalt] at h
          cases h with
          | hear from_ rest =>
              obtain ⟨record, alone⟩ := ih _
                (fun j hj => by
                  obtain ⟨_, why, stopped, isAbort⟩ := aborts j hj
                  simp only [Program.attemptAt] at stopped
                  cases stopped with
                  | hear from' rest' =>
                      cases from_.symm.trans from'
                      exact ⟨_, why, rest', isAbort⟩)
                ⟨_, rest⟩
              exact ⟨_, .hear from_ alone⟩
      | settle at_ =>
          simp only [Program.retry]
          simp only [Program.attemptAt, Process.mapHalt] at h
          cases h with
          | settle rest =>
              obtain ⟨record, alone⟩ := ih ()
                (fun j hj => by
                  obtain ⟨_, why, stopped, isAbort⟩ := aborts j hj
                  simp only [Program.attemptAt] at stopped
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
          simp only [Channel.run, Numbering.onRole, here at_ rfl, ite_false, Process.bind,
            Process.map]
          exact congrArg _ (funext fun n => ih n (rest n trivial))
      | _ =>
          simp only [Channel.run, Numbering.onRole, Process.bind, Process.map]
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
            simp only [Program.retryBody, Channel.run, Numbering.onRole, here, ite_true,
              Process.mapHalt, Process.bind]
            rw [Process.mapHalt_snd_mk, Program.retry_of_noBegin site bound once]
            have run := Numbering.run_of_noBegin site (fun _ => k) once
            exact ((congrArg (Process.map Prod.fst) run).trans
              ((Process.map_map _ _ _).trans (Process.map_id' _))).symm
          · simp only [Program.EndsOnce, here, ite_false] at once
            simp only [Program.retryBody, Channel.run, Numbering.onRole, here, ite_false,
              Process.mapHalt, Process.bind, Process.map]
            exact congrArg _ (funext fun u => ih u once)
      | own kind hearers at_ ins payload τ =>
          simp only [Program.EndsOnce] at once
          cases kind with
          | request service =>
              simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
                Process.bind, Process.map]
              exact congrArg _ (funext fun v => ih v (once v))
          | coin law =>
              cases hearers with
              | cons first others =>
                  simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
                    Process.bind, Process.map]
                  exact congrArg _ (funext fun v => ih v (once v))
              | nil =>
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
          simp only [Program.retryBody, Channel.run, Numbering.onRole, Process.mapHalt,
            Process.bind, Process.map]
          exact congrArg _ (funext fun n => ih n (once n))

/-- **Where the attempt begins once, the process with its attempt at the number `k` is the
process at the numbering that gives every beginning the number `k`.** So the statements at a
numbering (`projectionAt`) are about what `Program.retry_returns` asks of the attempts. -/
theorem Program.attemptAt_eq_atAttempts (site : Site) (bound k : Nat) {A : Type}
    {p : Program M A} (once : Program.BeginsOnce M site p) :
    (Program.attemptAt M site bound k p).mapHalt Prod.snd =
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
            simp only [Program.attemptAt, Channel.run, Numbering.onRole, here, ite_true,
              Process.bind]
            exact Program.retryBody_eq_run site bound k (once k)
          · simp only [Program.BeginsOnce, here, ite_false] at once
            simp only [Program.attemptAt, Channel.run, Numbering.onRole, here, ite_false,
              Process.mapHalt, Process.bind, Process.map]
            exact congrArg _ (funext fun n => ih n (once n))
      | _ =>
          simp only [Program.BeginsOnce] at once
          simp only [Program.attemptAt, Channel.run, Numbering.onRole, Process.mapHalt,
            Process.bind, Process.map]
          exact congrArg _ (funext fun x => ih x (once x))

end

end Zkc.Core
