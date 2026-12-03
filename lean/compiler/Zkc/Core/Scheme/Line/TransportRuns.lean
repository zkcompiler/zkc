module

public import Zkc.Core.Scheme.Line.Transport
public import Zkc.Core.Process.Paths

@[expose] public section

/-!
The transport along a run.

What the transport is handed along a run of a role is a list: the messages of the prover to
the verifier and the values that a line tells, in the order of the run (`Transport.Wire`).
The prover's steps have one (`Transport.wireOfWriter`), and so have the verifier's
(`Transport.wireOfReader`, where a message is one that the verifier gets from the prover, with
the value that it got). What the writer holds after a run is one fold of the transport over
that list (`Transport.writes`), and what the reader needs of a run is one relation over it
(`Transport.Reads`: each message read is the value of the list, each told value accepted).
The two wires of one run are two lists: their messages are the same, and each role tells a
coin at its own occurrence, under its own key of the telling line. `Transport.Carries` is
about the two.

A role under the writer returns where the role returns and the fold is defined, with what the
fold holds (`Transport.writer_returns`), and stops where the role stops and the fold is
defined (`Transport.writer_stopped`); a role under the reader returns where the role
returns and the transport reads its list (`Transport.reader_returns`). Both are for every
transport, from what a channel carries along a path (`Channel.run_returned`), and say nothing
of a layout.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V} {W R : Type}

/-- What a transport is handed at one step: a message of the prover to the verifier, or a
value that a line tells, at its occurrence. -/
inductive Transport.Entry (M : Model V) where
  | message (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ)
  | told (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ)

/-- What a transport is handed along a run, in the run's order. -/
abbrev Transport.Wire (M : Model V) : Type := List (Transport.Entry M)

/-- **What the writer holds after a wire**: each message written, each told value handed on. -/
def Transport.writes (p : Transport M W R) : W → Transport.Wire M → Except Stop W
  | w, [] => .ok w
  | w, .message at_ τ x :: rest =>
      match p.write w at_ τ x with
      | .ok next => p.writes next rest
      | .error why => .error why
  | w, .told at_ τ x :: rest =>
      match p.tell w at_ τ x with
      | .ok next => p.writes next rest
      | .error why => .error why

/-- **The transport reads a wire**: each message that it reads is the wire's value, and each
told value is accepted. -/
def Transport.Reads (p : Transport M W R) : R → Transport.Wire M → R → Prop
  | r, [], last => r = last
  | r, .message at_ τ x :: rest, last =>
      ∃ next, p.read r at_ τ = .ok (x, next) ∧ p.Reads next rest last
  | r, .told at_ τ x :: rest, last =>
      ∃ next, p.told r at_ τ x = .ok next ∧ p.Reads next rest last

/-- The wire of the prover's steps: its messages to the verifier and the values that a line
told, a message to nobody at an occurrence that a line added. -/
def Transport.wireOfWriter (verifier : Role) : List (Process.Step (RSig M)) → Transport.Wire M
  | [] => []
  | ⟨.give _ getters at_ τ x, _⟩ :: rest =>
      if verifier ∈ getters then .message at_ τ x :: Transport.wireOfWriter verifier rest
      else if getters = [] ∧ at_.addedByLine = true then
        .told at_ τ x :: Transport.wireOfWriter verifier rest
      else Transport.wireOfWriter verifier rest
  | _ :: rest => Transport.wireOfWriter verifier rest

/-- The steps that the writer asks below: every step but a message to the verifier and a told
value. -/
def Transport.belowWriter (verifier : Role) :
    List (Process.Step (RSig M)) → List (Process.Step (RSig M))
  | [] => []
  | ⟨.give kind getters at_ τ x, u⟩ :: rest =>
      if verifier ∈ getters then Transport.belowWriter verifier rest
      else if getters = [] ∧ at_.addedByLine = true then Transport.belowWriter verifier rest
      else ⟨.give kind getters at_ τ x, u⟩ :: Transport.belowWriter verifier rest
  | step :: rest => step :: Transport.belowWriter verifier rest

/-- The wire of the verifier's steps: the messages that it got from the prover, each with the
value that it got, and the values that a line of its told. -/
def Transport.wireOfReader (prover : Role) : List (Process.Step (RSig M)) → Transport.Wire M
  | [] => []
  | ⟨.get _ giver at_ τ, x⟩ :: rest =>
      if giver = prover then .message at_ τ x :: Transport.wireOfReader prover rest
      else Transport.wireOfReader prover rest
  | ⟨.give _ getters at_ τ x, _⟩ :: rest =>
      if getters = [] ∧ at_.addedByLine = true then
        .told at_ τ x :: Transport.wireOfReader prover rest
      else Transport.wireOfReader prover rest
  | _ :: rest => Transport.wireOfReader prover rest

/-- The steps that the reader asks below: every step but a message from the prover and a told
value. -/
def Transport.belowReader (prover : Role) :
    List (Process.Step (RSig M)) → List (Process.Step (RSig M))
  | [] => []
  | ⟨.get kind giver at_ τ, x⟩ :: rest =>
      if giver = prover then Transport.belowReader prover rest
      else ⟨.get kind giver at_ τ, x⟩ :: Transport.belowReader prover rest
  | ⟨.give kind getters at_ τ x, u⟩ :: rest =>
      if getters = [] ∧ at_.addedByLine = true then Transport.belowReader prover rest
      else ⟨.give kind getters at_ τ x, u⟩ :: Transport.belowReader prover rest
  | step :: rest => step :: Transport.belowReader prover rest

/-- One step that a channel asks below as it is. -/
theorem Channel.Carried.pass {σ : Type} (c : Channel (RSig M) (RSig M) Stop σ) {op : ROp M}
    {reply : (RSig M).Reply op} {s s' : σ} {upper lower : List (Process.Step (RSig M))}
    (passes : c.clause op s = .call op fun r => .done (r, s))
    (rest : Channel.Carried c s upper lower s') :
    Channel.Carried c s (⟨op, reply⟩ :: upper) (⟨op, reply⟩ :: lower) s' := by
  have step : Process.Path (c.clause op s) [⟨op, reply⟩] (.returned (reply, s)) := by
    rw [passes]; exact .step .done
  exact .cons step rest

/-- **What the writer carries along the steps above it is the fold over their wire.** -/
theorem Transport.writer_carried (p : Transport M W R) (verifier : Role) :
    ∀ (upper : List (Process.Step (RSig M))) (w last : W),
      p.writes w (Transport.wireOfWriter verifier upper) = .ok last →
        Channel.Carried (p.writer verifier) w upper (Transport.belowWriter verifier upper) last
  | [], w, last, fold => by
      cases fold; exact .nil
  | ⟨op, reply⟩ :: rest, w, last, fold => by
      cases op with
      | give kind getters at_ τ x =>
          simp only [Transport.wireOfWriter, Transport.belowWriter] at fold ⊢
          by_cases toVerifier : verifier ∈ getters
          · rw [ite_eq_left toVerifier] at fold ⊢
            simp only [Transport.writes] at fold
            cases written : p.write w at_ τ x with
            | error why => rw [written] at fold; cases fold
            | ok next =>
                rw [written] at fold
                have step : Process.Path ((p.writer verifier).clause (.give kind getters at_ τ x) w)
                    [] (.returned (reply, next)) := by
                  show Process.Path (if verifier ∈ getters then _ else _) [] _
                  rw [ite_eq_left toVerifier, written]; exact .done
                exact .cons step (Transport.writer_carried p verifier rest next last fold)
          · rw [ite_eq_right toVerifier] at fold ⊢
            by_cases told : getters = [] ∧ at_.addedByLine = true
            · rw [ite_eq_left told] at fold ⊢
              simp only [Transport.writes] at fold
              cases handed : p.tell w at_ τ x with
              | error why => rw [handed] at fold; cases fold
              | ok next =>
                  rw [handed] at fold
                  have step : Process.Path
                      ((p.writer verifier).clause (.give kind getters at_ τ x) w)
                      [] (.returned (reply, next)) := by
                    show Process.Path (if verifier ∈ getters then _ else _) [] _
                    rw [ite_eq_right toVerifier, ite_eq_left told, handed]; exact .done
                  exact .cons step (Transport.writer_carried p verifier rest next last fold)
            · rw [ite_eq_right told] at fold ⊢
              refine Channel.Carried.pass _ ?_
                (Transport.writer_carried p verifier rest w last fold)
              show (if verifier ∈ getters then _ else _) = _
              rw [ite_eq_right toVerifier, ite_eq_right told]
      | get kind giver at_ τ =>
          exact Channel.Carried.pass _ rfl (Transport.writer_carried p verifier rest w last fold)
      | own kind hearers at_ ins payload τ =>
          exact Channel.Carried.pass _ rfl (Transport.writer_carried p verifier rest w last fold)
      | hear kind owner at_ τ =>
          exact Channel.Carried.pass _ rfl (Transport.writer_carried p verifier rest w last fold)
      | «begin» at_ =>
          exact Channel.Carried.pass _ rfl (Transport.writer_carried p verifier rest w last fold)
      | settle at_ =>
          exact Channel.Carried.pass _ rfl (Transport.writer_carried p verifier rest w last fold)

/-- **A role under the writer**: a returning path of the role above, with the fold over its
wire defined, is a returning path of the role under the writer, with what the fold holds. -/
theorem Transport.writer_returns (p : Transport M W R) (verifier : Role) {A : Type}
    {q : Program M A} {upper : List (Process.Step (RSig M))} {a : A} {w last : W}
    (path : Process.Path q upper (.returned a))
    (fold : p.writes w (Transport.wireOfWriter verifier upper) = .ok last) :
    Process.Path ((p.writer verifier).run q w) (Transport.belowWriter verifier upper)
      (.returned (a, last)) :=
  (Channel.run_returned _ q).mpr ⟨upper, path, Transport.writer_carried p verifier upper w last fold⟩

/-- **A role under the writer, on a path that stops**: a path of the role above that ends in
a stop, with the fold over its wire defined, is a path of the role under the writer to that
stop. The writer stops nothing of its own there: each of its writes along the path is
defined. -/
theorem Transport.writer_stopped (p : Transport M W R) (verifier : Role) {A : Type}
    {q : Program M A} {upper : List (Process.Step (RSig M))} {why : Stop} {w last : W}
    (path : Process.Path q upper (.stopped why))
    (fold : p.writes w (Transport.wireOfWriter verifier upper) = .ok last) :
    Process.Path ((p.writer verifier).run q w) (Transport.belowWriter verifier upper)
      (.stopped why) :=
  (Channel.run_stopped _ q).mpr
    (.inl ⟨upper, last, path, Transport.writer_carried p verifier upper w last fold⟩)

/-- **What the reader carries along the steps above it**, where the transport reads their
wire. -/
theorem Transport.reader_carried (p : Transport M W R) (prover : Role) :
    ∀ (upper : List (Process.Step (RSig M))) (r last : R),
      p.Reads r (Transport.wireOfReader prover upper) last →
        Channel.Carried (p.reader prover) r upper (Transport.belowReader prover upper) last
  | [], r, last, reads => by
      cases reads; exact .nil
  | ⟨op, reply⟩ :: rest, r, last, reads => by
      cases op with
      | get kind giver at_ τ =>
          simp only [Transport.wireOfReader, Transport.belowReader] at reads ⊢
          by_cases fromProver : giver = prover
          · rw [ite_eq_left fromProver] at reads ⊢
            obtain ⟨next, read, more⟩ := reads
            have step : Process.Path ((p.reader prover).clause (.get kind giver at_ τ) r)
                [] (.returned (reply, next)) := by
              show Process.Path (if giver = prover then _ else _) [] _
              rw [ite_eq_left fromProver, read]; exact .done
            exact .cons step (Transport.reader_carried p prover rest next last more)
          · rw [ite_eq_right fromProver] at reads ⊢
            refine Channel.Carried.pass _ ?_ (Transport.reader_carried p prover rest r last reads)
            show (if giver = prover then _ else _) = _
            rw [ite_eq_right fromProver]
      | give kind getters at_ τ x =>
          simp only [Transport.wireOfReader, Transport.belowReader] at reads ⊢
          by_cases told : getters = [] ∧ at_.addedByLine = true
          · rw [ite_eq_left told] at reads ⊢
            obtain ⟨next, accepted, more⟩ := reads
            have step : Process.Path ((p.reader prover).clause (.give kind getters at_ τ x) r)
                [] (.returned (reply, next)) := by
              show Process.Path (if getters = [] ∧ at_.addedByLine = true then _ else _) [] _
              rw [ite_eq_left told, accepted]; exact .done
            exact .cons step (Transport.reader_carried p prover rest next last more)
          · rw [ite_eq_right told] at reads ⊢
            refine Channel.Carried.pass _ ?_ (Transport.reader_carried p prover rest r last reads)
            show (if getters = [] ∧ at_.addedByLine = true then _ else _) = _
            rw [ite_eq_right told]
      | own kind hearers at_ ins payload τ =>
          exact Channel.Carried.pass _ rfl (Transport.reader_carried p prover rest r last reads)
      | hear kind owner at_ τ =>
          exact Channel.Carried.pass _ rfl (Transport.reader_carried p prover rest r last reads)
      | «begin» at_ =>
          exact Channel.Carried.pass _ rfl (Transport.reader_carried p prover rest r last reads)
      | settle at_ =>
          exact Channel.Carried.pass _ rfl (Transport.reader_carried p prover rest r last reads)

/-- **A role under the reader**: a returning path of the role above whose wire the transport
reads is a returning path of the role under the reader. -/
theorem Transport.reader_returns (p : Transport M W R) (prover : Role) {A : Type}
    {q : Program M A} {upper : List (Process.Step (RSig M))} {a : A} {r last : R}
    (path : Process.Path q upper (.returned a))
    (reads : p.Reads r (Transport.wireOfReader prover upper) last) :
    Process.Path ((p.reader prover).run q r) (Transport.belowReader prover upper)
      (.returned (a, last)) :=
  (Channel.run_returned _ q).mpr ⟨upper, path, Transport.reader_carried p prover upper r last reads⟩

/-- **A transport carries what was sent as what is received**: what the writer holds after the
wire that was sent, from a state, opens; the transport reads the wire that is received from
what it opened, message by message its values and every told value accepted; and what is left
closes. The two wires are the prover's and the verifier's of one run: they have the same
messages, and each role tells a coin at its own occurrence, so they are two lists. A layout
meets this for the wires of a scheme's runs. -/
def Transport.Carries (p : Transport M W R) (start : W) (sent received : Transport.Wire M) :
    Prop :=
  ∀ written, p.writes start sent = .ok written →
    ∃ opened last, p.opened written = .ok opened ∧ p.Reads opened received last ∧
      p.closed last = .ok ()

/-- A transport that carries a wire as itself carries it as every wire that it reads where it
reads that one. -/
theorem Transport.Carries.as (p : Transport M W R) {start : W}
    {sent received : Transport.Wire M} (own : p.Carries start sent sent)
    (reads : ∀ r last, p.Reads r sent last → p.Reads r received last) :
    p.Carries start sent received := fun written fold => by
  obtain ⟨opened, last, opens, read, closes⟩ := own written fold
  exact ⟨opened, last, opens, reads opened last read, closes⟩

end

end Zkc.Core
