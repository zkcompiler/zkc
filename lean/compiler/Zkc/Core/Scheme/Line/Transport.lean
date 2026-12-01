module

public import Zkc.Core.Projection.Channels
public import Zkc.Core.Program.OccurrenceLemmas

@[expose] public section

/-!
The transport of a scheme's proof, as a channel on each of the two roles.

The prover's channel writes: a message to the verifier is handed to the transport and is not
sent, and so is a value that a line above tells. The verifier's channel reads: a message from
the prover is asked of the transport, and a value that a line of the verifier tells is handed
to it. What a transport does with each, at a model, is a `Transport`: a layout that is
read as it comes writes every message and reads it back in order, and one that recovers a
message reads the whole proof first (`Lines.transport` gives both). A told value is known by
its form: a message to nobody at an occurrence that a line added (`Occurrence.addedByLine`),
which no occurrence of a program is. Both channels hand every such value to the transport,
and it goes no further. So what a line above the transport tells is heard whatever the
line's key, and no line names its keys to be heard.

The transport changes no event of the protocol, and what the verifier has read is no function
of the protocol's state, so it is no pair of channels with a law at one effect: what it keeps
is stated about runs, on the list of what it is handed along one
(`Scheme/Line/TransportRuns.lean`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- What a transport does, at a model, with what is written (`W`) and what the verifier has of
the proof (`R`). For the prover: a message to the verifier at its occurrence, and a coin that
the transcript tells, each give what is written after it. For the verifier: the proof opened;
a message from the prover at its occurrence, with what is left; a coin that its transcript
tells, accepted or not; and the end, where a proof that was not read to its end is refused.
Each may stop. -/
structure Transport (W R : Type) where
  write : W → Occurrence → (τ : V.Ty) → M.Val τ → Except Stop W
  tell : W → Occurrence → (τ : V.Ty) → M.Val τ → Except Stop W
  opened : W → Except Stop R
  read : R → Occurrence → (τ : V.Ty) → Except Stop (M.Val τ × R)
  told : R → Occurrence → (τ : V.Ty) → M.Val τ → Except Stop R
  closed : R → Except Stop Unit

variable {M} {W R : Type}

/-- The rest of a clause after a step of a transport: the reply with the state after, or the
step's stop. -/
def Transport.after {S : Sig} {σ A : Type} (step : Except Stop σ) (reply : A) :
    Process S Stop (A × σ) :=
  match step with
  | .ok next => .done (reply, next)
  | .error why => .halt why

/-- **The prover's transport**: a message to the verifier is written and not sent; a value that
a line tells, a message to nobody at an occurrence that a line added, is handed to the
transport, and goes no further. -/
def Transport.writer (p : Transport M W R) (verifier : Role) :
    Channel (RSig M) (RSig M) Stop W where
  clause
    | .give kind getters at_ τ x, w =>
        if verifier ∈ getters then Transport.after (p.write w at_ τ x) ()
        else if getters = [] ∧ at_.addedByLine = true then
          Transport.after (p.tell w at_ τ x) ()
        else .call (.give kind getters at_ τ x) fun u => .done (u, w)
    | .get kind giver at_ τ, w => .call (.get kind giver at_ τ) fun x => .done (x, w)
    | .own kind hearers at_ ins payload τ, w =>
        .call (.own kind hearers at_ ins payload τ) fun v => .done (v, w)
    | .hear kind owner at_ τ, w => .call (.hear kind owner at_ τ) fun v => .done (v, w)
    | .begin at_, w => .call (.begin at_) fun n => .done (n, w)
    | .settle at_, w => .call (.settle at_) fun u => .done (u, w)

/-- **The verifier's transport**: a message from the prover is what the transport reads; a
value that a line tells is handed to the transport, which may refuse it, and goes no
further. -/
def Transport.reader (p : Transport M W R) (prover : Role) :
    Channel (RSig M) (RSig M) Stop R where
  clause
    | .get kind giver at_ τ, r =>
        if giver = prover then
          match p.read r at_ τ with
          | .ok out => .done out
          | .error why => .halt why
        else .call (.get kind giver at_ τ) fun x => .done (x, r)
    | .give kind getters at_ τ x, r =>
        if getters = [] ∧ at_.addedByLine = true then
          Transport.after (p.told r at_ τ x) ()
        else .call (.give kind getters at_ τ x) fun u => .done (u, r)
    | .own kind hearers at_ ins payload τ, r =>
        .call (.own kind hearers at_ ins payload τ) fun v => .done (v, r)
    | .hear kind owner at_ τ, r => .call (.hear kind owner at_ τ) fun v => .done (v, r)
    | .begin at_, r => .call (.begin at_) fun n => .done (n, r)
    | .settle at_, r => .call (.settle at_) fun u => .done (u, r)

/-- The two channels of a transport ask the marks of an attempt below as they are. -/
theorem Transport.writer_marks (p : Transport M W R) (verifier : Role) :
    (p.writer verifier).PassesMarks := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Transport.reader_marks (p : Transport M W R) (prover : Role) :
    (p.reader prover).PassesMarks := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end

end Zkc.Core
