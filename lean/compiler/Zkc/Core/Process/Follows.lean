module

public import Zkc.Core.Process.Process

@[expose] public section

/-!
A process follows an automaton over its effects.

`Process.Follows permitted allowed next onDone onHalt q p`: on every path of permitted replies
from the state `q`, each effect is one that the automaton allows there (`allowed q op`, a
proposition) and moves it by the effect and its reply (`next q op reply`), and a result and a
stop meet conditions of the state reached. A fact about a process that depends on where the
path is (before, inside or after an attempt's body; what was asked so far; what was received)
is such an automaton, and has its sequencing, its map of results, its change of stops and its
iteration from the lemmas here, once; one automaton is followed where another is and the two
agree at one effect (`Process.Follows.simulates`); a condition of the state that each allowed
effect keeps holds where a path ends (`Process.Follows.invariant`); its lifting under a
channel is in `Process/Channel.lean` (`Process.Follows.under`). Two evaluations to a depth
are at the end: a Boolean check with a list of the replies at each effect
(`Process.followsBy`, sound where the list holds every permitted reply), and one path by a
choice of a reply at each effect (`Process.walk`), on which what holds on every path holds
(`Process.Follows.walked`). The automaton of one state that allows the effects that satisfy a
condition is `Process.Each` (`Process/Each.lean`), by definition. Nothing here depends on a
vocabulary.

The allowance is a proposition and not a decision, so a condition that nothing decides (that a
payload is valid in a model) is an automaton. The move reads the reply, so a state can hold
what the process was given: the number of an attempt, a message that it got, a coin that it
heard.
-/

namespace Zkc.Core

variable {S : Sig} {H A B Q : Type}

/-- **On every path of permitted replies, from the state `q`, each effect is one that the
automaton allows there, and the effect and its reply move it; a result and a stop meet
conditions of the state reached.** -/
def Process.Follows (permitted : ∀ op, S.Reply op → Prop) (allowed : Q → S.Op → Prop)
    (next : Q → (op : S.Op) → S.Reply op → Q) (onDone : Q → A → Prop) (onHalt : Q → H → Prop) :
    Q → Process S H A → Prop
  | q, .done a => onDone q a
  | q, .halt why => onHalt q why
  | q, .call op k => allowed q op ∧
      ∀ reply, permitted op reply →
        Process.Follows permitted allowed next onDone onHalt (next q op reply) (k reply)

namespace Process.Follows

variable {permitted : ∀ op, S.Reply op → Prop} {allowed : Q → S.Op → Prop}
  {next : Q → (op : S.Op) → S.Reply op → Q} {onHalt : Q → H → Prop}

/-- Sequencing: the first process's results, at the state that it returns in, are those from
which the rest follows. -/
theorem bind_iff {onDone : Q → B → Prop} (f : A → Process S H B) :
    ∀ (p : Process S H A) (q : Q),
      Process.Follows permitted allowed next onDone onHalt q (p.bind f) ↔
        Process.Follows permitted allowed next
          (fun q' a => Process.Follows permitted allowed next onDone onHalt q' (f a)) onHalt q p
  | .done _, _ => Iff.rfl
  | .halt _, _ => Iff.rfl
  | .call op k, q =>
      and_congr Iff.rfl (forall_congr' fun reply => imp_congr_right fun _ =>
        bind_iff f (k reply) (next q op reply))

/-- Weaker conditions: fewer replies permitted, more effects allowed, and weaker conditions on
the results and the stops. -/
theorem mono {permitted' : ∀ op, S.Reply op → Prop} {allowed' : Q → S.Op → Prop}
    {onDone onDone' : Q → A → Prop} {onHalt' : Q → H → Prop}
    (replies : ∀ op reply, permitted' op reply → permitted op reply)
    (effects : ∀ q op, allowed q op → allowed' q op)
    (done : ∀ q a, onDone q a → onDone' q a) (halt : ∀ q why, onHalt q why → onHalt' q why) :
    ∀ (p : Process S H A) (q : Q), Process.Follows permitted allowed next onDone onHalt q p →
      Process.Follows permitted' allowed' next onDone' onHalt' q p
  | .done a, q, h => done q a h
  | .halt why, q, h => halt q why h
  | .call op k, q, h =>
      ⟨effects q op h.1, fun reply ok =>
        mono replies effects done halt (k reply) _ (h.2 reply (replies op reply ok))⟩

/-- **One automaton from another, at one effect**: where the states of two automata are
related, and at every effect that the first allows the second allows it too and each permitted
reply of the second is one of the first and moves the two to related states, a process that
follows the first follows the second. The lifting under a channel (`Process.Follows.under`,
`Process/Channel.lean`) with no channel; `mono` is this with one state for both. -/
theorem simulates {Q' : Type} {permitted' : ∀ op, S.Reply op → Prop}
    {allowed' : Q' → S.Op → Prop} {next' : Q' → (op : S.Op) → S.Reply op → Q'}
    {onDone : Q → A → Prop} {onDone' : Q' → A → Prop} {onHalt' : Q' → H → Prop}
    (related : Q → Q' → Prop)
    (atEffect : ∀ q q' op, related q q' → allowed q op →
      allowed' q' op ∧ ∀ reply, permitted' op reply →
        permitted op reply ∧ related (next q op reply) (next' q' op reply))
    (done : ∀ q q' a, related q q' → onDone q a → onDone' q' a)
    (halt : ∀ q q' why, related q q' → onHalt q why → onHalt' q' why) :
    ∀ (p : Process S H A) (q : Q) (q' : Q'), related q q' →
      Process.Follows permitted allowed next onDone onHalt q p →
      Process.Follows permitted' allowed' next' onDone' onHalt' q' p
  | .done a, q, q', holds, result => done q q' a holds result
  | .halt why, q, q', holds, stopped => halt q q' why holds stopped
  | .call op k, q, q', holds, follows =>
      ⟨(atEffect q q' op holds follows.1).1, fun reply ok =>
        simulates related atEffect done halt (k reply) _ _
          ((atEffect q q' op holds follows.1).2 reply ok).2
          (follows.2 reply ((atEffect q q' op holds follows.1).2 reply ok).1)⟩

/-- Sequencing: what follows the first part follows from the state that it returns in. -/
theorem bind {onDone : Q → A → Prop} {onDone' : Q → B → Prop} {f : A → Process S H B}
    {p : Process S H A} {q : Q} (first : Process.Follows permitted allowed next onDone onHalt q p)
    (rest : ∀ q' a, onDone q' a → Process.Follows permitted allowed next onDone' onHalt q' (f a)) :
    Process.Follows permitted allowed next onDone' onHalt q (p.bind f) :=
  (bind_iff f p q).mpr
    (mono (fun _ _ ok => ok) (fun _ _ ok => ok) rest (fun _ _ stop => stop) p q first)

/-- A map of the results. -/
theorem map_iff {onDone : Q → B → Prop} (f : A → B) :
    ∀ (p : Process S H A) (q : Q),
      Process.Follows permitted allowed next onDone onHalt q (p.map f) ↔
        Process.Follows permitted allowed next (fun q' a => onDone q' (f a)) onHalt q p
  | .done _, _ => Iff.rfl
  | .halt _, _ => Iff.rfl
  | .call op k, q =>
      and_congr Iff.rfl (forall_congr' fun reply => imp_congr_right fun _ =>
        map_iff f (k reply) (next q op reply))

/-- A change of the stops. -/
theorem mapHalt_iff {H' : Type} {onDone : Q → A → Prop} {onHalt : Q → H' → Prop} (f : H → H') :
    ∀ (p : Process S H A) (q : Q),
      Process.Follows permitted allowed next onDone onHalt q (p.mapHalt f) ↔
        Process.Follows permitted allowed next onDone (fun q' why => onHalt q' (f why)) q p
  | .done _, _ => Iff.rfl
  | .halt _, _ => Iff.rfl
  | .call op k, q =>
      and_congr Iff.rfl (forall_congr' fun reply => imp_congr_right fun _ =>
        mapHalt_iff f (k reply) (next q op reply))

/-- A recovery: the stops are those from which the recovery follows, at the state that the
process stopped in. -/
theorem recover_iff {H' : Type} {onDone : Q → A → Prop} {onHalt : Q → H' → Prop}
    (f : H → Process S H' A) :
    ∀ (p : Process S H A) (q : Q),
      Process.Follows permitted allowed next onDone onHalt q (p.recover f) ↔
        Process.Follows permitted allowed next onDone
          (fun q' why => Process.Follows permitted allowed next onDone onHalt q' (f why)) q p
  | .done _, _ => Iff.rfl
  | .halt _, _ => Iff.rfl
  | .call op k, q =>
      and_congr Iff.rfl (forall_congr' fun reply => imp_congr_right fun _ =>
        recover_iff f (k reply) (next q op reply))

/-- Iteration: an invariant of the state and the value that each step keeps is kept by the
steps from `start`. -/
theorem iterate {inv : Q → A → Prop} {step : Nat → A → Process S H A}
    (kept : ∀ i q a, inv q a → Process.Follows permitted allowed next inv onHalt q (step i a)) :
    ∀ (count start : Nat) (q : Q) (a : A), inv q a →
      Process.Follows permitted allowed next inv onHalt q (Process.iterate count step start a)
  | 0, _, _, _, holds => holds
  | count + 1, start, q, a, holds =>
      bind (kept start q a holds) fun q' b later => iterate kept count (start + 1) q' b later

/-- **An invariant of the automaton's state**: a condition of the state that each allowed
effect keeps, at each permitted reply, holds of the state that a result or a stop is reached
in. A condition on the effects of a path is read off the state that the path ends in by
this. The case of `simulates` in which the second automaton is the first with the condition
beside its state. -/
theorem invariant {onDone : Q → A → Prop} (inv : Q → Prop)
    (keeps : ∀ q op reply, inv q → allowed q op → permitted op reply → inv (next q op reply))
    (p : Process S H A) (q : Q) (holds : inv q)
    (follows : Process.Follows permitted allowed next onDone onHalt q p) :
    Process.Follows permitted allowed next (fun q' a => onDone q' a ∧ inv q')
      (fun q' why => onHalt q' why ∧ inv q') q p :=
  simulates (fun above below => above = below ∧ inv below)
    (fun above _ op related ok => by
      obtain ⟨rfl, kept⟩ := related
      exact ⟨ok, fun reply answered => ⟨answered, rfl, keeps above op reply kept ok answered⟩⟩)
    (fun _ _ _ related done => by obtain ⟨rfl, kept⟩ := related; exact ⟨done, kept⟩)
    (fun _ _ _ related stopped => by obtain ⟨rfl, kept⟩ := related; exact ⟨stopped, kept⟩)
    p q q ⟨rfl, holds⟩ follows

end Process.Follows

/-! ## Evaluations to a depth -/

/-- **A Boolean check that a process follows an automaton, to a depth**, with a list of the
replies at each effect: the effect is allowed, and for each reply of the list the rest
follows, down to a result or a stop that meets its condition. An effect at the depth's end
fails it. -/
def Process.followsBy (replies : (op : S.Op) → List (S.Reply op)) (allowed : Q → S.Op → Bool)
    (next : Q → (op : S.Op) → S.Reply op → Q) (onDone : Q → A → Bool) (onHalt : Q → H → Bool) :
    Process S H A → Nat → Q → Bool
  | .done a, _, q => onDone q a
  | .halt why, _, q => onHalt q why
  | .call _ _, 0, _ => false
  | .call op k, n + 1, q =>
      allowed q op && (replies op).all fun reply =>
        Process.followsBy replies allowed next onDone onHalt (k reply) n (next q op reply)

/-- **Where the check passes, the process follows the automaton**: for replies, an allowance
and conditions on results and stops of which the check's are decisions, where the list at an
allowed effect holds every permitted reply. -/
theorem Process.followsBy_sound {permitted : ∀ op, S.Reply op → Prop}
    {allowedP : Q → S.Op → Prop} {onDoneP : Q → A → Prop} {onHaltP : Q → H → Prop}
    {replies : (op : S.Op) → List (S.Reply op)} {allowed : Q → S.Op → Bool}
    {next : Q → (op : S.Op) → S.Reply op → Q} {onDone : Q → A → Bool} {onHalt : Q → H → Bool}
    (enumerated : ∀ q op, allowed q op = true →
      ∀ reply, permitted op reply → reply ∈ replies op)
    (allows : ∀ q op, allowed q op = true → allowedP q op)
    (done : ∀ q a, onDone q a = true → onDoneP q a)
    (halt : ∀ q why, onHalt q why = true → onHaltP q why) :
    ∀ (p : Process S H A) (n : Nat) (q : Q),
      Process.followsBy replies allowed next onDone onHalt p n q = true →
        Process.Follows permitted allowedP next onDoneP onHaltP q p
  | .done a, _, q, ok => done q a ok
  | .halt why, _, q, ok => halt q why ok
  | .call _ _, 0, _, ok => nomatch ok
  | .call op k, n + 1, q, ok => by
      simp only [Process.followsBy, Bool.and_eq_true, List.all_eq_true] at ok
      exact ⟨allows q op ok.1, fun reply permittedReply =>
        Process.followsBy_sound enumerated allows done halt (k reply) n _
          (ok.2 reply (enumerated q op ok.1 reply permittedReply))⟩

/-- **One path of a process, to a depth**, by a choice of a reply at each effect: the state
that the automaton's moves reach and how the path ends, with a result or with a stop, where
it ends within the depth and every effect on it has a chosen reply. -/
def Process.walk (choose : (op : S.Op) → Option (S.Reply op))
    (next : Q → (op : S.Op) → S.Reply op → Q) :
    Process S H A → Nat → Q → Option (Q × Except H A)
  | .done a, _, q => some (q, .ok a)
  | .halt why, _, q => some (q, .error why)
  | .call _ _, 0, _ => none
  | .call op k, n + 1, q =>
      match choose op with
      | some reply => Process.walk choose next (k reply) n (next q op reply)
      | none => none

/-- **What holds on every path holds on a walked one**: a process that follows an automaton
meets, at the state that a path of permitted chosen replies reaches, the result's condition
where the path returns and the stop's where it stops. A property on every path is refuted by
one such path. -/
theorem Process.Follows.walked {permitted : ∀ op, S.Reply op → Prop}
    {allowed : Q → S.Op → Prop} {next : Q → (op : S.Op) → S.Reply op → Q}
    {onDone : Q → A → Prop} {onHalt : Q → H → Prop}
    {choose : (op : S.Op) → Option (S.Reply op)}
    (chosen : ∀ op reply, choose op = some reply → permitted op reply) :
    ∀ (p : Process S H A) (n : Nat) (q : Q),
      Process.Follows permitted allowed next onDone onHalt q p →
      ∀ out, Process.walk choose next p n q = some out →
        match out.2 with
        | .ok a => onDone out.1 a
        | .error why => onHalt out.1 why
  | .done a, _, q, result, out, walked => by
      cases walked
      exact result
  | .halt why, _, q, stopped, out, walked => by
      cases walked
      exact stopped
  | .call _ _, 0, _, _, _, walked => nomatch walked
  | .call op k, n + 1, q, follows, out, walked => by
      simp only [Process.walk] at walked
      cases picked : choose op with
      | none => rw [picked] at walked; cases walked
      | some reply =>
          rw [picked] at walked
          exact Process.Follows.walked chosen (k reply) n _
            (follows.2 reply (chosen op reply picked)) out walked

end Zkc.Core
