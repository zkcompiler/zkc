module

public import Zkc.Core.Process.Follows

@[expose] public section

/-!
What is given at each effect of a process.

`Process.Each permitted here onDone onHalt`: on every path of permitted replies, each effect
satisfies `here`, a result `onDone` and a stop `onHalt`. It is the automaton of one state that
allows the effects that satisfy `here` (`Process.Follows`), by definition, and its rules of
sequencing, a map of the results, a change of the stops, a recovery, weakening and iteration
are the automaton's. It is `Process.Every` with a condition on the effects
(`Process.Each.iff_every`). A condition on the permitted replies of an effect ("every permitted
reply here is such") is a condition on the effect, so there is no second one. The conditions
on a role's process under its lines are stated with it. A process whose effects an automaton
leaves where it is follows that automaton from any state and ends in it
(`Process.Each.followsAt`); it follows every automaton that allows its effects, whatever the
moves (`Process.Each.follows`); and an automaton that it follows may ask the condition of each
effect too (`Process.Follows.withEach`). Nothing here depends on a vocabulary.
-/

namespace Zkc.Core

variable {S : Sig} {H A B : Type}

/-- On every path of permitted replies, each effect satisfies `here`, what the process returns
satisfies `onDone`, and how it stops satisfies `onHalt`: the automaton of one state. -/
def Process.Each (permitted : ∀ op, S.Reply op → Prop) (here : S.Op → Prop)
    (onDone : A → Prop) (onHalt : H → Prop) (p : Process S H A) : Prop :=
  Process.Follows permitted (fun (_ : Unit) => here) (fun _ _ _ => ()) (fun _ => onDone)
    (fun _ => onHalt) () p

namespace Process.Each

variable {permitted : ∀ op, S.Reply op → Prop} {here : S.Op → Prop} {onHalt : H → Prop}

/-- At a result: its condition. -/
theorem done_iff {onDone : A → Prop} {a : A} :
    (Process.done a : Process S H A).Each permitted here onDone onHalt ↔ onDone a := Iff.rfl

/-- At a stop: its condition. -/
theorem halt_iff {onDone : A → Prop} {why : H} :
    (Process.halt why : Process S H A).Each permitted here onDone onHalt ↔ onHalt why := Iff.rfl

/-- At an effect: its condition, and the rest for every permitted reply. -/
theorem call_iff {onDone : A → Prop} {op : S.Op} {k : S.Reply op → Process S H A} :
    (Process.call op k).Each permitted here onDone onHalt ↔
      here op ∧ ∀ reply, permitted op reply → (k reply).Each permitted here onDone onHalt :=
  Iff.rfl

/-- With no condition on an effect it is `Process.Every`. -/
theorem iff_every {onDone : A → Prop} :
    ∀ p : Process S H A,
      p.Each permitted (fun _ => True) onDone onHalt ↔ p.Every permitted onDone onHalt
  | .done _ => Iff.rfl
  | .halt _ => Iff.rfl
  | .call _ k =>
      ⟨fun each reply allowed => (iff_every (k reply)).mp (each.2 reply allowed),
       fun every => ⟨trivial, fun reply allowed => (iff_every (k reply)).mpr (every reply allowed)⟩⟩

/-- The results and the stops alone. -/
theorem every {onDone : A → Prop} :
    ∀ {p : Process S H A}, p.Each permitted here onDone onHalt → p.Every permitted onDone onHalt
  | .done _, result => result
  | .halt _, stopped => stopped
  | .call _ _, each => fun reply allowed => every (each.2 reply allowed)

/-- From the results and the stops alone, with no condition on an effect. -/
theorem of_every {onDone : A → Prop} {p : Process S H A}
    (h : p.Every permitted onDone onHalt) : p.Each permitted (fun _ => True) onDone onHalt :=
  (iff_every p).mpr h

/-- Sequencing: the first process's results are those from which the rest holds. -/
theorem bind_iff {onDone : B → Prop} (p : Process S H A) (f : A → Process S H B) :
    (p.bind f).Each permitted here onDone onHalt ↔
      p.Each permitted here (fun a => (f a).Each permitted here onDone onHalt) onHalt :=
  Process.Follows.bind_iff f p ()

/-- Weakening, of the permitted replies too: fewer replies are permitted, and more is allowed
at an effect, a result and a stop. -/
theorem mono {permitted' : ∀ op, S.Reply op → Prop} {here' : S.Op → Prop}
    {onDone onDone' : A → Prop} {onHalt' : H → Prop}
    (replies : ∀ op reply, permitted' op reply → permitted op reply)
    (effects : ∀ op, here op → here' op) (results : ∀ a, onDone a → onDone' a)
    (stops : ∀ why, onHalt why → onHalt' why) {p : Process S H A}
    (each : p.Each permitted here onDone onHalt) : p.Each permitted' here' onDone' onHalt' :=
  Process.Follows.mono replies (fun _ => effects) (fun _ => results) (fun _ => stops) p () each

theorem bind {onDone : A → Prop} {onDone' : B → Prop} {p : Process S H A}
    {f : A → Process S H B} (first : p.Each permitted here onDone onHalt)
    (rest : ∀ a, onDone a → (f a).Each permitted here onDone' onHalt) :
    (p.bind f).Each permitted here onDone' onHalt :=
  Process.Follows.bind first fun _ => rest

/-- A map of the results. -/
theorem map_iff {onDone : B → Prop} (f : A → B) (p : Process S H A) :
    (p.map f).Each permitted here onDone onHalt ↔
      p.Each permitted here (fun a => onDone (f a)) onHalt :=
  Process.Follows.map_iff f p ()

theorem map {onDone : B → Prop} (f : A → B) {p : Process S H A}
    (h : p.Each permitted here (fun a => onDone (f a)) onHalt) :
    (p.map f).Each permitted here onDone onHalt :=
  (map_iff f p).mpr h

/-- A change of the stops. -/
theorem mapHalt_iff {H' : Type} {onDone : A → Prop} {onHalt : H' → Prop} (f : H → H')
    (p : Process S H A) :
    (p.mapHalt f).Each permitted here onDone onHalt ↔
      p.Each permitted here onDone (fun why => onHalt (f why)) :=
  Process.Follows.mapHalt_iff f p ()

/-- A recovery from the stops: the stops of the process are those from which the recovery
holds. -/
theorem recover_iff {H' : Type} {onDone : A → Prop} {onHalt : H' → Prop}
    (p : Process S H A) (f : H → Process S H' A) :
    (p.recover f).Each permitted here onDone onHalt ↔
      p.Each permitted here onDone (fun why => (f why).Each permitted here onDone onHalt) :=
  Process.Follows.recover_iff f p ()

theorem and {here' : S.Op → Prop} {onDone onDone' : A → Prop} {onHalt' : H → Prop} :
    ∀ {p : Process S H A}, p.Each permitted here onDone onHalt →
      p.Each permitted here' onDone' onHalt' →
      p.Each permitted (fun op => here op ∧ here' op) (fun a => onDone a ∧ onDone' a)
        (fun why => onHalt why ∧ onHalt' why)
  | .done _, first, second => ⟨first, second⟩
  | .halt _, first, second => ⟨first, second⟩
  | .call _ _, first, second =>
      ⟨⟨first.1, second.1⟩, fun reply allowed => and (first.2 reply allowed) (second.2 reply allowed)⟩

/-- **With an automaton of any state**: a process whose effects satisfy `here` follows the
automaton that allows those effects at every state, whatever its moves. The case of
`Process.Follows.simulates` in which nothing relates the two states. -/
theorem follows {Q : Type} (next : Q → (op : S.Op) → S.Reply op → Q) {onDone : A → Prop}
    (p : Process S H A) (q : Q) (each : p.Each permitted here onDone onHalt) :
    Process.Follows permitted (fun _ => here) next (fun _ => onDone) (fun _ => onHalt) q p :=
  Process.Follows.simulates (allowed := fun (_ : Unit) => here) (next := fun _ _ _ => ())
    (onDone := fun _ => onDone) (onHalt := fun _ => onHalt) (fun _ _ => True)
    (fun _ _ _ _ ok => ⟨ok, fun _ answered => ⟨answered, trivial⟩⟩) (fun _ _ _ _ done => done)
    (fun _ _ _ _ stopped => stopped) p () q trivial each

/-- **An automaton with a condition on each effect**: a process that follows an automaton and
whose every effect, on every path of the same replies, satisfies a condition follows the
automaton that allows an effect where both hold. -/
theorem _root_.Zkc.Core.Process.Follows.withEach {Q : Type} {allowed : Q → S.Op → Prop}
    {next : Q → (op : S.Op) → S.Reply op → Q} {onDone : Q → A → Prop} {onStop : Q → H → Prop}
    {also : S.Op → Prop} :
    ∀ (p : Process S H A) (q : Q), Process.Follows permitted allowed next onDone onStop q p →
      p.Each permitted also (fun _ => True) (fun _ => True) →
      Process.Follows permitted (fun q op => allowed q op ∧ also op) next onDone onStop q p
  | .done _, _, result, _ => result
  | .halt _, _, stopped, _ => stopped
  | .call _ k, _, follows, each =>
      ⟨⟨follows.1, each.1⟩, fun reply ok =>
        Process.Follows.withEach (k reply) _ (follows.2 reply ok) (each.2 reply ok)⟩

/-- A loop: an invariant that each iteration keeps. -/
theorem iterate {inv : A → Prop} {step : Nat → A → Process S H A}
    (each : ∀ i a, inv a → (step i a).Each permitted here inv onHalt) :
    ∀ n i a, inv a → (Process.iterate n step i a).Each permitted here inv onHalt :=
  fun n i a holds => Process.Follows.iterate (fun i _ a => each i a) n i () a holds

/-- **Under an automaton that each such effect leaves where it is**: where every effect that
satisfies `here` is allowed at the state `q` and leaves it there, a process whose effects
satisfy `here` follows the automaton from `q` and ends in `q`. What a process does beside what
an automaton reads (a computation's requests, between two events that it counts) is put into a
sequence with this. -/
theorem followsAt {Q : Type} {allowed : Q → S.Op → Prop}
    {next : Q → (op : S.Op) → S.Reply op → Q} {onDone : A → Prop} (q : Q)
    (quiet : ∀ op, here op → allowed q op ∧ ∀ reply, next q op reply = q) :
    ∀ (p : Process S H A), p.Each permitted here onDone onHalt →
      Process.Follows permitted allowed next (fun q' a => q' = q ∧ onDone a)
        (fun _ why => onHalt why) q p
  | .done _, result => ⟨rfl, result⟩
  | .halt _, stopped => stopped
  | .call op k, each =>
      ⟨(quiet op each.1).1, fun reply ok => by
        rw [(quiet op each.1).2 reply]
        exact followsAt q quiet (k reply) (each.2 reply ok)⟩

end Process.Each

end Zkc.Core
