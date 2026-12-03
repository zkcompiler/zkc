module

public import Zkc.Core.Projection.AtAttempt
public import Zkc.Core.Projection.Channels

@[expose] public section

/-!
A channel of the protocol's events, under a numbering of a role's attempts.

A numbering answers the beginnings of a role's attempts at a site and moves the role's
private coins of a body under the frame of the attempt's number (`Numbering.onProtocol`). A
channel of events lets those coins through (`Channel.LetsCoinsThrough`) when it asks each of
them below as it is, at every occurrence, and the clause of every other event asks none. Such
a channel commutes with the numbering, on a process with marks and from every state of both
(`Channel.LetsCoinsThrough.run_numbering`): the numbering moves only what the channel asks as
it is, and the channel changes only what the numbering passes. So a protocol under such a
channel, at a number of the attempt, is the protocol at that number under the channel
(`Channel.LetsCoinsThrough.atAttemptsFrom`). A line of a scheme that derives the verifier's
coins is such a channel for the prover's attempts. The role's side is
`Channel.LetsAttemptsThrough` (`World/AttemptsThrough.lean`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

/-- A value that a numbering of a role's attempts moves: a coin of the role's that nobody
hears. -/
def GOp.movedBy (owner : Role) : GOp M → Bool
  | .given (.coin _) o [] _ _ _ _ => decide (o = owner)
  | _ => false

/-- A process of events that asks no value that a numbering of the role's attempts moves. -/
abbrev Protocol.AsksNoMoved (owner : Role) {H A : Type} (q : Process (GSig M) H A) : Prop :=
  q.Each (fun _ _ => True) (fun op => GOp.movedBy owner op = false) (fun _ => True)
    (fun _ => True)

/-- **A channel of events lets a role's private coins through**: a coin of the role's that
nobody hears is asked below as it is, at every occurrence, and the clause of every other event
asks none. -/
structure Channel.LetsCoinsThrough {σ : Type}
    (G : Channel (GSig M) (GSig M) (List Role × Stop) σ) (owner : Role) : Prop where
  coins : ∀ law at_ ins (payload : HList M.Val ins) τ s,
    G.clause (.given (.coin law) owner [] at_ ins payload τ) s =
      .call (.given (.coin law) owner [] at_ ins payload τ) fun v => .done (v, s)
  others : ∀ op s, GOp.movedBy owner op = false → Protocol.AsksNoMoved owner (G.clause op s)

/-- A numbering asks every event that it does not move below as it is. -/
theorem Numbering.onProtocol_other (site : Site) (owner : Role) (ν : Occurrence → Nat) :
    ∀ (op : GOp M) (inside : Option Nat), GOp.movedBy owner op = false →
      (Numbering.onProtocol M site owner ν).clause (.event op) inside =
        .call (.event op) fun x => .done (x, inside)
  | .flow .., _, _ => rfl
  | .given (.request _) o hearers at_ ins payload τ, inside, _ => by
      by_cases mine : o = owner
      · cases inside <;> cases hearers <;> simp [Numbering.onProtocol, mine, Numbering.occurrence,
          GivenKind.occurrenceUnder]
      · simp [Numbering.onProtocol, mine]
  | .given (.coin _) o (_ :: _) at_ ins payload τ, inside, _ => by
      by_cases mine : o = owner
      · cases inside <;> simp [Numbering.onProtocol, mine, Numbering.occurrence,
          GivenKind.occurrenceUnder]
      · simp [Numbering.onProtocol, mine]
  | .given (.coin _) o [] at_ ins payload τ, inside, other => by
      have mine : o ≠ owner := by
        intro same
        simp [GOp.movedBy, same] at other
      simp [Numbering.onProtocol, mine]

/-- So a process of events that asks no moved value is itself under a numbering. -/
theorem Numbering.run_ofProtocol (site : Site) (owner : Role) (ν : Occurrence → Nat)
    (inside : Option Nat) {A : Type} :
    ∀ {q : Protocol M A}, Protocol.AsksNoMoved owner q →
      (Numbering.onProtocol M site owner ν).run (Marked.ofProtocol M q) inside =
        (Marked.ofProtocol M q).map fun a => (a, inside)
  | .done _, _ => rfl
  | .halt _, _ => rfl
  | .call op k, ⟨here, later⟩ => by
      simp only [Marked.ofProtocol, Channel.run, Numbering.onProtocol_other site owner ν op inside
        here, Process.bind, Process.map]
      exact congrArg _ (funext fun x =>
        Numbering.run_ofProtocol site owner ν inside (later x trivial))

variable {σ : Type} {G : Channel (GSig M) (GSig M) (List Role × Stop) σ} {owner : Role}

/-- **A channel of events that lets a role's private coins through commutes with a numbering
of the role's attempts**, on a process with marks, from every state of both. -/
theorem Channel.LetsCoinsThrough.run_numbering (through : G.LetsCoinsThrough owner)
    (site : Site) (ν : Occurrence → Nat) {A : Type} (p : Marked M A) :
    ∀ (s : σ) (inside : Option Nat),
      ((Numbering.onProtocol M site owner ν).run (G.marked.run p s) inside).map
          (fun out => ((out.1.1, out.2), out.1.2)) =
        G.marked.run ((Numbering.onProtocol M site owner ν).run p inside) s := by
  induction p with
  | done a => intro s inside; rfl
  | halt why => intro s inside; rfl
  | call op k ih =>
      intro s inside
      cases op with
      | «begin» o at_ =>
          by_cases numbered : inside.isNone ∧ o = owner ∧ at_.site = site
          · simp only [Channel.run, Channel.marked, Numbering.onProtocol, numbered, and_self,
              ite_true, Process.bind]
            exact ih _ s _
          · simp only [Channel.run, Channel.marked, Numbering.onProtocol, numbered, ite_false,
              Process.bind, Process.map]
            exact congrArg _ (funext fun n => ih n s inside)
      | settle o at_ =>
          by_cases closes : inside.isSome ∧ o = owner ∧ at_.site = site
          · simp only [Channel.run, Channel.marked, Numbering.onProtocol, closes, and_self,
              ite_true, Process.bind]
            exact ih _ s _
          · simp only [Channel.run, Channel.marked, Numbering.onProtocol, closes, ite_false,
              Process.bind, Process.map]
            exact congrArg _ (funext fun u => ih u s inside)
      | event op =>
          cases moved : GOp.movedBy owner op with
          | true =>
              cases op with
              | flow => exact nomatch moved
              | given kind o hearers at_ ins payload τ =>
                  cases kind with
                  | request => exact nomatch moved
                  | coin law =>
                      cases hearers with
                      | cons => exact nomatch moved
                      | nil =>
                          have mine : o = owner := by simpa [GOp.movedBy] using moved
                          subst mine
                          simp only [Channel.run, Channel.marked, Numbering.onProtocol,
                            through.coins, Marked.ofProtocol, Process.bind, Process.map]
                          exact congrArg _ (funext fun v => ih v s inside)
          | false =>
              simp only [Channel.run, Channel.marked,
                Numbering.onProtocol_other site owner ν op inside moved, Process.bind]
              rw [Channel.run_bind,
                Numbering.run_ofProtocol site owner ν inside (through.others op s moved),
                Process.bind_map, Process.map_bind]
              exact congrArg _ (funext fun out => ih out.1 out.2 inside)

/-- **The process under the channel, at a numbering of the role's attempts, is the process at
the numbering under the channel**, with every other mark resolved as the protocol as written
does. -/
theorem Channel.LetsCoinsThrough.atAttemptsFrom (through : G.LetsCoinsThrough owner)
    (site : Site) (ν : Occurrence → Nat) (inside : Option Nat) {A : Type} (p : Marked M A)
    (s : σ) :
    Marked.atAttemptsFrom M site owner ν inside ((G.marked.run p s).map Prod.fst) =
      (G.run (Marked.atAttemptsFrom M site owner ν inside p) s).map Prod.fst := by
  unfold Marked.atAttemptsFrom
  rw [Channel.run_map, Process.map_map, Marked.plain_map, Marked.plain_map, Channel.run_map,
    Process.map_map, ← Marked.plain_run, ← through.run_numbering site ν p s inside,
    Marked.plain_map, Process.map_map]

end

end Zkc.Core
