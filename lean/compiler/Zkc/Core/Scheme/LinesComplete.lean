module

public import Zkc.Core.Scheme.LinesRetry
public import Zkc.Core.Scheme.LinesCarry
public import Zkc.Core.Scheme.Line.Shown
public import Zkc.Core.Scheme.Line.TransportJoin
public import Zkc.Core.Projection.AtAttemptFacts
import Zkc.Core.Program.ListsLemmas

@[expose] public section

/-!
Completeness of a scheme on a run.

`Lines.protocolAt` is the protocol under a scheme's own lines, with the retried attempt at a
number: what a run of the scheme's two roles together is a run of. `Lines.sent` and
`Lines.received` are the wire of such a run as the prover and as the verifier have it
(`Transport.wireOf`).

`Lines.complete_on_run`: for a scheme with no samples declared, a lawful layout, and a number
`k` of attempts below the scheme's: where the protocol at each number before `k` stops naming
the prover with the reason `abort`, on a run whose wire's values cross; and at `k` returns, on
a run whose wire's values cross and whose recovered messages are what the recovery computes
from the statement and what the proof holds of that wire (`Lines.Recovers`); then the prover
of the scheme,
alone against the source, returns its part of the result with a proof, and the verifier,
alone on that proof, returns its part. With a retry, the shape reaches the retried attempt at
most once on a path. Nothing is asked of another value of a public coin than the run's: the
statement holds of a protocol whose abort reads its challenge.

The proof has three facts of the protocol under the lines at a numbering, each lifted from
the typed protocol's own by what a telling line shows of one event (`Scheme/Line/Shown.lean`)
and read on the run: every flow is the shape's or a tell (with who takes part in an event,
`Lines.Data.parties`, the prover gets nothing and the verifier gets from the prover alone; with
`Lines.covered`, the layout's law and the crossing, the transport writes the prover's wire);
the two roles' tells are paired (the two wires are the same, `Lines.SameWire`); and, where
the layout recovers a message, what the proof holds comes in the order of `wire`. The
transport then carries the one wire as the other (`Lines.streaming_carries`,
`Lines.compact_carries`), each role alone under it does its part of the run
(`Scheme/Line/TransportJoin.lean`), and the retry returns where the attempts do
(`Lines.provesOwn_returns`).
-/

namespace Zkc.Core

namespace Lines

section
variable {V : Vocabulary} (M : Model V) (L : Lines V)

/-! ## The protocol of a scheme's runs -/

/-- **The protocol under a scheme's own lines, in a world, with the retried attempt at the
number `k`**; every other mark of an attempt resolved as the protocol as written does. With no
retry, `k` is not read. -/
def protocolAt (world : Challenge) (values : HList (LVal M) L.entry.ins) (k : Nat) :
    Protocol M (HList (LVal M) L.entry.outs) :=
  match L.declaration.retry with
  | none =>
      Marked.plain M (underLines (L.lines M world values)
        (protocolMarked M L.admitted.program L.callee [] values))
  | some (_, site) =>
      Marked.atAttempts M site L.prover (fun _ => k)
        (underLines (L.lines M world values)
          (protocolMarked M L.admitted.program L.callee [] values))

/-- The number of attempts that a scheme allows: its retry's bound, or one. -/
def attempts : Nat :=
  match L.declaration.retry with
  | none => 1
  | some (bound, _) => bound

variable {M}

/-- **The wire of a run as the prover has it**: its messages to the verifier and what it
told. What the prover's transport writes is a fold over this. -/
def sent (events : List (Event M)) : Transport.Wire M :=
  Transport.wireOf L.prover L.verifier L.prover events

/-- **The wire of a run as the verifier has it**: the prover's messages to it and what it
told. What the verifier's transport reads is this. -/
def received (events : List (Event M)) : Transport.Wire M :=
  Transport.wireOf L.prover L.verifier L.verifier events

variable (M)

/-- **The two roles of a scheme do their parts of a result, each alone**: the prover under the
scheme's lines, alone against the source, returns its part of the result with a proof, and the
verifier under its lines, alone on that proof, returns its part. What completeness
concludes. -/
def RolesReturn (world : Challenge) (values : HList (LVal M) L.entry.ins) (source : Source M)
    (out : HList (LVal M) L.entry.outs) : Prop :=
  ∃ proof recordP recordV,
    Alone M source L.prover (L.proves M world (hideAll M L.prover values)) recordP
      (.returned (hideAll M L.prover out, proof)) ∧
    Alone M source L.verifier (L.verifies M world (hideAll M L.verifier values) proof) recordV
      (.returned (hideAll M L.verifier out))

/-- **The protocol under a scheme's lines aborts at a number**: its run against the source at
that number stops naming the prover with the reason `abort`, and the values of the run's wire
cross. What completeness asks of the attempts before the one that returns. -/
def AbortsAt (world : Challenge) (values : HList (LVal M) L.entry.ins) (source : Source M)
    (j : Nat) : Prop :=
  ∃ events who why,
    GRun M source (L.protocolAt M world values j) events (.stopped who why) ∧
      L.prover ∈ who ∧ why.isAbort = true ∧ CrossesWire M (L.sent events)

/-- **The recovery computes the recovered messages of a wire**: from the statement and what
the proof holds of the wire, the definition that the record holds for each message of the
wire that the layout recovers gives that message. What completeness asks of a layout that
recovers, of the wire of a run as the prover has it (`Lines.sent`); it holds of every wire
where the record's table of recoveries is empty. -/
def Recovers (values : HList (LVal M) L.entry.ins) (wire : Transport.Wire M) : Prop :=
  ∀ (r : L.Reading M), r.ahead = heldOf L wire →
    ∀ (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ) recover,
      Transport.Entry.message at_ τ x ∈ wire →
      L.recovered.find at_.slot τ = some recover →
        L.recoverMessage M
          (statementValues M L.prover L.prover L.verifier (hideAll M L.prover values)) r
          recover = .ok x

/-- Where the record's table of recoveries is empty, the recovery's condition holds of every
wire. -/
theorem recovers_of_none (none_ : L.recovered = []) (values : HList (LVal M) L.entry.ins)
    (wire : Transport.Wire M) : L.Recovers M values wire := by
  intro r _ at_ τ x recover _ found
  rw [none_] at found
  cases found

/-- **A check of the recovery's condition**, from a check of the equality of two values: for
each message of the wire that the record recovers, the recovery on the statement and what the
proof holds of the wire gives a value that the check takes for the message's. Where it
passes the condition holds (`recovers_of_by`); where it fails nothing is said, since the
check of equality may refuse two equal values. -/
def recoversBy (same : (τ : V.Ty) → M.Val τ → M.Val τ → Bool)
    (values : HList (LVal M) L.entry.ins) (wire : Transport.Wire M) : Bool :=
  wire.all fun
    | .message at_ τ x =>
        match L.recovered.find at_.slot τ with
        | some recover =>
            match L.recoverMessage M
                (statementValues M L.prover L.prover L.verifier (hideAll M L.prover values))
                ⟨[], heldOf L wire⟩ recover with
            | .ok y => same τ y x
            | .error _ => false
        | none => true
    | .told .. => true

/-- Where the check passes and its check of equality passes only at equal values, the recovery
computes the recovered messages of the wire. -/
theorem recovers_of_by (same : (τ : V.Ty) → M.Val τ → M.Val τ → Bool)
    (sound : ∀ τ x y, same τ x y = true → x = y) (values : HList (LVal M) L.entry.ins)
    (wire : Transport.Wire M) (decided : L.recoversBy M same values wire = true) :
    L.Recovers M values wire := by
  intro r holds at_ τ x recover inside found
  have here := List.all_eq_true.mp decided _ inside
  dsimp only at here
  rw [found] at here
  dsimp only at here
  have alike :
      L.recoverMessage M
          (statementValues M L.prover L.prover L.verifier (hideAll M L.prover values)) r
          recover =
        L.recoverMessage M
          (statementValues M L.prover L.prover L.verifier (hideAll M L.prover values))
          ⟨[], heldOf L wire⟩ recover := by
    unfold recoverMessage
    rw [holds]
  rw [alike]
  cases computed : L.recoverMessage M
      (statementValues M L.prover L.prover L.verifier (hideAll M L.prover values))
      ⟨[], heldOf L wire⟩ recover with
  | ok y =>
      rw [computed] at here
      exact congrArg Except.ok (sound τ y x here)
  | error _ =>
      rw [computed] at here
      cases here

/-! ## An automaton over events, under a scheme's lines -/

section
variable {Q : Type} {allowed : Q → GOp M → Prop}
  {next : Q → (op : GOp M) → (GSig M).Reply op → Q}

/-- A protocol under a telling line, as a line of a scheme from a start, follows what the
protocol under the line's channel follows from every state. -/
theorem telling_under_follows {fns : List (FnHeader V)} {σ : Type} (t : Telling M fns σ)
    {prover verifier : Role} (apart : prover ≠ verifier) (tellP tellV own : Key)
    (start : Except Stop σ) {A : Type} (p : Marked M A) {onDone : Q → Prop} (q : Q)
    (under : ∀ s, Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed)
      (MarkedOp.nextBy next) (fun q' _ => onDone q') (fun _ _ => True) q
      ((t.onProtocol prover verifier tellP tellV own).marked.run p s)) :
    Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed) (MarkedOp.nextBy next)
      (fun q' _ => onDone q') (fun _ _ => True) q
      ((t.line apart tellP tellV own start).under p) := by
  cases start with
  | error why => exact trivial
  | ok s => exact (Process.Follows.map_iff _ _ _).mpr (under s)

/-- **A fact of the protocol under a scheme's own lines**, from the fact of the protocol with
no line, for an authored scheme, and the fact under a telling line's channel from every
state, for a derived one in either world. -/
theorem under_follows (world : Challenge) (values : HList (LVal M) L.entry.ins)
    {onDone : Q → Prop} (q : Q)
    (unlined : L.derived = none →
      Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed) (MarkedOp.nextBy next)
        (fun q' _ => onDone q') (fun _ _ => True) q
        (protocolMarked M L.admitted.program L.callee [] values))
    (lined : L.derived.isSome = true →
      ∀ {σ : Type} (t : Telling M L.admitted.program.headers.fns σ) (s : σ),
        Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed) (MarkedOp.nextBy next)
          (fun q' _ => onDone q') (fun _ _ => True) q
          ((t.onProtocol L.prover L.verifier Lines.tellsProver Lines.tellsVerifier
            Lines.tells).marked.run (protocolMarked M L.admitted.program L.callee [] values) s)) :
    Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed) (MarkedOp.nextBy next)
      (fun q' _ => onDone q') (fun _ _ => True) q
      (underLines (L.lines M world values)
        (protocolMarked M L.admitted.program L.callee [] values)) := by
  unfold lines
  split
  · next none_ => exact unlined none_
  · next d some_ =>
      have derived : L.derived.isSome = true := by rw [some_]; rfl
      cases world with
      | derived =>
          exact telling_under_follows M _ L.apart _ _ _ _ _ q fun s => lined derived _ s
      | asked service =>
          exact telling_under_follows M _ L.apart _ _ _ _ _ q fun s => lined derived _ s

/-- **And of the protocol of a scheme's runs**, at every number: for an automaton that a value
given by the world leaves where it is. -/
theorem protocolAt_follows
    (quiet : ∀ q kind o hearers at_ ins payload τ,
      allowed q (.given kind o hearers at_ ins payload τ) ∧
        ∀ v, next q (.given kind o hearers at_ ins payload τ) v = q)
    (world : Challenge) (values : HList (LVal M) L.entry.ins) (k : Nat) {onDone : Q → Prop}
    (q : Q)
    (under : Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed)
      (MarkedOp.nextBy next) (fun q' _ => onDone q') (fun _ _ => True) q
      (underLines (L.lines M world values)
        (protocolMarked M L.admitted.program L.callee [] values))) :
    Process.Follows (fun _ _ => True) allowed next (fun q' _ => onDone q') (fun _ _ => True) q
      (L.protocolAt M world values k) := by
  unfold protocolAt
  split
  · exact Marked.plain_follows _ q under
  · exact Marked.atAttemptsFrom_follows quiet _ none q under

end

/-! ## The three facts of the protocol of a scheme's runs -/

/-- The typed protocol of a scheme has the events of its entry's shape, at occurrences of the
program. -/
theorem entry_written (values : HList (LVal M) L.entry.ins) :
    Process.Follows (fun _ _ => True)
      (MarkedOp.allowedBy fun (_ : Unit) => GOp.OfShape (M := M) (L.entry.shape.events [] id))
      (MarkedOp.nextBy fun _ _ _ => ()) (fun _ _ => True) (fun _ _ => True) ()
      (protocolMarked M L.admitted.program L.callee [] values) :=
  Marked.ofShape _ (protocolMarked_matchesShape M L.admitted.program L.callee [] values)
    (protocolMarked_occsOfProgram M L.admitted.program L.callee []
      (fun _ inside => nomatch inside) values)

/-- And has them in order, where the shape is straight. -/
theorem entry_inOrder (straight : L.entry.shape.isStraightLine = true)
    (values : HList (LVal M) L.entry.ins) :
    Process.Follows (fun _ _ => True) (MarkedOp.allowedBy (GOp.NextOf (M := M)))
      (MarkedOp.nextBy fun left _ _ => left.tail) (fun left _ => left = [])
      (fun _ _ => True) (L.entry.shape.events [] id)
      (protocolMarked M L.admitted.program L.callee [] values) :=
  Marked.inOrder _ _ (protocolMarked_followsEvents M L.admitted.program L.callee [] values straight)
    (protocolMarked_occsOfProgram M L.admitted.program L.callee []
      (fun _ inside => nomatch inside) values)

/-- An authored scheme has no coin of the verifier that the prover hears: every coin of a
scheme with a proof and no transcript is heard by nobody. -/
theorem unheard (authored : L.derived = none) :
    ∀ e ∈ L.entry.shape.events [] id, ∀ law owner hearers,
      e.cls = .given (.coin law) owner hearers → ¬(owner = L.verifier ∧ L.prover ∈ hearers) := by
  intro e inside law owner hearers ofClass both
  have decided := L.parties e inside
  rw [authored] at decided
  rcases participants_coin ofClass decided with nobody | heard
  · rw [nobody] at both
    exact nomatch both.2
  · exact nomatch heard.1

/-- **Every flow of a scheme's run is a flow of the entry's shape at an occurrence of the
program, or is to nobody at an occurrence that a line added**, at every number. -/
theorem protocolAt_shows (world : Challenge) (values : HList (LVal M) L.entry.ins) (k : Nat) :
    Process.Follows (fun _ _ => True)
      (fun (_ : Unit) => GOp.ShownOf (M := M) (L.entry.shape.events [] id)) (fun _ _ _ => ())
      (fun _ _ => True) (fun _ _ => True) () (L.protocolAt M world values k) :=
  L.protocolAt_follows M (fun _ _ _ _ _ _ _ _ => ⟨trivial, fun _ => rfl⟩) world values k
    (onDone := fun _ => True) ()
    (L.under_follows M world values (onDone := fun _ => True) ()
      (fun _ => Marked.shows_written _ (L.entry_written M values))
      (fun _ _ t s => t.shows L.prover L.verifier _ _ _ _ s (L.entry_written M values)))

/-- **The two roles' tells of a scheme's run are paired**, at every number. -/
theorem protocolAt_pairs (world : Challenge) (values : HList (LVal M) L.entry.ins) (k : Nat) :
    Process.Follows (fun _ _ => True) (Tells.allowed (M := M) L.prover L.verifier)
      (Tells.next L.prover L.verifier) (fun ahead _ => ahead = none) (fun _ _ => True) none
      (L.protocolAt M world values k) :=
  L.protocolAt_follows M (fun _ _ _ _ _ _ _ _ => ⟨trivial, fun _ => rfl⟩) world values k
    (onDone := fun ahead => ahead = none) none
    (L.under_follows M world values (onDone := fun ahead => ahead = none) none
      (fun _ => Marked.pairs_written L.prover L.verifier _ (L.entry_written M values))
      (fun _ _ t s => t.pairs L.apart _ _ _ _ s (L.entry_written M values)))

/-- **On a straight shape, what the proof holds of a scheme's run comes in the order of the
shape's events**, at every number. -/
theorem protocolAt_orders (straight : L.entry.shape.isStraightLine = true)
    (skips carries : Slot → V.Ty → Bool) (world : Challenge)
    (values : HList (LVal M) L.entry.ins) (k : Nat) :
    Process.Follows (fun _ _ => True) (Held.allowed (M := M) L.prover L.verifier skips carries)
      (Held.next L.prover L.verifier skips carries) (fun left _ => left = [])
      (fun _ _ => True)
      ((L.entry.shape.events [] id).filterMap (Held.ofEvent L.prover L.verifier skips carries))
      (L.protocolAt M world values k) :=
  L.protocolAt_follows M (fun _ _ _ _ _ _ _ _ => ⟨trivial, fun _ => rfl⟩) world values k
    (onDone := fun left => left = []) _
    (L.under_follows M world values (onDone := fun left => left = []) _
      (fun authored => Marked.orders_written L.prover L.verifier skips carries _ _
        (L.unheard authored) (L.entry_inOrder M straight values))
      (fun _ _ t s => t.orders L.apart _ _ _ skips carries _ s _
        (L.entry_inOrder M straight values)))

end

/-! ## Read on a run -/

section
variable {V : Vocabulary} {M : Model V}

/-- **What holds of each effect of a protocol holds of each flow of a run of it.** -/
theorem flows_of_run {source : Source M} {A : Type} {shown : GOp M → Prop} :
    ∀ {p : Protocol M A} {events : List (Event M)} {e : GEnd A}, GRun M source p events e →
      Process.Follows (fun _ _ => True) (fun (_ : Unit) => shown) (fun _ _ _ => ())
        (fun _ _ => True) (fun _ _ => True) () p →
      ∀ kind giver getters at_ τ (x : M.Val τ),
        Event.flow kind giver getters at_ τ x ∈ events → shown (.flow kind giver getters at_ τ x) := by
  intro p events e run
  induction run with
  | done => intro _ _ _ _ _ _ _ inside; cases inside
  | halt => intro _ _ _ _ _ _ _ inside; cases inside
  | flow _ ih =>
      intro follows kind giver getters at_ τ x inside
      rcases List.mem_cons.mp inside with here | later
      · cases here
        exact follows.1
      · exact ih (follows.2 () trivial) kind giver getters at_ τ x later
  | given _ _ ih =>
      intro follows kind giver getters at_ τ x inside
      rcases List.mem_cons.mp inside with here | later
      · cases here
      · exact ih (follows.2 _ trivial) kind giver getters at_ τ x later

/-- The two wires of a run from a state of the tells: the same where nothing is told ahead;
where the prover told ahead, the verifier's wire begins with its tell of that value at that
slot, and the rest are the same. -/
def Tells.Same : Tells.State M → Transport.Wire M → Transport.Wire M → Prop
  | none, sent, received => SameWire sent received
  | some (slot, value), sent, .told at_ τ x :: received =>
      at_.slot.addedAt = slot ∧ (⟨τ, x⟩ : (τ : V.Ty) × M.Val τ) = value ∧
        SameWire sent received
  | some _, _, _ => False

/-- **On a run that returns of a protocol whose tells are paired, the two roles' wires are the
same.** -/
theorem sameWire_of_run {source : Source M} {prover verifier : Role}
    (apart : prover ≠ verifier) {A : Type} :
    ∀ {p : Protocol M A} {events : List (Event M)} {a : A},
      GRun M source p events (.returned a) → ∀ ahead : Tells.State M,
      Process.Follows (fun _ _ => True) (Tells.allowed prover verifier)
        (Tells.next prover verifier) (fun ahead' _ => ahead' = none) (fun _ _ => True) ahead p →
      Tells.Same ahead (Transport.wireOf prover verifier prover events)
        (Transport.wireOf prover verifier verifier events) := by
  intro p events a run
  generalize ended : (GEnd.returned a : GEnd A) = e at run
  induction run with
  | done =>
      intro ahead follows
      have none_ : ahead = none := follows
      subst none_
      exact trivial
  | halt => cases ended
  | @flow kind giver getters at_ τ x k events e rest ih =>
      intro ahead follows
      obtain ⟨here, later⟩ := follows
      have tail := ih ended _ (later () trivial)
      simp only [Tells.allowed] at here
      simp only [Tells.next] at tail
      simp only [Transport.wireOf]
      by_cases message : giver = prover ∧ verifier ∈ getters
      · rw [ite_eq_left message] at here tail ⊢
        subst here
        rw [ite_eq_left message]
        exact ⟨rfl, rfl, tail⟩
      · rw [ite_eq_right message] at here tail ⊢
        rw [ite_eq_right message]
        by_cases added : getters = [] ∧ at_.addedByLine = true
        · rw [ite_eq_left added] at here tail
          by_cases byProver : giver = prover
          · have none_ := here.1 byProver
            subst none_
            rw [ite_eq_left byProver] at tail
            have notVerifier : ¬(giver = verifier ∧ getters = [] ∧ at_.addedByLine = true) :=
              fun both => apart (byProver.symm.trans both.1)
            rw [ite_eq_left (⟨byProver, added⟩ :
              giver = prover ∧ getters = [] ∧ at_.addedByLine = true), ite_eq_right notVerifier]
            revert tail
            cases Transport.wireOf prover verifier verifier events with
            | nil => exact fun absent => absent.elim
            | cons entry more =>
                cases entry with
                | message _ _ _ => exact fun absent => absent.elim
                | told at₂ τ₂ x₂ =>
                    rintro ⟨slot, value, same⟩
                    exact ⟨slot.symm, value.symm, same⟩
          · rw [ite_eq_right byProver] at tail
            have notProver : ¬(giver = prover ∧ getters = [] ∧ at_.addedByLine = true) :=
              fun both => byProver both.1
            rw [ite_eq_right notProver]
            by_cases byVerifier : giver = verifier
            · rw [ite_eq_left byVerifier] at tail
              rw [ite_eq_left (⟨byVerifier, added⟩ :
                giver = verifier ∧ getters = [] ∧ at_.addedByLine = true)]
              rw [here.2 byVerifier]
              exact ⟨rfl, rfl, tail⟩
            · rw [ite_eq_right byVerifier] at tail
              have notVerifier : ¬(giver = verifier ∧ getters = [] ∧ at_.addedByLine = true) :=
                fun both => byVerifier both.1
              rw [ite_eq_right notVerifier]
              exact tail
        · rw [ite_eq_right added] at tail
          have notProver : ¬(giver = prover ∧ getters = [] ∧ at_.addedByLine = true) :=
            fun both => added both.2
          have notVerifier : ¬(giver = verifier ∧ getters = [] ∧ at_.addedByLine = true) :=
            fun both => added both.2
          rw [ite_eq_right notProver, ite_eq_right notVerifier]
          exact tail
  | @given kind owner hearers at_ ins payload τ v k events e from_ rest ih =>
      intro ahead follows
      exact ih ended _ (follows.2 v trivial)

/-! ## From the record -/

section
variable (L : Lines V)

/-- Every event of the entry is one of those that the cover is decided of. -/
theorem events_covered {e : ShapeEvent V} (inside : e ∈ L.entry.shape.events [] id) :
    ∃ absorbs, (e, absorbs) ∈ L.toData.events := by
  unfold Lines.Data.events
  split
  · have same := Shape.eventsWithAbsorb_events L.prover L.verifier [] id false L.entry.shape
    rw [← same] at inside
    obtain ⟨pair, mem, rfl⟩ := List.mem_map.mp inside
    exact ⟨pair.2, mem⟩
  · exact ⟨false, List.mem_map.mpr ⟨e, inside, rfl⟩⟩

/-- **A message of the prover to the verifier, in the record's tables**: it is recovered
exactly where the layout recovers its site, and is written where it is not recovered. -/
theorem message_covered {e : ShapeEvent V} (inside : e ∈ L.entry.shape.events [] id)
    {kind : FlowKind} {giver : Role} {getters : List Role}
    (ofClass : e.cls = .flow kind giver getters)
    (message : giver = L.prover ∧ L.verifier ∈ getters) :
    (L.recovered.find (Slot.ofSite e.site) e.τ).isSome =
        (L.layout.recover.lookup e.site).isSome ∧
      ((L.recovered.find (Slot.ofSite e.site) e.τ).isSome = false →
        (Slot.ofSite e.site, e.τ) ∈ L.written) := by
  obtain ⟨absorbs, mem⟩ := L.events_covered inside
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  have here := List.all_eq_true.mp covered.1.1.1.1 (e, absorbs) mem
  dsimp only at here
  rw [ofClass] at here
  dsimp only at here
  rw [ite_eq_left message] at here
  have first := ((Bool.and_eq_true _ _).mp here).1
  by_cases recovers : (L.layout.recover.lookup e.site).isSome = true
  · rw [ite_eq_left recovers] at first
    rw [first, recovers]
    exact ⟨rfl, fun absent => nomatch absent⟩
  · rw [ite_eq_right recovers] at first
    obtain ⟨written, absent⟩ := (Bool.and_eq_true _ _).mp first
    have none_ : (L.recovered.find (Slot.ofSite e.site) e.τ).isSome = false := by
      cases found : L.recovered.find (Slot.ofSite e.site) e.τ with
      | none => rfl
      | some _ => rw [found] at absent; cases absent
    rw [none_, Bool.not_eq_true _ |>.mp recovers]
    exact ⟨rfl, fun _ => of_decide_eq_true written⟩

/-- **A coin of the verifier that the prover hears, in the record's tables**: it has the
layout's equality exactly where the layout carries its site. -/
theorem coin_covered {e : ShapeEvent V} (inside : e ∈ L.entry.shape.events [] id)
    {law : V.LawKey} {owner : Role} {hearers : List Role}
    (ofClass : e.cls = .given (.coin law) owner hearers)
    (told : owner = L.verifier ∧ L.prover ∈ hearers) :
    (L.compared.find (Slot.ofSite e.site) e.τ).isSome = decide (e.site ∈ L.layout.carry) := by
  obtain ⟨absorbs, mem⟩ := L.events_covered inside
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  have here := List.all_eq_true.mp covered.1.1.1.1 (e, absorbs) mem
  dsimp only at here
  rw [ofClass] at here
  dsimp only at here
  rw [ite_eq_left told] at here
  have second := ((Bool.and_eq_true _ _).mp here).2
  by_cases carried : e.site ∈ L.layout.carry
  · rw [ite_eq_left carried] at second
    rw [((Bool.and_eq_true _ _).mp second).2, decide_eq_true carried]
  · rw [ite_eq_right carried] at second
    rw [decide_eq_false carried]
    cases found : L.compared.find (Slot.ofSite e.site) e.τ with
    | none => rfl
    | some _ => rw [found] at second; cases second

/-- What has an equality is written. -/
theorem compared_written {slot : Slot} {τ : V.Ty}
    {equal : TypedFnRef V L.admitted.program.headers.fns [τ, τ] [.bool]}
    (found : L.compared.find slot τ = some equal) : (slot, τ) ∈ L.written := by
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  exact of_decide_eq_true
    (List.all_eq_true.mp covered.2 _ (SlotTable.mem_of_find L.compared slot τ equal found))

/-- **`wire` is what the entry's events hold, by the record's tables**: the messages that are
not recovered and the coins that have an equality, in the shape's order. -/
theorem wire_held :
    L.wire = (L.entry.shape.events [] id).filterMap
      (Held.ofEvent L.prover L.verifier (fun slot τ => (L.recovered.find slot τ).isSome)
        (fun slot τ => (L.compared.find slot τ).isSome)) := by
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  refine (of_decide_eq_true covered.1.2).trans ?_
  unfold wireOf
  apply filterMap_agree
  intro e inside
  unfold Held.ofEvent
  cases ofClass : e.cls with
  | flow kind giver getters =>
      dsimp only
      by_cases message : giver = L.prover ∧ L.verifier ∈ getters
      · have agree := (L.message_covered inside ofClass message).1
        by_cases recovers : (L.layout.recover.lookup e.site).isSome = true
        · have kept : ¬(giver = L.prover ∧ L.verifier ∈ getters ∧
              (L.layout.recover.lookup e.site).isNone = true) := fun all => by
            have none_ := all.2.2
            rw [Option.isNone_iff_eq_none] at none_
            rw [none_] at recovers
            cases recovers
          have skipped : ¬(giver = L.prover ∧ L.verifier ∈ getters ∧
              (L.recovered.find (Slot.ofSite e.site) e.τ).isSome = false) := fun all => by
            rw [agree, recovers] at all
            cases all.2.2
          rw [ite_eq_right kept, ite_eq_right skipped]
        · have absent : (L.layout.recover.lookup e.site).isNone = true := by
            cases found : L.layout.recover.lookup e.site with
            | none => rfl
            | some _ => rw [found] at recovers; exact absurd rfl recovers
          have unskipped : (L.recovered.find (Slot.ofSite e.site) e.τ).isSome = false := by
            rw [agree]
            exact Bool.not_eq_true _ |>.mp recovers
          rw [ite_eq_left (⟨message.1, message.2, absent⟩ : giver = L.prover ∧
              L.verifier ∈ getters ∧ (L.layout.recover.lookup e.site).isNone = true),
            ite_eq_left (⟨message.1, message.2, unskipped⟩ : giver = L.prover ∧
              L.verifier ∈ getters ∧
              (L.recovered.find (Slot.ofSite e.site) e.τ).isSome = false)]
      · rw [ite_eq_right (fun all : giver = L.prover ∧ L.verifier ∈ getters ∧
            (L.layout.recover.lookup e.site).isNone = true => message ⟨all.1, all.2.1⟩),
          ite_eq_right (fun all : giver = L.prover ∧ L.verifier ∈ getters ∧
            (L.recovered.find (Slot.ofSite e.site) e.τ).isSome = false =>
              message ⟨all.1, all.2.1⟩)]
  | given kind owner hearers =>
      cases kind with
      | request service => rfl
      | coin law =>
          dsimp only
          by_cases told : owner = L.verifier ∧ L.prover ∈ hearers
          · have agree := L.coin_covered inside ofClass told
            by_cases carried : e.site ∈ L.layout.carry
            · rw [decide_eq_true carried] at agree
              rw [ite_eq_left (⟨told.1, told.2, carried⟩ : owner = L.verifier ∧
                  L.prover ∈ hearers ∧ e.site ∈ L.layout.carry),
                ite_eq_left (⟨told.1, told.2, agree⟩ : owner = L.verifier ∧
                  L.prover ∈ hearers ∧
                  (L.compared.find (Slot.ofSite e.site) e.τ).isSome = true)]
            · rw [decide_eq_false carried] at agree
              rw [ite_eq_right (fun all : owner = L.verifier ∧ L.prover ∈ hearers ∧
                  e.site ∈ L.layout.carry => carried all.2.2),
                ite_eq_right (fun all : owner = L.verifier ∧ L.prover ∈ hearers ∧
                  (L.compared.find (Slot.ofSite e.site) e.τ).isSome = true => by
                    rw [agree] at all
                    cases all.2.2)]
          · rw [ite_eq_right (fun all : owner = L.verifier ∧ L.prover ∈ hearers ∧
                e.site ∈ L.layout.carry => told ⟨all.1, all.2.1⟩),
              ite_eq_right (fun all : owner = L.verifier ∧ L.prover ∈ hearers ∧
                (L.compared.find (Slot.ofSite e.site) e.τ).isSome = true =>
                  told ⟨all.1, all.2.1⟩)]

/-- **In a run of a scheme the prover gets no message**, where every flow of the run is the
shape's or a tell. -/
theorem prover_gets_nothing {events : List (Event M)}
    (shown : ∀ kind giver getters at_ τ (x : M.Val τ),
      Event.flow kind giver getters at_ τ x ∈ events →
        GOp.ShownOf (L.entry.shape.events [] id) (.flow kind giver getters at_ τ x)) :
    ∀ item ∈ Event.partOf L.prover events, item.isGave = true := by
  intro item inside
  cases item with
  | gave _ _ _ _ => rfl
  | got giver at_ τ x =>
      obtain ⟨kind, getters, mem, other, gets⟩ := Event.partOf_got inside
      rcases shown kind giver getters at_ τ x mem with ⟨_, e, within, _, _, ofClass⟩ | ⟨nobody, _⟩
      · rcases participants_flow ofClass (L.parties e within) with mine | passes
        · exact absurd mine.1 other
        · exact absurd gets passes.2.2.1
      · rw [nobody] at gets
        cases gets

/-- **And every message that the verifier gets is the prover's.** -/
theorem verifier_gets_from_prover {events : List (Event M)}
    (shown : ∀ kind giver getters at_ τ (x : M.Val τ),
      Event.flow kind giver getters at_ τ x ∈ events →
        GOp.ShownOf (L.entry.shape.events [] id) (.flow kind giver getters at_ τ x)) :
    ∀ giver at_ τ (x : M.Val τ),
      Item.got giver at_ τ x ∈ Event.partOf L.verifier events → giver = L.prover := by
  intro giver at_ τ x inside
  obtain ⟨kind, getters, mem, _, gets⟩ := Event.partOf_got inside
  rcases shown kind giver getters at_ τ x mem with ⟨_, e, within, _, _, ofClass⟩ | ⟨nobody, _⟩
  · rcases participants_flow ofClass (L.parties e within) with mine | passes
    · exact mine.1
    · exact absurd gets passes.2.2.2
  · rw [nobody] at gets
    cases gets

/-- **The scheme's transport writes a message of a run that crosses**, under either layout:
the message is at a slot that the proof holds, or is recovered. -/
theorem transport_writes_message (lawful : L.LayoutLawful M)
    (statement : List ((τ : V.Ty) × M.Val τ)) {kind : FlowKind} {giver : Role}
    {getters : List Role} {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ}
    (shown : GOp.ShownOf (L.entry.shape.events [] id) (.flow kind giver getters at_ τ x))
    (message : giver = L.prover ∧ L.verifier ∈ getters)
    (crosses : Ty.Crosses M.toCarriers τ x) (w : List (M.Val L.unitTy)) :
    ∃ next, (L.transport M statement).write w at_ τ x = .ok next := by
  rcases shown with ⟨program, e, inside, atSite, ofType, ofClass⟩ | ⟨nobody, _⟩
  · subst ofType
    have slot : at_.slot = Slot.ofSite e.site :=
      (Occurrence.slot_ofProgram program).trans (congrArg Slot.ofSite atSite.symm)
    obtain ⟨agree, written⟩ := L.message_covered inside ofClass message
    have appends : (at_.slot, e.τ) ∈ L.written → ∃ next, L.appendUnits M w at_ x = .ok next :=
      fun held => by
        obtain ⟨own, wrote, _⟩ := format_readsBack lawful held x crosses
        exact ⟨w ++ own, by unfold appendUnits; rw [wrote]⟩
    unfold transport
    split
    · rename_i empty
      have absent : (L.recovered.find (Slot.ofSite e.site) e.τ).isSome = false := by
        rw [agree, List.isEmpty_iff.mp empty]
        rfl
      have held : (at_.slot, e.τ) ∈ L.written := slot ▸ written absent
      obtain ⟨next, ok⟩ := appends held
      refine ⟨next, ?_⟩
      show (if (at_.slot, e.τ) ∈ L.written then _ else _) = _
      rw [ite_eq_left held]
      exact ok
    · cases found : L.recovered.find at_.slot e.τ with
      | some recover =>
          refine ⟨w, ?_⟩
          unfold compact
          dsimp only
          rw [found]
      | none =>
          have absent : (L.recovered.find (Slot.ofSite e.site) e.τ).isSome = false := by
            rw [← slot, found]
            rfl
          have held : (at_.slot, e.τ) ∈ L.written := slot ▸ written absent
          obtain ⟨next, ok⟩ := appends held
          refine ⟨next, ?_⟩
          unfold compact
          dsimp only
          rw [found]
          dsimp only
          rw [ite_eq_left held]
          exact ok
  · rw [nobody] at message
    cases message.2

/-- **The scheme's transport hands on a told value that crosses**, under either layout: it
writes it where the layout carries its coin, which the proof holds. -/
theorem transport_tells (lawful : L.LayoutLawful M) (statement : List ((τ : V.Ty) × M.Val τ))
    {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ} (crosses : Ty.Crosses M.toCarriers τ x)
    (w : List (M.Val L.unitTy)) :
    ∃ next, (L.transport M statement).tell w at_ τ x = .ok next := by
  have told : ∃ next,
      (match L.compared.find at_.slot.addedAt τ with
        | some _ =>
            if (at_.slot.addedAt, τ) ∈ L.written then L.appendUnits M w at_ x
            else .error .undefined
        | none => .ok w) = .ok next := by
    cases found : L.compared.find at_.slot.addedAt τ with
    | none => exact ⟨w, rfl⟩
    | some equal =>
        have held := L.compared_written found
        obtain ⟨own, wrote, _⟩ := format_readsBack lawful held x crosses
        refine ⟨w ++ own, ?_⟩
        dsimp only
        rw [ite_eq_left held]
        unfold appendUnits
        rw [wrote]
  unfold transport
  split
  · exact told
  · exact told

/-- **The scheme's transport writes the prover's wire of a run whose values cross**, from
whatever it holds: each message and each told value in turn. -/
theorem writes_sent (lawful : L.LayoutLawful M) (statement : List ((τ : V.Ty) × M.Val τ)) :
    ∀ (events : List (Event M)),
      (∀ kind giver getters at_ τ (x : M.Val τ),
        Event.flow kind giver getters at_ τ x ∈ events →
          GOp.ShownOf (L.entry.shape.events [] id) (.flow kind giver getters at_ τ x)) →
      CrossesWire M (L.sent events) → ∀ w,
      ∃ last, (L.transport M statement).writes w (L.sent events) = .ok last
  | [], _, _, w => ⟨w, rfl⟩
  | .given .. :: rest, shown, crosses, w =>
      writes_sent lawful statement rest
        (fun kind giver getters at_ τ x inside =>
          shown kind giver getters at_ τ x (List.mem_cons_of_mem _ inside)) crosses w
  | .flow kind giver getters at_ τ x :: rest, shown, crosses, w => by
      have tail := writes_sent lawful statement rest
        (fun kind giver getters at_ τ x inside =>
          shown kind giver getters at_ τ x (List.mem_cons_of_mem _ inside))
      unfold sent at crosses ⊢
      simp only [Transport.wireOf] at crosses ⊢
      by_cases message : giver = L.prover ∧ L.verifier ∈ getters
      · rw [ite_eq_left message] at crosses ⊢
        obtain ⟨next, wrote⟩ := L.transport_writes_message lawful statement
          (shown kind giver getters at_ τ x List.mem_cons_self) message crosses.1 w
        obtain ⟨last, more⟩ := tail crosses.2 next
        refine ⟨last, ?_⟩
        simp only [Transport.writes, wrote]
        exact more
      · rw [ite_eq_right message] at crosses ⊢
        by_cases told : giver = L.prover ∧ getters = [] ∧ at_.addedByLine = true
        · rw [ite_eq_left told] at crosses ⊢
          obtain ⟨next, handed⟩ := L.transport_tells lawful statement (at_ := at_) crosses.1 w
          obtain ⟨last, more⟩ := tail crosses.2 next
          refine ⟨last, ?_⟩
          simp only [Transport.writes, handed]
          exact more
        · rw [ite_eq_right told] at crosses ⊢
          exact tail crosses w

/-- **On a run that returns of a protocol that follows the automaton of what the proof holds,
by the record's tables, what the proof holds of the prover's wire is what the automaton began
with**, entry for entry. -/
theorem held_of_run {source : Source M} {A : Type} :
    ∀ {p : Protocol M A} {events : List (Event M)} {a : A},
      GRun M source p events (.returned a) → ∀ left : List (Slot × V.Ty),
      Process.Follows (fun _ _ => True)
        (Held.allowed L.prover L.verifier (fun slot τ => (L.recovered.find slot τ).isSome)
          (fun slot τ => (L.compared.find slot τ).isSome))
        (Held.next L.prover L.verifier (fun slot τ => (L.recovered.find slot τ).isSome)
          (fun slot τ => (L.compared.find slot τ).isSome))
        (fun left' _ => left' = []) (fun _ _ => True) left p →
      ((heldOf L (L.sent events)).map fun entry => (entry.1, entry.2.1)) = left := by
  intro p events a run
  generalize ended : (GEnd.returned a : GEnd A) = e at run
  induction run with
  | done =>
      intro left follows
      exact (show left = [] from follows).symm
  | halt => cases ended
  | @flow kind giver getters at_ τ x k events e rest ih =>
      intro left follows
      obtain ⟨here, later⟩ := follows
      have tail := ih ended _ (later () trivial)
      simp only [Held.allowed] at here
      simp only [Held.next] at tail
      unfold sent at tail ⊢
      simp only [Transport.wireOf]
      by_cases message : giver = L.prover ∧ L.verifier ∈ getters
      · rw [ite_eq_left message] at here tail ⊢
        simp only [heldOf]
        by_cases skipped : (L.recovered.find at_.slot τ).isSome = true
        · rw [ite_eq_left skipped]
          rw [ite_eq_right (fun kept : (L.recovered.find at_.slot τ).isSome = false => by
            rw [skipped] at kept
            cases kept)] at tail
          exact tail
        · have kept : (L.recovered.find at_.slot τ).isSome = false :=
            Bool.not_eq_true _ |>.mp skipped
          rw [ite_eq_right skipped]
          obtain ⟨more, rfl⟩ := here kept
          rw [ite_eq_left kept] at tail
          simp only [List.map_cons, List.tail_cons] at tail ⊢
          rw [tail]
      · rw [ite_eq_right message] at here tail ⊢
        by_cases told : giver = L.prover ∧ getters = [] ∧ at_.addedByLine = true
        · rw [ite_eq_left told] at here tail ⊢
          simp only [heldOf]
          by_cases carried : (L.compared.find at_.slot.addedAt τ).isSome = true
          · rw [ite_eq_left carried]
            obtain ⟨more, rfl⟩ := here carried
            rw [ite_eq_left carried] at tail
            simp only [List.map_cons, List.tail_cons] at tail ⊢
            rw [tail]
          · rw [ite_eq_right carried]
            rw [ite_eq_right carried] at tail
            exact tail
        · rw [ite_eq_right told] at tail ⊢
          exact tail
  | @given kind owner hearers at_ ins payload τ v k events e from_ rest ih =>
      intro left follows
      exact ih ended _ (follows.2 v trivial)

/-- Where the layout recovers a message, the entry's shape is straight and its events are at
distinct sites: the resolution asked so. -/
theorem straight_of_recover (recovers : ¬L.layout.recover.isEmpty = true) :
    L.entry.shape.isStraightLine = true ∧ ((L.entry.shape.events [] id).map (·.site)).Nodup := by
  have sites := L.sites
  unfold checkLayoutSites at sites
  simp only [Bool.and_eq_true] at sites
  have compact := sites.2
  rw [ite_eq_right recovers] at compact
  obtain ⟨straight, distinct⟩ := (Bool.and_eq_true _ _).mp compact
  exact ⟨straight, listNodupBool_nodup distinct⟩

end

/-! ## The theorem -/

section
variable (M) (L : Lines V)

/-- **The transport of a scheme carries the prover's wire of a run as the verifier's**, on a
run of the scheme's protocol that returns, whose wire's values cross and whose recovered
messages are what the recovery computes from the statement and what the proof holds. -/
theorem carries_run (lawful : L.LayoutLawful M) (world : Challenge)
    (values : HList (LVal M) L.entry.ins) {source : Source M} {k : Nat}
    {events : List (Event M)} {out : HList (LVal M) L.entry.outs}
    (run : GRun M source (L.protocolAt M world values k) events (.returned out))
    (crosses : CrossesWire M (L.sent events)) (statement : List ((τ : V.Ty) × M.Val τ))
    (recovers : ∀ (r : L.Reading M), r.ahead = heldOf L (L.sent events) →
      ∀ (at_ : Occurrence) (τ : V.Ty) (x : M.Val τ) recover,
        Transport.Entry.message at_ τ x ∈ L.sent events →
        L.recovered.find at_.slot τ = some recover →
          L.recoverMessage M statement r recover = .ok x) :
    (L.transport M statement).Carries [] (L.sent events) (L.received events) := by
  have same : SameWire (L.sent events) (L.received events) :=
    sameWire_of_run L.apart run none (L.protocolAt_pairs M world values k)
  unfold transport
  split
  · exact streaming_carries lawful _ _ crosses same
  · rename_i recovering
    obtain ⟨straight, distinct⟩ := L.straight_of_recover recovering
    have ordered : ((heldOf L (L.sent events)).map fun entry => (entry.1, entry.2.1)) = L.wire :=
      (L.held_of_run run _ (L.protocolAt_orders M straight _ _ world values k)).trans
        L.wire_held.symm
    have apart_ : (L.wire.map (·.1)).Nodup := by
      rw [L.wire_held]
      exact Held.slots_distinct _ _ _ _ _ distinct
    exact compact_carries lawful statement _ _ crosses same ordered apart_ recovers

/-- With no samples declared, the prover of a scheme is the prover under its lines and its
retry: no sampler is around it. -/
theorem proves_plain (plain : L.declaration.samples.isEmpty = true) (world : Challenge)
    (ins : HList (RV M L.prover) L.entry.ins) :
    L.proves M world ins = L.provesUnder M ins (L.proverLines M world ins) := by
  unfold proves underSampler
  split
  · rfl
  · unfold Derived.underSamples
    rw [plain]
    rfl

/-- The verifier's process under its sides of a scheme's lines is a projection of the protocol
of the scheme's runs, at every number: a numbering is the prover's. -/
theorem protocolAt_verifier (world : Challenge) (values : HList (LVal M) L.entry.ins)
    (k : Nat) :
    Proj M L.verifier (fun out mine => mine = hideAll M L.verifier out)
      (L.protocolAt M world values k)
      (underRoles (L.verifierLines M world (hideAll M L.verifier values))
        (roleMeaning M L.admitted.program L.callee L.verifier []
          (hideAll M L.verifier values))) := by
  unfold protocolAt
  split
  · exact MProj.plain M (L.own_verifier_projects M world values)
  · exact MProj.atAttemptsOther _ _ (fun same => L.apart same.symm)
      (L.own_verifier_projects M world values)

/-- **The verifier of a scheme, alone on the proof of a run, returns its part of the run's
result**: under its sides of the lines and the reader, where the transport opens the proof,
reads the run's wire as the verifier has it and closes. -/
theorem verifier_returns (world : Challenge) (values : HList (LVal M) L.entry.ins)
    {source : Source M} {k : Nat} {events : List (Event M)}
    {out : HList (LVal M) L.entry.outs}
    (run : GRun M source (L.protocolAt M world values k) events (.returned out))
    {proof : List (M.Val L.unitTy)} {opened last : L.Reading M}
    (opens : (L.transport M (statementValues M L.verifier L.prover L.verifier
      (hideAll M L.verifier values))).opened proof = .ok opened)
    (reads : (L.transport M (statementValues M L.verifier L.prover L.verifier
      (hideAll M L.verifier values))).Reads opened (L.received events) last)
    (closes : (L.transport M (statementValues M L.verifier L.prover L.verifier
      (hideAll M L.verifier values))).closed last = .ok ()) :
    ∃ record, Alone M source L.verifier (L.verifies M world (hideAll M L.verifier values) proof)
      record (.returned (hideAll M L.verifier out)) := by
  have shown := flows_of_run run (L.protocolAt_shows M world values k)
  obtain ⟨mine, record, rfl, alone⟩ :=
    (L.transport M (statementValues M L.verifier L.prover L.verifier
      (hideAll M L.verifier values))).verifier_returns L.apart
      (L.protocolAt_verifier M world values k) run (L.verifier_gets_from_prover shown) reads
  have whole := alone.bind (f := fun out =>
      match (L.transport M (statementValues M L.verifier L.prover L.verifier
        (hideAll M L.verifier values))).closed out.2 with
      | .ok _ => (.done out.1 : Program M (HList (RV M L.verifier) L.entry.outs))
      | .error why => .halt why) (rest := []) (e := .returned (hideAll M L.verifier out))
    (by
      dsimp only
      rw [closes]
      exact .done)
  obtain ⟨resolved, plain⟩ := Alone.plain whole
  refine ⟨resolved, ?_⟩
  unfold verifies verifiesUnder
  dsimp only
  rw [opens]
  exact plain

/-- **Completeness of a scheme on a run.** For a scheme with no samples declared, a lawful
layout, a source, and a number `k` of attempts below the scheme's: where the protocol of the
scheme's runs at each number before `k` stops naming the prover with the reason `abort`, on a
run whose wire's values cross; and at `k` returns `out`, on a run whose wire's values cross
and whose recovered messages are what the recovery computes from the statement and what the
proof holds of that wire; then the prover of the scheme, alone against the source, returns its
part of `out` with a proof, and the verifier, alone on that proof, returns its part of `out`.
With a retry, the shape reaches the retried attempt at most once on a path. -/
theorem complete_on_run (world : Challenge) (values : HList (LVal M) L.entry.ins)
    (source : Source M) (k : Nat) (plain : L.declaration.samples.isEmpty = true)
    (lawful : L.LayoutLawful M) (within : k < L.attempts)
    (once : ∀ bound site, L.declaration.retry = some (bound, site) →
      L.entry.shape.atMostOnce site [] = true)
    (aborts : ∀ j, j < k → L.AbortsAt M world values source j)
    {events : List (Event M)} {out : HList (LVal M) L.entry.outs}
    (run : GRun M source (L.protocolAt M world values k) events (.returned out))
    (crosses : CrossesWire M (L.sent events)) (recovers : L.Recovers M values (L.sent events)) :
    L.RolesReturn M world values source out := by
  have shown := flows_of_run run (L.protocolAt_shows M world values k)
  obtain ⟨proof, fold⟩ := L.writes_sent lawful
    (statementValues M L.prover L.prover L.verifier (hideAll M L.prover values)) events shown
    crosses []
  obtain ⟨opened, last, opens, reads, closes⟩ :=
    L.carries_run M lawful world values run crosses _ recovers proof fold
  rw [L.statement_same M values] at opens reads closes
  obtain ⟨recordV, verifier⟩ := L.verifier_returns M world values run opens reads closes
  unfold RolesReturn
  rw [L.proves_plain M plain]
  cases declared : L.declaration.retry with
  | none =>
      have runK := run
      unfold protocolAt at runK
      rw [declared] at runK
      obtain ⟨mine, record, rfl, alone⟩ :=
        (L.transport M (statementValues M L.prover L.prover L.verifier
          (hideAll M L.prover values))).prover_returns
          (MProj.plain M (L.own_prover_projects M world values)) runK
          (L.prover_gets_nothing shown) fold
      obtain ⟨recordP, resolved⟩ := Alone.plain alone
      refine ⟨proof, recordP, recordV, ?_, verifier⟩
      unfold provesUnder retried
      rw [declared]
      exact resolved
  | some pair =>
      obtain ⟨bound, site⟩ := pair
      have below : k < bound := by
        unfold attempts at within
        rw [declared] at within
        exact within
      have projects : ∀ j, Proj M L.prover (fun out mine => mine = hideAll M L.prover out)
          (L.protocolAt M world values j)
          (Program.atAttempts M site (fun _ => j)
            (underRoles (L.proverLines M world (hideAll M L.prover values))
              (roleMeaning M L.admitted.program L.callee L.prover []
                (hideAll M L.prover values)))) := fun j => by
        unfold protocolAt
        rw [declared]
        exact MProj.atAttempts site _ (L.own_prover_projects M world values)
      have attempt : ∀ j,
          ((L.transport M (statementValues M L.prover L.prover L.verifier
            (hideAll M L.prover values))).writer L.verifier).run
              (Program.atAttempts M site (fun _ => j)
                (underRoles (L.proverLines M world (hideAll M L.prover values))
                  (roleMeaning M L.admitted.program L.callee L.prover []
                    (hideAll M L.prover values)))) [] =
            L.provesAt M (hideAll M L.prover values)
              (L.proverLines M world (hideAll M L.prover values)) site j := fun j => by
        unfold provesAt
        rw [underRoles_atAttempts site _ _ (L.proverLines_through M world _)]
      obtain ⟨mine, record, rfl, alone⟩ :=
        (L.transport M (statementValues M L.prover L.prover L.verifier
          (hideAll M L.prover values))).prover_returns (projects k) run
          (L.prover_gets_nothing shown) fold
      rw [attempt k] at alone
      have earlier : ∀ j, j < k → ∃ record why,
          Alone M source L.prover
            (L.provesAt M (hideAll M L.prover values)
              (L.proverLines M world (hideAll M L.prover values)) site j) record
            (.stopped why) ∧ why.isAbort = true := fun j before => by
        obtain ⟨tried, who, why, stopped, named, isAbort, fits⟩ := aborts j before
        have shownJ := flows_of_run stopped (L.protocolAt_shows M world values j)
        obtain ⟨held, written⟩ := L.writes_sent lawful
          (statementValues M L.prover L.prover L.verifier (hideAll M L.prover values)) tried
          shownJ fits []
        obtain ⟨recordJ, aloneJ⟩ :=
          (L.transport M (statementValues M L.prover L.prover L.verifier
            (hideAll M L.prover values))).prover_stops (projects j) stopped named
            (L.prover_gets_nothing shownJ) written
        rw [attempt j] at aloneJ
        exact ⟨recordJ, why, aloneJ, isAbort⟩
      obtain ⟨recordP, done⟩ := L.provesOwn_returns M world (hideAll M L.prover values)
        declared (once bound site declared) below earlier ⟨record, alone⟩
      exact ⟨proof, recordP, recordV, done, verifier⟩

end

end

end Lines

end Zkc.Core
