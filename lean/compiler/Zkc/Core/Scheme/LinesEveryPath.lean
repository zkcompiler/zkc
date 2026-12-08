module

public import Zkc.Core.Scheme.LinesKept

@[expose] public section

/-!
Where a scheme's protocol is complete on every path, the scheme is accepted at its first
attempt that does not abort, or a coin's draws run out there, or every attempt aborts.

`Lines.complete_on_run` asks things of runs of the protocol under a scheme's lines: one
returns, the ones before it abort, and their wires' values cross. A scheme's author knows the
protocol as written and the laws. `Lines.complete` has those as its hypotheses, for a scheme
that declares no samples, with a retry or without one, where its coins are derived, and for an
authored scheme.

**The protocol's hypothesis** (`Lines.CompleteFor`) is one automaton, at each number below the
scheme's attempts, over the protocol as written at that number (`Lines.writtenAt`): the
protocol's meaning with no retry, and with one the protocol with the retried attempt at the
number, in which the prover's private coins of the attempt are asked under the attempt's
frame, as the deployed prover asks them. The paths are those whose replies are, at a coin that
a role hears, any value that its law allows, and at every other value that the world gives, a
source's answer (`Source.Replies`); the source is one for every number, its answers differing
by the occurrence. The automaton's state is the wire of the path as the prover has it under
the scheme's lines (`Telling.wireStep`). It asks that each event meets `Lines.Meets` (a
message of the prover crosses; at a coin that a role hears, every valid value of its type is
one that its law allows there, and crosses; at every other given value the source has an
answer); that where the protocol returns, a condition holds of its results and the recovered
messages of the path are what the recovery computes from the statement and what the proof
holds of the path's wire (`Lines.Recovers`); and that it stops only where the scheme declares
a retry, naming the prover with the reason `abort` (`Lines.AbortStop`). So it is the
protocol's completeness, an abort of the retried attempt apart, together with the recovery's
correctness on the protocol's paths; a record that recovers nothing has it from a
`Process.Each` (`Lines.completeFor_of_each`).

**The theorem.** Where the layout is lawful, the shape reaches a retried attempt at most once
on a path and the statement's inputs cross, the scheme's outcome is one of three
(`Lines.Outcome`). At some number below its attempts, every number before which aborts
(`Lines.AbortsAt`), the scheme is accepted (`Lines.Accepted`: the run of the protocol under
the scheme's lines against the source at that number returns results that the condition holds
of, on which the prover of the scheme alone returns its part with a proof and the verifier
alone on that proof returns its part), or the scheme is derived and that run stops with a
coin's draws run out (`Lines.DrawsRunOut`); or the scheme declares a retry and every number
below its attempts aborts. A scheme with no retry has the one number `0`
(`Lines.Outcome.single`). A run against a source at a number is the only one, so where the
runs before a number abort and the run at it returns, the outcome is the accepted case at
that number (`Lines.Outcome.accepted`); the other two cases say of the runs what the runs
show, and no lemma is needed for them. Nothing here bounds how often a coin's
draws run out or how many attempts abort, and where every number aborts the retried prover's
stop is not stated. No hypothesis is about a run: a condition over the runs of the scheme
would be a condition on the one run that the transcript makes at each number.

**The proof.** With no retry the protocol under the scheme's lines is its telling line's run
on the protocol as written, the marks of an attempt resolved as the protocol as written
resolves them (`Marked.plain_run`). With a retry the telling line lets the prover's private
coins through, so it commutes with the numbering of the attempts and the protocol under the
line at a number is the line's run on the protocol at that number
(`Channel.LetsCoinsThrough.atAttemptsFrom`). For an authored scheme there is no line. The line
keeps the automaton (`Telling.run_kept` with `Lines.telling_kept`; for an authored scheme no
coin is heard and one automaton gives the other, `Lines.authored_kept`): below the line the
replies are the source's alone and the state is the wire that `Transport.wireOf` reads of the
events (`Lines.protocolAt_kept`). At each number a run is read off (`GRun.of_follows`), its
wire is the state reached, whose values cross where it returns and where it stops
(`Process.Follows.invariant`): it returns, aborts, or stops with a coin's draws run out
(`Lines.ends_of_kept`). The first number that does not abort is found by induction on the
bound (`firstEnd_or_all`), and `Lines.complete_on_run` at it gives the two roles.
-/

namespace Zkc.Core

/-- A coin's draws run out is no abort. -/
theorem Telling.Exhausted.not_abort {own : Key} {stop : List Role × Stop}
    (exhausted : Telling.Exhausted own stop) : stop.2.isAbort = false := by
  obtain ⟨at_, same⟩ := exhausted
  rw [same]
  rfl

/-- **The first number that does not abort, or every number aborts**: where each number below
a bound aborts or ends another way, either some number below the bound ends another way with
every number before it aborting, or every number below the bound aborts. -/
theorem firstEnd_or_all {abort ends : Nat → Prop} :
    ∀ (bound : Nat), (∀ j, j < bound → abort j ∨ ends j) →
      (∃ k, k < bound ∧ (∀ j, j < k → abort j) ∧ ends k) ∨ ∀ j, j < bound → abort j
  | 0, _ => .inr fun j below => absurd below (Nat.not_lt_zero j)
  | bound + 1, each => by
      rcases firstEnd_or_all bound (fun j below => each j (Nat.lt_succ_of_lt below)) with
        ⟨k, below, before, ended⟩ | all
      · exact .inl ⟨k, Nat.lt_succ_of_lt below, before, ended⟩
      · rcases each bound (Nat.lt_succ_self bound) with aborted | ended
        · refine .inr fun j below => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp below with earlier | rfl
          · exact all j earlier
          · exact aborted
        · exact .inl ⟨bound, Nat.lt_succ_self bound, all, ended⟩

namespace Lines

section
variable {V : Vocabulary} (M : Model V) (L : Lines V)

/-! ## The hypothesis -/

/-- **The protocol as written at a number of the retried attempt.** With no retry it is the
protocol as written, its meaning without the record of its run, and the number is not read.
With a retry it is the protocol with the retried attempt at the number `j`: the prover's
private coins inside the attempt are asked at their occurrences under the attempt's frame with
that number, and every other mark of an attempt is resolved as the protocol as written does.
`Lines.protocolAt` is this under the scheme's lines. -/
def writtenAt (values : HList (LVal M) L.entry.ins) (j : Nat) :
    Protocol M (HList (LVal M) L.entry.outs) :=
  match L.declaration.retry with
  | none => (protocolMeaning M L.admitted.program L.callee [] values).map Prod.fst
  | some (_, site) =>
      Marked.atAttempts M site L.prover (fun _ => j)
        (protocolMarked M L.admitted.program L.callee [] values)

theorem writtenAt_single (single : L.declaration.retry = none)
    (values : HList (LVal M) L.entry.ins) (j : Nat) :
    L.writtenAt M values j =
      (protocolMeaning M L.admitted.program L.callee [] values).map Prod.fst := by
  unfold writtenAt
  rw [single]

theorem writtenAt_retried {bound : Nat} {site : Site}
    (retried : L.declaration.retry = some (bound, site)) (values : HList (LVal M) L.entry.ins)
    (j : Nat) :
    L.writtenAt M values j =
      Marked.atAttempts M site L.prover (fun _ => j)
        (protocolMarked M L.admitted.program L.callee [] values) := by
  unfold writtenAt
  rw [retried]

/-- The protocol under the lines of a scheme with no retry: every mark resolved as the
protocol as written does. -/
theorem protocolAt_single (single : L.declaration.retry = none) (world : Challenge)
    (values : HList (LVal M) L.entry.ins) (k : Nat) :
    L.protocolAt M world values k =
      Marked.plain M (underLines (L.lines M world values)
        (protocolMarked M L.admitted.program L.callee [] values)) := by
  unfold protocolAt
  rw [single]

/-- The protocol under the lines of a retried scheme at a number. -/
theorem protocolAt_retried {bound : Nat} {site : Site}
    (retried : L.declaration.retry = some (bound, site)) (world : Challenge)
    (values : HList (LVal M) L.entry.ins) (k : Nat) :
    L.protocolAt M world values k =
      Marked.atAttempts M site L.prover (fun _ => k)
        (underLines (L.lines M world values)
          (protocolMarked M L.admitted.program L.callee [] values)) := by
  unfold protocolAt
  rw [retried]

/-- An authored scheme has no line. -/
theorem lines_authored (authored : L.derived = none) (world : Challenge)
    (values : HList (LVal M) L.entry.ins) : L.lines M world values = [] := by
  unfold lines
  rw [authored]

/-- The line of a derived scheme, where it derives its coins: its telling line, from the state
that the statement begins. -/
theorem lines_derived {d : L.DerivedPart} (some_ : L.derived = some d)
    (values : HList (LVal M) L.entry.ins) :
    L.lines M .derived values =
      [(d.telling M L).line L.apart Lines.tellsProver Lines.tellsVerifier Lines.tells
        (d.first M L
          (statementValues M L.prover L.prover L.verifier (hideAll M L.prover values)))] := by
  unfold lines
  rw [some_]

/-- **A stop that completeness allows a path**: the scheme declares a retry, and the stop names
the prover with the reason `abort`. A scheme with no retry is allowed none. -/
def AbortStop (stop : List Role × Stop) : Prop :=
  L.declaration.retry.isSome = true ∧ L.prover ∈ stop.1 ∧ stop.2.isAbort = true

/-- **The protocol as written is complete against a source**, for a condition on its results:
at every number below the scheme's attempts (one number with no retry), on every path whose
public coins range over their laws and whose other given values are the source's, each event
meets what completeness asks there (`Lines.Meets`); where it returns, the condition holds of
its results and the recovery computes the recovered messages of the path's wire; and it stops
only where the scheme declares a retry, naming the prover with the reason `abort`
(`Lines.AbortStop`). The source is one for every number: its answer at a private coin of the
prover inside the attempt is at the coin's occurrence under the attempt's frame, which holds
the number. -/
def CompleteFor (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop) : Prop :=
  ∀ j, j < L.attempts →
    Process.Follows (Source.Replies M source) (fun _ op => L.Meets M source op)
      (fun wire op reply =>
        wire ++ Telling.wireStep L.prover L.verifier Lines.tellsProver op reply)
      (fun wire out => post out ∧ L.Recovers M values wire) (fun _ stop => L.AbortStop stop) []
      (L.writtenAt M values j)

/-- **For a record that recovers nothing, the hypothesis is a condition on each event, on the
results and on the stops**: the recovery's condition holds of every wire. -/
theorem completeFor_of_each (none_ : L.recovered = []) (values : HList (LVal M) L.entry.ins)
    (source : Source M) (post : HList (LVal M) L.entry.outs → Prop)
    (each : ∀ j, j < L.attempts →
      (L.writtenAt M values j).Each (Source.Replies M source) (L.Meets M source) post
        L.AbortStop) :
    L.CompleteFor M values source post := fun j below =>
  Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
    (fun wire _ done => ⟨done, L.recovers_of_none M none_ values wire⟩) (fun _ _ stop => stop)
    _ _ (Process.Each.follows _ _ [] (each j below))

/-- The protocol as written at a number has the events of the entry's shape above every line,
whatever the replies: at occurrences of the program, and a private coin of the prover inside
the retried attempt at its occurrence under the attempt's frame. -/
theorem writtenAt_ofShape (values : HList (LVal M) L.entry.ins) (j : Nat) :
    (L.writtenAt M values j).Each (fun _ _ => True)
      (GOp.OfShapeUnlined (M := M) (L.entry.shape.events [] id)) (fun _ => True)
      (fun _ => True) := by
  cases retried : L.declaration.retry with
  | none =>
      rw [L.writtenAt_single M retried, ← protocolMarked_plain]
      exact Process.Each.mono (fun _ _ _ => trivial) (fun _ ok => ok.unlined) (fun _ ok => ok)
        (fun _ ok => ok) (Marked.plain_follows (M := M) _ () (L.entry_written M values))
  | some declared =>
      obtain ⟨bound, site⟩ := declared
      rw [L.writtenAt_retried M retried]
      refine Process.Each.mono (fun _ _ _ => trivial) (fun _ both => ⟨?_, both.2⟩)
        (fun _ ok => ok) (fun _ ok => ok)
        (Protocol.each_matchesShape _
          (protocolMarked_atAttempts_matchesShape M L.admitted.program L.callee [] values site
            L.prover _)
          (Marked.atAttemptsFrom_occsIn _ none
            (protocolMarked_occsOfProgram M L.admitted.program L.callee []
              (fun _ inside => nomatch inside) values)))
      obtain ⟨at_, program, moved⟩ := both.1
      rcases moved with same | ⟨number, same⟩
      · rw [same]
        exact Occurrence.unlined_ofProgram program
      · rw [same]
        exact (Occurrence.unlined_ofProgram program).under_attempt _ _

/-- The hypothesis at a number, with the shape's events. -/
theorem writtenAt_follows (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop) (complete : L.CompleteFor M values source post)
    (j : Nat) (below : j < L.attempts) :
    Process.Follows (Source.Replies M source)
      (fun _ op => L.Meets M source op ∧
        GOp.OfShapeUnlined (M := M) (L.entry.shape.events [] id) op)
      (fun wire op reply =>
        wire ++ Telling.wireStep L.prover L.verifier Lines.tellsProver op reply)
      (fun wire out => post out ∧ L.Recovers M values wire) (fun _ stop => L.AbortStop stop) []
      (L.writtenAt M values j) :=
  Process.Follows.withEach _ _ (complete j below)
    (Process.Each.mono (fun _ _ _ => trivial) (fun _ ok => ok) (fun _ ok => ok)
      (fun _ ok => ok) (L.writtenAt_ofShape M values j))

/-! ## The protocol under the lines at a number -/

/-- **Under the lines of an authored scheme, a protocol that meets the hypothesis's automaton
meets the one below**: an authored scheme has no line and no coin of it is heard, so on every
path of the source's replies every value that the prover gives crosses and the source has an
answer at every value asked of it. -/
theorem authored_kept (authored : L.derived = none) (source : Source M) {A : Type}
    {onDone : Transport.Wire M → A → Prop}
    {onStop : Transport.Wire M → List Role × Stop → Prop} (p : Protocol M A)
    (written : Process.Follows (Source.Replies M source)
      (fun _ op => L.Meets M source op ∧
        GOp.OfShapeUnlined (M := M) (L.entry.shape.events [] id) op)
      (fun wire op reply =>
        wire ++ Telling.wireStep L.prover L.verifier Lines.tellsProver op reply)
      onDone onStop [] p) :
    Process.Follows (Source.Gives M source) (fun _ op => Telling.Below L.prover source op)
      (Telling.wireAfter L.prover L.verifier) onDone onStop [] p := by
  refine Process.Follows.simulates (fun above below => below = above)
    (fun above below op same meets => ?_) (fun _ _ _ same done => same ▸ done)
    (fun _ _ _ same stop => same ▸ stop) _ [] [] rfl written
  subst same
  cases op with
  | flow kind giver getters at_ τ x =>
      obtain ⟨_, unlined, crosses⟩ := L.meets_flow M source meets
      exact ⟨crosses, fun u _ => ⟨trivial,
        Telling.wireAfter_flow L.prover L.verifier Lines.tellsProver below unlined u⟩⟩
  | given kind owner hearers at_ ins payload τ =>
      have other : ∀ law, kind = .coin law → ¬(owner = L.verifier ∧ L.prover ∈ hearers) := by
        intro law same
        subst same
        obtain ⟨e, inside, _, _, _, ofClass⟩ := meets.2.2
        exact L.unheard authored e inside law owner hearers ofClass
      obtain ⟨answers, lifts⟩ := L.meets_others M source meets other
      exact ⟨answers, fun v given => ⟨lifts v given,
        Telling.wireAfter_other L.prover L.verifier Lines.tellsProver below other v⟩⟩

/-- **The protocol under the lines of a scheme at a number, on every path of a source's
replies**: every value that the prover gives crosses, the source has an answer at every value
asked of it, and the protocol returns results that the condition holds of, with the recovery's
condition on the wire of the events, or stops as the hypothesis allows, or, where the scheme
is derived, with a coin's draws run out. With no retry the protocol under the lines is the
telling line's run on the protocol as written (`Marked.plain_run`); with a retry the line lets
the prover's private coins through, so the protocol under the line at a number is the line's
run on the protocol at that number (`Channel.LetsCoinsThrough.atAttemptsFrom`). -/
theorem protocolAt_kept (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop)
    (statement : ∀ input, input ∈ inputsStatement M L.prover L.verifier values →
      Ty.Crosses M.toCarriers input.1 input.2)
    (complete : L.CompleteFor M values source post) (j : Nat) (below : j < L.attempts) :
    Process.Follows (Source.Gives M source) (fun _ op => Telling.Below L.prover source op)
      (Telling.wireAfter L.prover L.verifier)
      (fun wire out => post out ∧ L.Recovers M values wire)
      (fun _ stop => L.AbortStop stop ∨
        (L.derived.isSome = true ∧ Telling.Exhausted Lines.tells stop)) []
      (L.protocolAt M .derived values j) := by
  have written := L.writtenAt_follows M values source post complete j below
  by_cases authored : L.derived = none
  · have same : L.protocolAt M .derived values j = L.writtenAt M values j := by
      cases retried : L.declaration.retry with
      | none =>
          rw [L.protocolAt_single M retried, L.writtenAt_single M retried,
            L.lines_authored M authored]
          exact protocolMarked_plain M _ _ _ _
      | some declared =>
          obtain ⟨bound, site⟩ := declared
          rw [L.protocolAt_retried M retried, L.writtenAt_retried M retried,
            L.lines_authored M authored]
          rfl
    rw [same]
    exact Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok) (fun _ _ done => done)
      (fun _ _ stop => .inl stop) _ _ (L.authored_kept M authored source _ written)
  · obtain ⟨d, some_⟩ : ∃ d : L.DerivedPart, L.derived = some d := by
      cases found : L.derived with
      | none => exact absurd found authored
      | some d => exact ⟨d, rfl⟩
    have leaves := (L.derivedCover some_).units
    have numbers := (L.derivedCover some_).statementLabels
    have types := inputsStatement_types (M := M) L.prover L.verifier values
    have statementSame :
        statementValues M L.prover L.prover L.verifier (hideAll M L.prover values) =
          inputsStatement M L.prover L.verifier values :=
      statementValues_hideAll M (.inl rfl) values
    obtain ⟨s₀, first, valid⟩ :=
      Derived.first_valid M L d (inputsStatement M L.prover L.verifier values)
        (leaves bytesTy List.mem_cons_self) statement
        (fun input inside => leaves input.1 (List.mem_cons_of_mem _ (List.mem_append_left _
          (by
            have at_ : input.1 ∈ (inputsStatement M L.prover L.verifier values).map (·.1) :=
              List.mem_map.mpr ⟨input, inside, rfl⟩
            rw [types] at at_
            exact at_))))
        (fun i within => numbers i (by
          have length := congrArg List.length types
          rw [List.length_map] at length
          rw [length] at within
          exact within))
    have same : L.protocolAt M .derived values j =
        (((d.telling M L).onProtocol L.prover L.verifier Lines.tellsProver
          Lines.tellsVerifier Lines.tells).run (L.writtenAt M values j) s₀).map Prod.fst := by
      cases retried : L.declaration.retry with
      | none =>
          rw [L.protocolAt_single M retried, L.writtenAt_single M retried,
            L.lines_derived M some_, statementSame, first]
          show Marked.plain M ((((d.telling M L).onProtocol L.prover L.verifier
            Lines.tellsProver Lines.tellsVerifier Lines.tells).marked.run _ s₀).map
              Prod.fst) = _
          rw [Marked.plain_map, Marked.plain_run, protocolMarked_plain]
      | some declared =>
          obtain ⟨bound, site⟩ := declared
          rw [L.protocolAt_retried M retried, L.writtenAt_retried M retried,
            L.lines_derived M some_, statementSame, first]
          exact ((d.telling M L).onProtocol_letsCoinsThrough L.apart Lines.tellsProver
            Lines.tellsVerifier Lines.tells).atAttemptsFrom site _ none _ s₀
    rw [same]
    refine (Process.Follows.map_iff _ _ _).mpr ?_
    exact Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
      (fun _ _ done => done.1)
      (fun _ _ stop => stop.imp (fun allowed => allowed) fun exhausted =>
        ⟨by rw [some_]; rfl, exhausted⟩)
      _ _
      ((d.telling M L).run_kept L.apart (L.telling_kept M some_ source) Lines.tellsProver
        Lines.tellsVerifier Lines.tells
        (fun _ _ _ _ _ _ meets => L.meets_flow M source meets)
        (fun _ _ _ _ _ _ meets hears v valid => L.meets_heard M source meets.1 hears v valid)
        (fun _ _ _ _ _ _ _ meets other => L.meets_others M source meets other) _ s₀ [] valid
        written)

/-- The values of the wire after an event below the lines cross, where those before it do and
a value that the prover gives crosses. -/
theorem crossesWire_after (source : Source M) (wire : Transport.Wire M) (op : GOp M)
    (reply : (GSig M).Reply op) (crosses : CrossesWire M wire)
    (below : Telling.Below L.prover source op) :
    CrossesWire M (Telling.wireAfter L.prover L.verifier wire op reply) := by
  refine crossesWire_append M wire _ crosses ?_
  cases op with
  | flow kind giver getters at_ τ x =>
      simp only [Event.ofStep, Transport.wireOf]
      split
      · next message => exact ⟨below message.1, trivial⟩
      · split
        · next told => exact ⟨below told.1, trivial⟩
        · trivial
  | given => trivial

/-! ## The conclusion -/

/-- **A scheme is accepted at a number**, at inputs, against a source, for a condition on the
results: the run of the protocol under the scheme's lines against the source at that number
returns results that the condition holds of, and the two roles do their parts of them, each
alone (`Lines.RolesReturn`). -/
def Accepted (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop) (k : Nat) : Prop :=
  ∃ events out,
    GRun M source (L.protocolAt M .derived values k) events (.returned out) ∧ post out ∧
      L.RolesReturn M .derived values source out

/-- **A coin's draws run out at a number**: the scheme is derived, and the run of the protocol
under its lines against the source at that number stops at a coin whose draws gave no value up
to the bound. -/
def DrawsRunOut (values : HList (LVal M) L.entry.ins) (source : Source M) (k : Nat) : Prop :=
  L.derived.isSome = true ∧
    ∃ events who why,
      GRun M source (L.protocolAt M .derived values k) events (.stopped who why) ∧
        Telling.Exhausted Lines.tells (who, why)

/-- **How a scheme whose protocol is complete ends**, against a source: at some number below
its attempts, every number before which aborts (`Lines.AbortsAt`), it is accepted or a coin's
draws run out; or it declares a retry and every number below its attempts aborts. A scheme
with no retry has one number, so of it this is the first case at the number `0`
(`Lines.Outcome.single`). A run at a number is the only one, so the accepted case follows
from the outcome and the runs (`Lines.Outcome.accepted`); the other two cases are statements
about runs. -/
def Outcome (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop) : Prop :=
  (∃ k, k < L.attempts ∧ (∀ j, j < k → L.AbortsAt M .derived values source j) ∧
      (L.Accepted M values source post k ∨ L.DrawsRunOut M values source k)) ∨
    (L.declaration.retry.isSome = true ∧
      ∀ j, j < L.attempts → L.AbortsAt M .derived values source j)

variable {M L}

/-- **Of a scheme with no retry, the outcome is at the number `0`**: it is accepted there, or
a coin's draws run out there. -/
theorem Outcome.single {values : HList (LVal M) L.entry.ins} {source : Source M}
    {post : HList (LVal M) L.entry.outs → Prop} (outcome : L.Outcome M values source post)
    (single : L.declaration.retry = none) :
    L.Accepted M values source post 0 ∨ L.DrawsRunOut M values source 0 := by
  rcases outcome with ⟨k, below, _, ends⟩ | ⟨retried, _⟩
  · unfold attempts at below
    rw [single] at below
    obtain rfl : k = 0 := Nat.lt_one_iff.mp below
    exact ends
  · rw [single] at retried
    cases retried

/-- **The accepted case, from the outcome and the runs**: accepted at a number, where the run
at each number before it aborts and the run at it returns. A run against a source at a number is the
only one (`GRun.unique`), a coin's draws run out is no abort, and so no other case of the
outcome is left. The premise is the theorem's conclusion: runs alone do not give that the two
roles do their parts. -/
theorem Outcome.accepted {values : HList (LVal M) L.entry.ins} {source : Source M}
    {post : HList (LVal M) L.entry.outs → Prop} (outcome : L.Outcome M values source post)
    {k : Nat} (below : k < L.attempts)
    (aborts : ∀ j, j < k → L.AbortsAt M .derived values source j)
    {events : List (Event M)} {out : HList (LVal M) L.entry.outs}
    (run : GRun M source (L.protocolAt M .derived values k) events (.returned out)) :
    L.Accepted M values source post k := by
  rcases outcome with ⟨k', _, before, ends⟩ | ⟨_, all⟩
  · rcases Nat.lt_trichotomy k' k with earlier | rfl | later
    · obtain ⟨_, _, _, aborted, _, isAbort, _⟩ := aborts k' earlier
      rcases ends with ⟨_, _, returned, _⟩ | ⟨_, _, _, _, stopped, exhausted⟩
      · cases (GRun.unique M returned aborted).2
      · obtain ⟨rfl, rfl⟩ := GEnd.stopped.inj (GRun.unique M stopped aborted).2
        rw [exhausted.not_abort] at isAbort
        cases isAbort
    · rcases ends with accepted | ⟨_, _, _, _, stopped, _⟩
      · exact accepted
      · cases (GRun.unique M run stopped).2
    · obtain ⟨_, _, _, aborted, _⟩ := before k later
      cases (GRun.unique M run aborted).2
  · obtain ⟨_, _, _, aborted, _⟩ := all k below
    cases (GRun.unique M run aborted).2

/-- An authored scheme has no line whose draws could run out. -/
theorem not_drawsRunOut_of_authored {values : HList (LVal M) L.entry.ins} {source : Source M}
    (authored : L.derived = none) (k : Nat) : ¬L.DrawsRunOut M values source k := by
  intro runsOut
  have derived := runsOut.1
  rw [authored] at derived
  cases derived

variable (M L)

/-! ## The theorem -/

/-- **At a number, the run of the protocol under the lines returns, aborts, or stops with a
coin's draws run out**, from the protocol under the lines on every path of the source's
replies: it returns results that the condition holds of, on a run whose wire's values cross
and whose recovered messages the recovery computes; or the scheme declares a retry and the run
aborts (`Lines.AbortsAt`); or a coin's draws run out. -/
theorem ends_of_kept (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop) (j : Nat)
    (kept : Process.Follows (Source.Gives M source)
      (fun _ op => Telling.Below L.prover source op) (Telling.wireAfter L.prover L.verifier)
      (fun wire out => post out ∧ L.Recovers M values wire)
      (fun _ stop => L.AbortStop stop ∨
        (L.derived.isSome = true ∧ Telling.Exhausted Lines.tells stop)) []
      (L.protocolAt M .derived values j)) :
    (L.declaration.retry.isSome = true ∧ L.AbortsAt M .derived values source j) ∨
      ((∃ events out,
        GRun M source (L.protocolAt M .derived values j) events (.returned out) ∧ post out ∧
          CrossesWire M (L.sent events) ∧ L.Recovers M values (L.sent events)) ∨
        L.DrawsRunOut M values source j) := by
  have crossing := Process.Follows.invariant (CrossesWire M)
    (fun wire op reply crosses below _ => L.crossesWire_after M source wire op reply crosses below)
    _ [] trivial kept
  obtain ⟨events, ends⟩ :=
    GRun.of_follows (source := source)
      (step := fun wire e => wire ++ Transport.wireOf L.prover L.verifier L.prover [e])
      (fun _ _ _ _ _ _ _ _ below => below) _ [] crossing
  rw [Transport.wireOf_foldl, List.nil_append] at ends
  rcases ends with ⟨out, run, ⟨holds, recovers⟩, crosses⟩ | ⟨who, why, run, stop, crosses⟩
  · exact .inr (.inl ⟨events, out, run, holds, crosses, recovers⟩)
  · rcases stop with ⟨retried, named, isAbort⟩ | ⟨derived, exhausted⟩
    · exact .inl ⟨retried, events, who, why, run, named, isAbort, crosses⟩
    · exact .inr (.inr ⟨derived, events, who, why, run, exhausted⟩)

/-- **Where a scheme's protocol is complete on every path, at each number of its attempts, the
scheme ends in one of three ways** (`Lines.Outcome`). For a scheme that declares no samples,
with a lawful layout, whose shape reaches a retried attempt at most once on a path, at inputs
whose statement crosses, against a source: where the protocol as written is complete against
the source for a condition on its results (`Lines.CompleteFor`), then

- at some number below the scheme's attempts, every number before which aborts, the scheme is
  accepted (`Lines.Accepted`: the run of the protocol under the scheme's lines returns results
  that the condition holds of, and on it the prover of the scheme, alone against the source,
  returns its part with a proof and the verifier, alone on that proof, returns its part), or
  the scheme is derived and a coin's draws run out there (`Lines.DrawsRunOut`); or
- the scheme declares a retry and every number below its attempts aborts.

Of a scheme with no retry this is that it is accepted or a coin's draws run out
(`Lines.Outcome.single`). A run at a number being the only one, the accepted case follows
where the runs before a number abort and the run at it returns (`Lines.Outcome.accepted`). No
hypothesis is about a run. Where every number aborts,
the retried prover stops; that stop is not stated here. -/
theorem complete (plain : L.declaration.samples.isEmpty = true) (lawful : L.LayoutLawful M)
    (once : ∀ bound site, L.declaration.retry = some (bound, site) →
      L.entry.shape.atMostOnce site [] = true)
    (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop)
    (statement : ∀ input, input ∈ inputsStatement M L.prover L.verifier values →
      Ty.Crosses M.toCarriers input.1 input.2)
    (complete : L.CompleteFor M values source post) :
    L.Outcome M values source post := by
  rcases firstEnd_or_all L.attempts (fun j below =>
      L.ends_of_kept M values source post j
        (L.protocolAt_kept M values source post statement complete j below)) with
    ⟨k, below, before, ended⟩ | all
  · refine .inl ⟨k, below, fun j earlier => (before j earlier).2, ?_⟩
    rcases ended with ⟨events, out, run, holds, crosses, recovers⟩ | runsOut
    · exact .inl ⟨events, out, run, holds,
        L.complete_on_run M .derived values source k plain lawful below once
          (fun j earlier => (before j earlier).2) run crosses recovers⟩
    · exact .inr runsOut
  · refine .inr ⟨?_, fun j below => (all j below).2⟩
    cases retried : L.declaration.retry with
    | some _ => rfl
    | none =>
        have one : 0 < L.attempts := by
          unfold attempts
          rw [retried]
          exact Nat.zero_lt_one
        have isSome := (all 0 one).1
        rw [retried] at isSome
        cases isSome

end

end Lines

end Zkc.Core
