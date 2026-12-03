module

public import Zkc.Core.Scheme.LinesKept

@[expose] public section

/-!
Where a scheme's protocol is complete on every path, the scheme is accepted or a coin's draws
run out.

`Lines.complete_on_run` asks things of runs of the protocol under a scheme's lines: one
returns, and its wire's values cross. A scheme's author knows the protocol as written and the
laws. `Lines.complete` has those as its hypotheses, for a scheme that declares no retry and no
samples, where its coins are derived, and for an authored scheme.

**The protocol's hypothesis** (`Lines.CompleteFor`) is one automaton over the protocol as
written (`protocolMeaning`), on every path whose replies are, at a coin that a role hears, any
value that its law allows, and at every other value that the world gives, a source's answer
(`Source.Replies`). Its state is the wire of the path as the prover has it under the scheme's
lines (`Telling.wireStep`). It asks that the protocol never stops; that each event meets
`Lines.Meets` (a message of the prover crosses; at a coin that a role hears, every valid value
of its type is one that its law allows there, and crosses; at every other given value the
source has an answer); and that where it returns, a condition holds of its results and the
recovered messages of the path are what the recovery computes from the statement and what the
proof holds of the path's wire (`Lines.Recovers`). So it is the protocol's completeness
together with the recovery's correctness on the protocol's paths; a record that recovers
nothing has it from a `Process.Each` (`Lines.completeFor_of_each`).

**The theorem.** Where the layout is lawful and the statement's inputs cross, the scheme is
accepted (`Lines.Accepted`: there is a run of the protocol under the scheme's lines against
the source that returns results that the condition holds of, on which the prover of the scheme
alone returns its part with a proof and the verifier alone on that proof returns its part), or
the scheme is derived and that protocol has a run that stops with a coin's draws run out
(`Lines.DrawsRunOut`). A run against a source is the only one, so the two exclude each other:
of the two, the first holds where the protocol under the lines returns
(`Lines.accepted_of_run`) and of an authored scheme (`Lines.accepted_of_authored`). Nothing
here bounds how often a coin's draws run out. No hypothesis is about a run: a condition over the runs of the scheme
would be a condition on the one run that the transcript makes.

**The proof.** The scheme declares no retry, so the protocol under its lines is its telling
line's run on the protocol as written, the marks of an attempt resolved as the protocol as
written resolves them (`Marked.plain_run`), or the protocol as written for an authored
scheme. The line keeps the automaton (`Telling.run_kept` with `Lines.telling_kept`; for an
authored scheme no coin is heard and one automaton gives the other,
`Process.Follows.simulates`): below the line the replies are the source's alone and the state
is the wire that `Transport.wireOf` reads of the events. A run is read off
(`GRun.of_follows`), its wire is the state reached, whose values cross
(`Process.Follows.invariant`), and `Lines.complete_on_run` at the number `0` gives the two
roles.
-/

namespace Zkc.Core

namespace Lines

section
variable {V : Vocabulary} (M : Model V) (L : Lines V)

/-- **The protocol as written is complete against a source**, for a condition on its results:
on every path whose public coins range over their laws and whose other given values are the
source's, it never stops, each event meets what completeness asks there (`Lines.Meets`), and
where it returns the condition holds of its results and the recovery computes the recovered
messages of the path's wire. -/
def CompleteFor (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop) : Prop :=
  Process.Follows (Source.Replies M source) (fun _ op => L.Meets M source op)
    (fun wire op reply =>
      wire ++ Telling.wireStep L.prover L.verifier Lines.tellsProver op reply)
    (fun wire result => post result.1 ∧ L.Recovers M values wire) (fun _ _ => False) []
    (protocolMeaning M L.admitted.program L.callee [] values)

/-- **For a record that recovers nothing, the hypothesis is a condition on each event and on
the results**: the recovery's condition holds of every wire. -/
theorem completeFor_of_each (none_ : L.recovered = []) (values : HList (LVal M) L.entry.ins)
    (source : Source M) (post : HList (LVal M) L.entry.outs → Prop)
    (each : (protocolMeaning M L.admitted.program L.callee [] values).Each
      (Source.Replies M source) (L.Meets M source) (fun result => post result.1)
      (fun _ => False)) :
    L.CompleteFor M values source post :=
  Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
    (fun wire _ done => ⟨done, L.recovers_of_none M none_ values wire⟩) (fun _ _ stop => stop)
    _ _ (Process.Each.follows _ _ [] each)

/-- The protocol as written, without the record of its run, has the events of the entry's
shape at occurrences of the program, whatever the replies. -/
theorem written_ofShape (values : HList (LVal M) L.entry.ins) :
    (Marked.plain M (protocolMarked M L.admitted.program L.callee [] values)).Each
      (fun _ _ => True) (GOp.OfShape (M := M) (L.entry.shape.events [] id)) (fun _ => True)
      (fun _ => True) :=
  Marked.plain_follows (M := M) _ () (L.entry_written M values)

/-- The hypothesis, on the protocol as written without its record and with the shape's
events. -/
theorem written_follows (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop) (complete : L.CompleteFor M values source post) :
    Process.Follows (Source.Replies M source)
      (fun _ op => L.Meets M source op ∧
        GOp.OfShape (M := M) (L.entry.shape.events [] id) op)
      (fun wire op reply =>
        wire ++ Telling.wireStep L.prover L.verifier Lines.tellsProver op reply)
      (fun wire out => post out ∧ L.Recovers M values wire) (fun _ _ => False) []
      (Marked.plain M (protocolMarked M L.admitted.program L.callee [] values)) := by
  refine Process.Follows.withEach _ _ ?_
    (Process.Each.mono (fun _ _ _ => trivial) (fun _ ok => ok) (fun _ ok => ok)
      (fun _ ok => ok) (L.written_ofShape M values))
  rw [protocolMarked_plain]
  exact (Process.Follows.map_iff _ _ _).mpr complete

/-- **The protocol under the lines of a scheme with no retry, on every path of a source's
replies**: every value that the prover gives crosses, the source has an answer at every value
asked of it, and the protocol returns results that the condition holds of, with the recovery's
condition on the wire of the events, or stops with a coin's draws run out. -/
theorem protocolAt_kept (single : L.declaration.retry = none)
    (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop)
    (statement : ∀ input, input ∈ inputsStatement M L.prover L.verifier values →
      Ty.Crosses M.toCarriers input.1 input.2)
    (complete : L.CompleteFor M values source post) (k : Nat) :
    Process.Follows (Source.Gives M source) (fun _ op => Telling.Below L.prover source op)
      (Telling.wireAfter L.prover L.verifier)
      (fun wire out => post out ∧ L.Recovers M values wire)
      (fun _ stop => L.derived.isSome = true ∧ Telling.Exhausted Lines.tells stop) []
      (L.protocolAt M .derived values k) := by
  have written := L.written_follows M values source post complete
  unfold protocolAt
  rw [single]
  dsimp only
  unfold lines
  split
  · next authored =>
      refine Process.Follows.simulates (fun above below => below = above)
        (fun above below op same meets => ?_) (fun _ _ _ same done => same ▸ done)
        (fun _ _ _ _ stop => stop.elim) _ [] [] rfl written
      subst same
      cases op with
      | flow kind giver getters at_ τ x =>
          obtain ⟨_, program, crosses⟩ := L.meets_flow M source meets
          exact ⟨crosses, fun u _ => ⟨trivial,
            Telling.wireAfter_flow L.prover L.verifier Lines.tellsProver below program u⟩⟩
      | given kind owner hearers at_ ins payload τ =>
          have other : ∀ law, kind = .coin law → ¬(owner = L.verifier ∧ L.prover ∈ hearers) := by
            intro law same
            subst same
            obtain ⟨e, inside, _, _, ofClass⟩ := meets.2.2
            exact L.unheard authored e inside law owner hearers ofClass
          obtain ⟨answers, lifts⟩ := L.meets_others M source meets other
          exact ⟨answers, fun v given => ⟨lifts v given,
            Telling.wireAfter_other L.prover L.verifier Lines.tellsProver below other v⟩⟩
  · next d some_ =>
      obtain ⟨leaves, _, _, numbers⟩ := L.derived_covered some_
      have types := inputsStatement_types (M := M) L.prover L.verifier values
      have same :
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
          (fun j below => numbers j (by
            have length := congrArg List.length types
            rw [List.length_map] at length
            rw [length] at below
            exact below))
      show Process.Follows _ _ _ _ _ _
        (Marked.plain M (underLines [(d.telling M L).line L.apart Lines.tellsProver
          Lines.tellsVerifier Lines.tells (d.first M L (statementValues M L.prover L.prover
            L.verifier (hideAll M L.prover values)))] _))
      rw [same, first]
      show Process.Follows _ _ _ _ _ _
        (Marked.plain M ((((d.telling M L).onProtocol L.prover L.verifier Lines.tellsProver
          Lines.tellsVerifier Lines.tells).marked.run _ s₀).map (·.1)))
      rw [Marked.plain_map, Marked.plain_run]
      refine (Process.Follows.map_iff _ _ _).mpr ?_
      exact Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
        (fun _ _ done => done.1) (fun _ _ stop => ⟨by rw [some_]; rfl, stop⟩) _ _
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

/-- **A scheme is accepted**, at inputs, against a source, for a condition on the results:
there is a run of the protocol under the scheme's lines against the source that returns
results that the condition holds of, on which the two roles do their parts, each alone
(`Lines.RolesReturn`). -/
def Accepted (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop) : Prop :=
  ∃ events out,
    GRun M source (L.protocolAt M .derived values 0) events (.returned out) ∧ post out ∧
      L.RolesReturn M .derived values source out

/-- **A coin's draws run out**: the scheme is derived, and the protocol under its lines has a
run against the source that stops at a coin whose draws gave no value up to the bound. -/
def DrawsRunOut (values : HList (LVal M) L.entry.ins) (source : Source M) : Prop :=
  L.derived.isSome = true ∧
    ∃ events who why,
      GRun M source (L.protocolAt M .derived values 0) events (.stopped who why) ∧
        Telling.Exhausted Lines.tells (who, why)

/-- **Of the theorem's two conclusions, the first holds where the protocol under the lines
returns**: a run against a source is the only one (`GRun.unique`), so a run that returns
leaves no run in which a coin's draws run out. The premise is the theorem's conclusion; a run
that returns does not alone give that the two roles do their parts. -/
theorem accepted_of_run {values : HList (LVal M) L.entry.ins} {source : Source M}
    {post : HList (LVal M) L.entry.outs → Prop}
    (either : L.Accepted M values source post ∨ L.DrawsRunOut M values source)
    {events : List (Event M)} {out : HList (LVal M) L.entry.outs}
    (run : GRun M source (L.protocolAt M .derived values 0) events (.returned out)) :
    L.Accepted M values source post := by
  rcases either with accepted | ⟨_, _, _, _, stopped, _⟩
  · exact accepted
  · cases (GRun.unique M run stopped).2

/-- **Of the theorem's two conclusions, the first holds of an authored scheme**: it has no line
whose draws could run out. The premise is the theorem's conclusion. -/
theorem accepted_of_authored {values : HList (LVal M) L.entry.ins} {source : Source M}
    {post : HList (LVal M) L.entry.outs → Prop} (authored : L.derived = none)
    (either : L.Accepted M values source post ∨ L.DrawsRunOut M values source) :
    L.Accepted M values source post := by
  rcases either with accepted | ⟨derived, _⟩
  · exact accepted
  · rw [authored] at derived
    cases derived

/-- **From the protocol under the lines on every path of a source's replies, the scheme is
accepted or a coin's draws run out.** -/
theorem complete_of_kept (plain : L.declaration.samples.isEmpty = true)
    (single : L.declaration.retry = none) (lawful : L.LayoutLawful M)
    (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop)
    (kept : Process.Follows (Source.Gives M source)
      (fun _ op => Telling.Below L.prover source op) (Telling.wireAfter L.prover L.verifier)
      (fun wire out => post out ∧ L.Recovers M values wire)
      (fun _ stop => L.derived.isSome = true ∧ Telling.Exhausted Lines.tells stop) []
      (L.protocolAt M .derived values 0)) :
    L.Accepted M values source post ∨ L.DrawsRunOut M values source := by
  have crossing := Process.Follows.invariant (CrossesWire M)
    (fun wire op reply crosses below _ => L.crossesWire_after M source wire op reply crosses below)
    _ [] trivial kept
  obtain ⟨events, ends⟩ :=
    GRun.of_follows (source := source)
      (step := fun wire e => wire ++ Transport.wireOf L.prover L.verifier L.prover [e])
      (fun _ _ _ _ _ _ _ _ below => below) _ [] crossing
  rw [Transport.wireOf_foldl, List.nil_append] at ends
  rcases ends with ⟨out, run, ⟨holds, recovers⟩, crosses⟩ | ⟨who, why, run, ⟨derived, exhausted⟩, _⟩
  · exact .inl ⟨events, out, run, holds,
      L.complete_on_run M .derived values source 0 plain lawful
        (by unfold attempts; rw [single]; exact Nat.zero_lt_one)
        (fun bound site declared => by rw [single] at declared; cases declared)
        (fun j before => absurd before (Nat.not_lt_zero j)) run crosses recovers⟩
  · exact .inr ⟨derived, events, who, why, run, exhausted⟩

/-- **Where a scheme's protocol is complete on every path, the scheme is accepted or a coin's
draws run out.** For a scheme that declares no samples and no retry, with a lawful layout, at
inputs whose statement crosses, against a source: where the protocol as written is complete
against the source for a condition on its results (`Lines.CompleteFor`), the scheme is
accepted (`Lines.Accepted`: a run of the protocol under the scheme's lines returns results
that the condition holds of, and on it the prover of the scheme, alone against the source,
returns its part with a proof and the verifier, alone on that proof, returns its part), or the
scheme is derived and that protocol has a run that stops with a coin's draws run out
(`Lines.DrawsRunOut`). The two exclude each other, a run against a source being the only one:
of the two, the first holds where the protocol under the lines returns
(`Lines.accepted_of_run`) and of an authored scheme (`Lines.accepted_of_authored`). -/
theorem complete (plain : L.declaration.samples.isEmpty = true)
    (single : L.declaration.retry = none) (lawful : L.LayoutLawful M)
    (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop)
    (statement : ∀ input, input ∈ inputsStatement M L.prover L.verifier values →
      Ty.Crosses M.toCarriers input.1 input.2)
    (complete : L.CompleteFor M values source post) :
    L.Accepted M values source post ∨ L.DrawsRunOut M values source :=
  L.complete_of_kept M plain single lawful values source post
    (L.protocolAt_kept M single values source post statement complete 0)

end

end Lines

end Zkc.Core
