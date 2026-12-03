module

public import Zkc.Core.Scheme.LinesKept

@[expose] public section

/-!
A scheme is complete, from a property of its protocol on every path.

`Lines.complete_on_run` asks things of runs of the protocol under a scheme's lines: one
returns, and its wire's values cross. A scheme's author knows the protocol as written and the
laws. `Lines.complete` has those as its hypotheses, for a scheme that declares no retry and no
samples, where its coins are derived, and for an authored scheme.

**The protocol's hypothesis** (`Lines.CompleteFor`) is one automaton over the protocol as
written (`protocolMeaning`), on every path whose replies are, at a coin that a role hears, any
value that its law allows, and at every other value that the world gives, a source's answer
(`Source.Replies`). Its state is the wire of the path as the prover has it under the scheme's
lines (`Telling.wireStep`). It asks that the protocol never stops; that each event meets
`Lines.Meets` (the source has an answer where a value is asked of it; a message of the prover
crosses; at a coin that a role hears, every valid value of its type is one that its law allows
there, and crosses); and that where it returns, a condition holds of its results and the
recovered messages of the path are what the recovery computes from the statement and what the
proof holds of the path's wire (`Lines.Recovers`). A record that recovers nothing has it from
a `Process.Each` (`Lines.completeFor_of_each`).

**The theorem.** Where the layout is lawful and the statement's inputs cross, there is a run
of the protocol under the scheme's lines against the source that returns results that the
condition holds of, on which the prover of the scheme alone returns its part with a proof and
the verifier alone on that proof returns its part; or that protocol has a run that stops with
a coin's draws run out. No hypothesis is about a run: a run against a source is unique, so a
condition over runs would be a condition on the one run that the transcript makes.

**The proof.** The scheme declares no retry, so the protocol under its lines is its telling
line's run on the protocol as written (`Marked.plain_run`), or the protocol as written for an
authored scheme: no mark of an attempt is read. The line keeps the automaton
(`Telling.run_kept` with `Lines.telling_kept`; for an authored scheme no coin is heard and
one automaton gives the other, `Process.Follows.simulates`): below the line the replies are
the source's alone and the state is the wire that `Transport.wireOf` reads of the events. A
run is read off (`GRun.of_follows`), its wire is the state reached, whose values cross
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
  refine Process.Follows.withEach _ _ ?_ (L.written_ofShape M values)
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
      (fun _ stop => Telling.Exhausted Lines.tells stop) []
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
        (fun _ _ done => done.1) (fun _ _ stop => stop) _ _
        ((d.telling M L).run_kept L.apart (L.telling_kept M some_ source) Lines.tellsProver
          Lines.tellsVerifier Lines.tells source
          (fun _ _ _ _ _ _ meets => L.meets_flow M source meets)
          (fun _ _ _ _ _ _ meets hears v valid => L.meets_heard M source meets.1 hears v valid)
          (fun _ _ _ _ _ _ _ meets other => L.meets_others M source meets other) _ s₀ [] valid
          written)

/-- A wire whose values cross, with a wire after it whose values cross. -/
theorem crossesWire_append :
    ∀ (first second : Transport.Wire M), CrossesWire M first → CrossesWire M second →
      CrossesWire M (first ++ second)
  | [], _, _, later => later
  | .message _ _ _ :: rest, second, ⟨here, more⟩, later =>
      ⟨here, crossesWire_append rest second more later⟩
  | .told _ _ _ :: rest, second, ⟨here, more⟩, later =>
      ⟨here, crossesWire_append rest second more later⟩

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

/-- **From the protocol under the lines on every path of a source's replies, the scheme's two
roles**: a run that returns, on which the prover alone returns its part with a proof and the
verifier alone on that proof returns its part, or a run that stops with a coin's draws run
out. -/
theorem complete_of_kept (plain : L.declaration.samples.isEmpty = true)
    (single : L.declaration.retry = none) (lawful : L.LayoutLawful M)
    (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop)
    (kept : Process.Follows (Source.Gives M source)
      (fun _ op => Telling.Below L.prover source op) (Telling.wireAfter L.prover L.verifier)
      (fun wire out => post out ∧ L.Recovers M values wire)
      (fun _ stop => Telling.Exhausted Lines.tells stop) []
      (L.protocolAt M .derived values 0)) :
    (∃ events out,
      GRun M source (L.protocolAt M .derived values 0) events (.returned out) ∧ post out ∧
        ∃ proof recordP recordV,
          Alone M source L.prover (L.proves M .derived (hideAll M L.prover values)) recordP
            (.returned (hideAll M L.prover out, proof)) ∧
          Alone M source L.verifier
            (L.verifies M .derived (hideAll M L.verifier values) proof) recordV
            (.returned (hideAll M L.verifier out))) ∨
      ∃ events who why,
        GRun M source (L.protocolAt M .derived values 0) events (.stopped who why) ∧
          Telling.Exhausted Lines.tells (who, why) := by
  have crossing := Process.Follows.invariant (CrossesWire M)
    (fun wire op reply crosses below _ => L.crossesWire_after M source wire op reply crosses below)
    _ [] trivial kept
  obtain ⟨events, ends⟩ :=
    GRun.of_follows (source := source)
      (step := fun wire e => wire ++ Transport.wireOf L.prover L.verifier L.prover [e])
      (fun _ _ _ _ _ _ _ _ below => below) _ [] crossing
  rw [Transport.wireOf_foldl, List.nil_append] at ends
  rcases ends with ⟨out, run, ⟨holds, recovers⟩, crosses⟩ | ⟨who, why, run, exhausted, _⟩
  · exact .inl ⟨events, out, run, holds,
      L.complete_on_run M .derived values source 0 plain lawful
        (by unfold attempts; rw [single]; exact Nat.zero_lt_one)
        (fun bound site declared => by rw [single] at declared; cases declared)
        (fun j before => absurd before (Nat.not_lt_zero j)) run crosses recovers⟩
  · exact .inr ⟨events, who, why, run, exhausted⟩

/-- **A scheme is complete, from its protocol's completeness on every path.** For a scheme
that declares no samples and no retry, with a lawful layout, at inputs whose statement
crosses, against a source: where the protocol as written is complete against the source for a
condition on its results (`Lines.CompleteFor`), there is a run of the protocol under the
scheme's lines against the source that returns results that the condition holds of, on which
the prover of the scheme, alone against the source, returns its part of them with a proof and
the verifier, alone on that proof, returns its part; or that protocol has a run that stops
with a coin's draws run out. Where the coins are derived, and for an authored scheme, which
has no such stop of a line. -/
theorem complete (plain : L.declaration.samples.isEmpty = true)
    (single : L.declaration.retry = none) (lawful : L.LayoutLawful M)
    (values : HList (LVal M) L.entry.ins) (source : Source M)
    (post : HList (LVal M) L.entry.outs → Prop)
    (statement : ∀ input, input ∈ inputsStatement M L.prover L.verifier values →
      Ty.Crosses M.toCarriers input.1 input.2)
    (complete : L.CompleteFor M values source post) :
    (∃ events out,
      GRun M source (L.protocolAt M .derived values 0) events (.returned out) ∧ post out ∧
        ∃ proof recordP recordV,
          Alone M source L.prover (L.proves M .derived (hideAll M L.prover values)) recordP
            (.returned (hideAll M L.prover out, proof)) ∧
          Alone M source L.verifier
            (L.verifies M .derived (hideAll M L.verifier values) proof) recordV
            (.returned (hideAll M L.verifier out))) ∨
      ∃ events who why,
        GRun M source (L.protocolAt M .derived values 0) events (.stopped who why) ∧
          Telling.Exhausted Lines.tells (who, why) :=
  L.complete_of_kept M plain single lawful values source post
    (L.protocolAt_kept M single values source post statement complete 0)

end

end Lines

end Zkc.Core
