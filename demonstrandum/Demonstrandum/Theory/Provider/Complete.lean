module

public import Demonstrandum.Theory.Compose.Seq
public import Demonstrandum.Theory.Provider.Ideal
public import Demonstrandum.Theory.Speaking.Through
public import Demonstrandum.Theory.Commitment.Notes
import Demonstrandum.Theory.Commitment.Referee
import Demonstrandum.Theory.StateRestoration.Replay
import Demonstrandum.Theory.Provider.Extracting.Broken

/-!
# The completeness of a compiled interaction

A prover of the interaction at payloads is a program at the wire (`Speaking`) that returns the
view that it heard. With the prover's side of a provider it is compiled into a prover of the
compiled interaction (`Provider.speaking`): the program under the handler that commits
(`Provider.committing`), which commits each payload said by the provider's commitment, an own
operation of the prover that asks the primitive, says the commitment and keeps what was
committed; and then the provider's prover of the opening phase (`Provider.respond`), at what was
committed and at the queries that the decision asks at the view returned, by position at what
was committed (`Provider.recorded`), each value said as plain. It is one program: it does not
read how the primitive answers.

**The statement** (`Provider.speaking_ends`). Where the primitive answers as one function and the
provider opens (`Provider.Opens`), against any chooser of coins, the run of the compiled prover
ends the compiled interaction at a transcript that its decision accepts, where the run of the
prover at payloads, against the chooser through the commitments, ends the interaction at
payloads at a transcript that compiles (`Provider.Compiles`):

* the view returned is the transcript's. The compiled prover records the decision's queries at
  the view that the program returns, so a program that says a path and returns another view
  opens other positions;
* the ideal decision, which reads the payloads, accepts;
* the decision asks, at each label, at most as many queries as the bound of the label. It is a
  property of the interaction and adds no error; the control of the tests is a decision past the
  bound that the compiled decision rejects.

Nothing is asked of the commitments: the table of the check is keyed by names, so two payloads
whose commitments collide, as they do where the primitive's answers make them, are two names and
are answered apart. The three are conditions of the end of the prover's run and of no other path
that ends the hearing, and none reads the primitive's answers. This is the form that a bridge of
completeness takes: the world's random function at a table that agrees with a cache is one
function, and the chooser is the table's.

**The proof.** The handler that commits is followed by induction on the program
(`Provider.said_committing`): where the primitive answers as one function, the run of the
program under it is the run of the program with each payload said as its commitment, and what
it keeps is the commitments of the payloads said along the path, in order
(`Provider.committedAlong`). The interaction at names positioned at payloads and at commitments
hear alike through the commitment of each payload (`Hearing.along_positioned`), and two hearings
that hear alike end together along a path through the map (`Hearing.Along.advance_done`). The
handles that a positioned hearing ends with are those heard (`Hearing.positioned_handles`), so
what was committed is the commitments of the transcript's payloads, and the queries recorded at
it, each at its name (`Handles.indexed`), are those that the decision asks at the payloads
(`Provider.recorded_commitAll`). The law of the prover's side then gives what the prover of the
opening phase says from the path of the interaction (`Speaking.said_shift`,
`Speaking.said_through`) and the table that its check verifies, answering each query of the
decision as the payload at its name reads; the compiled decision answers each query that the
interaction's decision asks from the table as the interaction's ideal decision answers it from
the payload at that name (`tableAnswers_of_answered`).
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-! ## Hearings that hear alike, along a path -/

section Along

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}
  [DecidableEq CoinType]

/-- **Two hearings that hear alike end together** along a path through the map. -/
theorem Hearing.Along.advance_done {change : Message → Other} {carry : Transcript → Later} :
    ∀ (path : Path Message CoinType Coin) {hearing : Hearing Message CoinType Coin Transcript}
      {other : Hearing Other CoinType Coin Later}, Hearing.Along change carry hearing other →
      ∀ transcript, hearing.advance path = some (.done transcript) →
        other.advance (Path.mapHeard change path) = some (.done (carry transcript))
  | [], _, _, along, transcript, reached => by
    simp only [Hearing.advance, Option.some.injEq] at reached
    subst reached
    cases along
    rfl
  | step :: rest, _, _, along, transcript, reached => by
    cases along with
    | done => simp [Hearing.advance] at reached
    | reject => simp [Hearing.advance] at reached
    | hear alike =>
      cases step with
      | heard message =>
        simp only [Hearing.advance] at reached
        exact Hearing.Along.advance_done rest (alike message) transcript reached
      | coin type value => simp [Hearing.advance] at reached
    | coin type alike =>
      cases step with
      | heard message => simp [Hearing.advance] at reached
      | coin said value =>
        simp only [Hearing.advance] at reached
        by_cases same : said = type
        · subst same
          simp only [dite_true] at reached
          have inner := Hearing.Along.advance_done rest (alike value) transcript reached
          simpa [Path.mapHeard, Path.Step.map, Hearing.advance] using inner
        · simp [same] at reached

variable {Plain Label : Type} {Handle : Label → Type} {View : Type}

/-- The handles that a hearing at names positioned at handles ends with are those it started
with and then those heard along the path. -/
theorem Hearing.positioned_handles :
    ∀ (path : Path (Heard Plain Label Handle) CoinType Coin)
      (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View)
      (table : Handles Label Handle) (transcript : View × Handles Label Handle),
      (hearing.positioned table).advance path = some (.done transcript) →
        transcript.2 = table ++ Heard.handles (Path.messages path)
  | [], hearing, table, transcript, reached => by
    cases hearing <;> simp [Hearing.positioned, Hearing.advance] at reached
    subst reached
    simp [Path.messages, Heard.handles]
  | step :: rest, hearing, table, transcript, reached => by
    cases hearing with
    | done view => simp [Hearing.positioned, Hearing.advance] at reached
    | reject => simp [Hearing.positioned, Hearing.advance] at reached
    | hear next =>
      cases step with
      | heard message =>
        simp only [Hearing.positioned, Hearing.advance] at reached
        have inner := Hearing.positioned_handles rest _ _ transcript reached
        rw [inner, List.append_assoc]
        cases message <;> simp [Path.messages, Heard.handles]
      | coin type value => simp [Hearing.positioned, Hearing.advance] at reached
    | coin type next =>
      cases step with
      | heard message => simp [Hearing.positioned, Hearing.advance] at reached
      | coin said value =>
        simp only [Hearing.positioned, Hearing.advance] at reached
        by_cases same : said = type
        · subst same
          simp only [dite_true] at reached
          have inner := Hearing.positioned_handles rest _ _ transcript reached
          simpa [Path.messages] using inner
        · simp [same] at reached

end Along

/-! ## The queries that a decision asks -/

section Queries

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- **The queries that a computation asks**, in order, where a function answers each. -/
def queriesOf (answers : QueryImpl spec Id) {α : Type} (computation : OracleComp spec α) :
    List ι :=
  OracleComp.construct (C := fun _ => List ι) (fun _ => [])
    (fun asked _ rest => asked :: rest (answers asked)) computation

variable {Plain Label : Type} {Position Reply Handle Com Payload Salt : Label → Type}
  [DecidableEq Label]

/-- Each query that a process at names asks at handles by position is at one of the handles. -/
theorem mem_of_queriesOf_byPosition (answers : QueryImpl (Queries Label Handle Position Reply) Id)
    (handles : Handles Label Handle) {Result : Type}
    (computation : OracleComp (Queries Label (Name Label) Position Reply) Result) :
    ∀ asked ∈ queriesOf answers (simulateQ (byPosition handles) computation).run,
      (⟨asked.1, asked.2.1⟩ : (label : Label) × Handle label) ∈ handles := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [queriesOf]
  | query_bind asked continuation same =>
    obtain ⟨label, name, position⟩ := asked
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM]
    rcases found : handles[name]? with _ | ⟨other, handle⟩
    · have refused : (byPosition (Reply := Reply) handles) ⟨label, (name, position)⟩ = failure := by
        simp [byPosition, found]
      rw [refused]
      simp [queriesOf]
    · by_cases sameLabel : other = label
      · subst sameLabel
        have asks : (byPosition (Reply := Reply) handles) ⟨other, (name, position)⟩ =
            OptionT.lift (liftM ((Queries Label Handle Position Reply).query
              ⟨other, (handle, position)⟩)) := by
          simp [byPosition, found]
        rw [asks]
        simp only [OptionT.run_lift, bind_assoc, pure_bind]
        intro query member
        change query ∈ (⟨other, (handle, position)⟩ :
            (label : Label) × Handle label × Position label) ::
          queriesOf answers ((simulateQ (byPosition handles)
            (continuation (answers ⟨other, (handle, position)⟩))).run) at member
        rcases List.mem_cons.mp member with rfl | inside
        · exact List.mem_of_getElem? found
        · exact same _ query inside
      · have refused :
            (byPosition (Reply := Reply) handles) ⟨label, (name, position)⟩ = failure := by
          simp [byPosition, found, sameLabel]
        rw [refused]
        simp [queriesOf]

/-- Handles with the name of each, its position among them. -/
def Handles.indexed {Handle : Label → Type} (handles : Handles Label Handle) :
    Handles Label (fun label => Nat × Handle label) :=
  handles.mapIdx fun index entry => ⟨entry.1, (index, entry.2)⟩

omit [DecidableEq Label] in
/-- The handle at a name, with its name. -/
theorem Handles.getElem?_indexed {Handle : Label → Type} (handles : Handles Label Handle)
    (name : Nat) :
    (Handles.indexed handles)[name]? =
      handles[name]?.map fun entry => ⟨entry.1, (name, entry.2)⟩ := by
  simp [Handles.indexed, List.getElem?_mapIdx]

omit [DecidableEq Label] in
/-- A handle with its name among the handles with their names is the handle at that name. -/
theorem Handles.getElem?_of_mem_indexed {Handle : Label → Type} {handles : Handles Label Handle}
    {label : Label} {name : Nat} {handle : Handle label}
    (member : (⟨label, (name, handle)⟩ : (label : Label) × (Nat × Handle label)) ∈
      Handles.indexed handles) :
    handles[name]? = some ⟨label, handle⟩ := by
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
  rw [Handles.getElem?_indexed] at found
  obtain ⟨⟨other, held⟩, atIndex, same⟩ := Option.map_eq_some_iff.mp found
  simp only [Sigma.mk.injEq] at same
  obtain ⟨rfl, same⟩ := same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq same)
  exact atIndex

omit [DecidableEq Label] in
/-- Handles through a map, with their names, are the handles with their names through the map. -/
theorem Handles.indexed_mapHandle {Handle Other : Label → Type}
    (change : ∀ label, Handle label → Other label) (handles : Handles Label Handle) :
    Handles.indexed (Handles.mapHandle change handles) =
      Handles.mapHandle (fun label (named : Nat × Handle label) => (named.1, change label named.2))
        (Handles.indexed handles) := by
  apply List.ext_getElem?
  intro name
  simp only [Handles.getElem?_indexed, Handles.mapHandle, List.getElem?_map, Option.map_map]
  rfl

/-- **A decision at names answered from a table is the decision answered from the payloads**,
where the table answers each query that the second asks, at its name, as the payload at that
name reads: where the ideal decision gives a result, the decision answered from the table gives
it. -/
theorem tableAnswers_of_answered
    (read : (label : Label) → Payload label → Position label → Reply label)
    (table : AnswerTable Label (Name Label) Position Reply)
    (handles : Handles Label (Salted Salt Payload)) {Result : Type} (result : Result) :
    (computation : OracleComp (Queries Label (Name Label) Position Reply) (Option Result)) →
    (∀ asked ∈ queriesOf (⟨fun asked => read asked.1 asked.2.1.2.2 asked.2.2⟩ :
        QueryImpl (Queries Label (fun label => Nat × Salted Salt Payload label) Position Reply) Id)
        (simulateQ (byPosition (Handles.indexed handles)) computation).run,
      table asked.1 asked.2.1.1 asked.2.2 = some (read asked.1 asked.2.1.2.2 asked.2.2)) →
    (simulateQ (reads read)
        (Option.join <$> (simulateQ (byPosition handles) computation).run)).run = some result →
    (simulateQ (tableAnswers table) computation).join = some result := by
  intro computation
  induction computation using OracleComp.inductionOn with
  | pure value => simp
  | query_bind asked continuation same =>
    obtain ⟨label, name, position⟩ := asked
    intro answered accepted
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM]
      at answered accepted ⊢
    rcases found : handles[name]? with _ | ⟨other, salted⟩
    · have refused : (byPosition (Reply := Reply) handles) ⟨label, (name, position)⟩ = failure := by
        simp [byPosition, found]
      rw [refused] at accepted
      simp at accepted
    · by_cases sameLabel : other = label
      · subst sameLabel
        have asks : (byPosition (Reply := Reply) handles) ⟨other, (name, position)⟩ =
            OptionT.lift (liftM ((Queries Label (Salted Salt Payload) Position Reply).query
              ⟨other, (salted, position)⟩)) := by
          simp [byPosition, found]
        have asksNamed : (byPosition (Reply := Reply) (Handles.indexed handles))
            ⟨other, (name, position)⟩ =
            OptionT.lift (liftM ((Queries Label (fun label => Nat × Salted Salt Payload label)
              Position Reply).query ⟨other, ((name, salted), position)⟩)) := by
          simp [byPosition, Handles.getElem?_indexed, found]
        rw [asks] at accepted
        rw [asksNamed] at answered
        simp only [OptionT.run_lift, map_bind, simulateQ_bind, simulateQ_spec_query,
          bind_assoc, pure_bind] at accepted answered
        have head := answered ⟨other, ((name, salted), position)⟩ (by
          change _ ∈ (⟨other, ((name, salted), position)⟩ :
            (label : Label) × (Nat × Salted Salt Payload label) × Position label) :: _
          exact List.mem_cons_self)
        have rest := fun asked inside => answered asked (by
          change _ ∈ (⟨other, ((name, salted), position)⟩ :
            (label : Label) × (Nat × Salted Salt Payload label) × Position label) :: _
          exact List.mem_cons_of_mem _ inside)
        have answer : (tableAnswers table) ⟨other, (name, position)⟩ =
            table other name position := rfl
        rw [answer, head]
        exact same (read other salted.2 position) rest accepted
      · have refused :
            (byPosition (Reply := Reply) handles) ⟨label, (name, position)⟩ = failure := by
          simp [byPosition, found, sameLabel]
        rw [refused] at accepted
        simp at accepted

/-- **The queries that a process at names asks at handles through a map** are those that it asks
at the handles, each through the map, where the answers agree through the map. -/
theorem queriesOf_byPosition_mapHandle {Other : Label → Type}
    (change : ∀ label, Handle label → Other label)
    (answers : QueryImpl (Queries Label Other Position Reply) Id)
    (handles : Handles Label Handle) {Result : Type}
    (computation : OracleComp (Queries Label (Name Label) Position Reply) Result) :
    queriesOf answers
        (simulateQ (byPosition (Handles.mapHandle change handles)) computation).run =
      (queriesOf (⟨fun asked => answers ⟨asked.1, (change asked.1 asked.2.1, asked.2.2)⟩⟩ :
          QueryImpl (Queries Label Handle Position Reply) Id)
        (simulateQ (byPosition handles) computation).run).map
          fun asked => ⟨asked.1, (change asked.1 asked.2.1, asked.2.2)⟩ := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [queriesOf]
  | query_bind asked continuation same =>
    obtain ⟨label, name, position⟩ := asked
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM]
    rcases found : handles[name]? with _ | ⟨other, handle⟩
    · have refused : (byPosition (Reply := Reply) handles) ⟨label, (name, position)⟩ = failure := by
        simp [byPosition, found]
      have refusedMapped : (byPosition (Reply := Reply) (Handles.mapHandle change handles))
          ⟨label, (name, position)⟩ = failure := by
        simp [byPosition, Handles.mapHandle, found]
      rw [refused, refusedMapped]
      simp [queriesOf]
    · by_cases sameLabel : other = label
      · subst sameLabel
        have asks : (byPosition (Reply := Reply) handles) ⟨other, (name, position)⟩ =
            OptionT.lift (liftM ((Queries Label Handle Position Reply).query
              ⟨other, (handle, position)⟩)) := by
          simp [byPosition, found]
        have asksMapped : (byPosition (Reply := Reply) (Handles.mapHandle change handles))
            ⟨other, (name, position)⟩ =
            OptionT.lift (liftM ((Queries Label Other Position Reply).query
              ⟨other, (change other handle, position)⟩)) := by
          simp [byPosition, Handles.mapHandle, List.getElem?_map, found]
        rw [asks, asksMapped]
        simp only [OptionT.run_lift, bind_assoc, pure_bind]
        change (⟨other, (change other handle, position)⟩ :
            (label : Label) × Other label × Position label) :: queriesOf answers
              ((simulateQ (byPosition (Handles.mapHandle change handles))
                (continuation (answers ⟨other, (change other handle, position)⟩))).run) =
          List.map _ ((⟨other, (handle, position)⟩ :
            (label : Label) × Handle label × Position label) :: queriesOf _
              ((simulateQ (byPosition handles)
                (continuation (answers ⟨other, (change other handle, position)⟩))).run))
        rw [List.map_cons, same]
      · have refused :
            (byPosition (Reply := Reply) handles) ⟨label, (name, position)⟩ = failure := by
          simp [byPosition, found, sameLabel]
        have refusedMapped : (byPosition (Reply := Reply) (Handles.mapHandle change handles))
            ⟨label, (name, position)⟩ = failure := by
          simp [byPosition, Handles.mapHandle, found, sameLabel]
        rw [refused, refusedMapped]
        simp [queriesOf]

end Queries

/-! ## The compiled prover -/

namespace Provider

variable {ι κ : Type} {prim : OracleSpec.{0, 0} ι} {own : OracleSpec.{0, 0} κ}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)

/-- A handle of a payload with no salt. -/
abbrev Unsalted (Payload : Label → Type) : Label → Type := Salted (fun _ => Unit) Payload

/-- The commitment of a payload with no salt, where the primitive answers as one function. -/
def commitHandle (answers : QueryImpl prim Id) (label : Label) (handle : Unsalted Payload label) :
    Com label :=
  (P.commitOf answers ⟨label, handle.2⟩).1

/-- The payloads of handles, in order. -/
def payloadsOf (handles : Handles Label (Unsalted Payload)) :
    List ((label : Label) × Payload label) :=
  handles.map fun entry => ⟨entry.1, entry.2.2⟩

/-- **The queries that the decision asks** at a claim and a transcript of the interaction at
payloads, each answered as its payload reads: the label, the name and the position of each, in
order. -/
def askedAt (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (claim : Claim) (transcript : View × Handles Label (Unsalted Payload)) :
    List ((label : Label) × Nat × Position label) :=
  (queriesOf (⟨fun asked => P.read asked.1 asked.2.1.2.2 asked.2.2⟩ :
      QueryImpl (Queries Label (fun label => Nat × Unsalted Payload label) Position Reply) Id)
      (simulateQ (byPosition (Handles.indexed transcript.2))
        (names.decision claim transcript.1).run).run).map
    fun asked => ⟨asked.1, asked.2.1.1, asked.2.2⟩

/-- What a prover has committed to, in the order of the oracle messages: the label, the
commitment, the payload and what is kept of each. -/
abbrev Committed : Type := List ((label : Label) × Com label × Payload label × P.Kept label)

/-- **The handler that commits.** A plain value said is said; a payload said is committed by the
provider's commitment, which asks the primitive, its commitment is said, and what was committed
is kept; a coin awaited is awaited; an own operation of the prover is its own. Its state is
what was committed. -/
def committing : QueryImpl (wireSpec (Heard Plain Label (Unsalted Payload)) Coin + own)
    (StateT P.Committed (Speaking (own + prim) (Heard Plain Label Com) Coin)) :=
  ⟨fun
    | .inl (.say (.plain value)) => StateT.mk fun committed =>
      Speaking.say (.plain value) >>= fun _ => pure ((), committed)
    | .inl (.say (.oracle label handle)) => StateT.mk fun committed =>
      Speaking.asking (liftComp (P.commit label handle.2) (own + prim)) >>= fun made =>
        Speaking.say (.oracle label made.1) >>= fun _ =>
          pure ((), committed ++ [⟨label, made.1, handle.2, made.2⟩])
    | .inl (.coin type) => StateT.mk fun committed =>
      Speaking.await type >>= fun value => pure (value, committed)
    | .inr asked => StateT.mk fun committed =>
      liftM ((wireSpec (Heard Plain Label Com) Coin + (own + prim)).query (.inr (.inl asked))) >>=
        fun value => pure (value, committed)⟩

/-- What the payloads said along a path commit to, where the primitive answers as one
function. -/
def committedAlong (answers : QueryImpl prim Id)
    (path : Path (Heard Plain Label (Unsalted Payload)) CoinType Coin) : P.Committed :=
  P.commitAll answers (payloadsOf (Heard.handles (Path.messages path)))

omit [DecidableEq Label] in
/-- **The run under the handler that commits**, where the primitive answers as one function: the
run of the program with each payload said as its commitment, its coins drawn at the path of
commitments, and the payloads said along the path committed in order. -/
theorem said_committing {α : Type} (answers : QueryImpl prim Id) (fixed : QueryImpl own Option)
    (draw : Path (Heard Plain Label Com) CoinType Coin → (type : CoinType) → Option (Coin type))
    (speaker : Speaking own (Heard Plain Label (Unsalted Payload)) Coin α)
    (start : Path (Heard Plain Label (Unsalted Payload)) CoinType Coin) :
    Speaking.said (fixed + answering answers) draw
        ((simulateQ P.committing speaker).run (P.committedAlong answers start))
        (Path.mapHeard (Heard.mapHandle (P.commitHandle answers)) start) =
      (fun out => ((out.1, P.committedAlong answers out.2),
          Path.mapHeard (Heard.mapHandle (P.commitHandle answers)) out.2)) <$>
        Speaking.said fixed
          (fun path => draw (Path.mapHeard (Heard.mapHandle (P.commitHandle answers)) path))
          speaker start := by
  induction speaker using OracleComp.inductionOn generalizing start with
  | pure value => simp [Speaking.said]
  | query_bind asked next ih =>
    rw [run_query_bind]
    rcases asked with ((value | ⟨label, handle⟩) | type) | asked
    · change Speaking.said _ draw
        ((Speaking.say (.plain value) >>= fun _ => pure ((), _)) >>= _) _ = _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [Speaking.say, Speaking.said_say, Speaking.said_say]
      have step := ih () (start ++ [.heard (.plain value)])
      rw [Path.mapHeard_append] at step
      have same : P.committedAlong answers (start ++ [.heard (.plain value)]) =
          P.committedAlong answers start := by
        simp [committedAlong, Path.messages, Heard.handles, Heard.handles_append]
      rw [same] at step
      exact step
    · change Speaking.said _ draw
        ((Speaking.asking (liftComp (P.commit label handle.2) (own + prim)) >>= fun made =>
          Speaking.say (.oracle label made.1) >>= fun _ =>
            pure ((), P.committedAlong answers start ++ [(⟨label, made.1, handle.2, made.2⟩ :
              (label : Label) × Com label × Payload label × P.Kept label)])) >>= _) _ = _
      rw [bind_assoc, Speaking.said_asking, QueryImpl.simulateQ_add_liftComp_right,
        simulateQ_answering]
      simp only [Option.bind_eq_bind, Option.bind_some, bind_assoc, pure_bind]
      rw [Speaking.say, Speaking.said_say, Speaking.said_say]
      have step := ih () (start ++ [.heard (.oracle label handle)])
      rw [Path.mapHeard_append] at step
      have same : P.committedAlong answers (start ++ [.heard (.oracle label handle)]) =
          P.committedAlong answers start ++
            [⟨label, (P.commitOf answers ⟨label, handle.2⟩).1, handle.2,
              (P.commitOf answers ⟨label, handle.2⟩).2⟩] := by
        simp [committedAlong, Path.messages, Heard.handles, Heard.handles_append, payloadsOf,
          Provider.commitAll]
      rw [same] at step
      exact step
    · change Speaking.said _ draw
        ((Speaking.await type >>= fun value => pure (value, _)) >>= _) _ = _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [Speaking.await, Speaking.said_coin, Speaking.said_coin, map_bind]
      congr 1
      funext value
      have step := ih value (start ++ [.coin type value])
      rw [Path.mapHeard_append] at step
      have same : P.committedAlong answers (start ++ [.coin type value]) =
          P.committedAlong answers start := by
        simp [committedAlong, Path.messages]
      rw [same] at step
      exact step
    · change Speaking.said _ draw ((liftM ((wireSpec (Heard Plain Label Com) Coin +
        (own + prim)).query (.inr (.inl asked))) >>= fun value => pure (value, _)) >>= _) _ = _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [Speaking.said_own, Speaking.said_own, map_bind]
      congr 1
      funext value
      exact ih value start

/-- **The queries that a prover records**: those that the decision asks at a view, by position
at what the prover committed to, each answered as its payload reads; the label, the name and the
position of each, in order. -/
def recorded (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (claim : Claim) (view : View) (committed : P.Committed) :
    List ((label : Label) × Nat × Position label) :=
  (queriesOf (⟨fun asked => P.read asked.1 asked.2.1.2.2.1 asked.2.2⟩ :
      QueryImpl (Queries Label (fun label => Nat × (Com label × Payload label × P.Kept label))
        Position Reply) Id)
    (simulateQ (byPosition (Handles.indexed committed)) (names.decision claim view).run).run).map
      fun asked => ⟨asked.1, asked.2.1.1, asked.2.2⟩

/-- What a prover records at the commitments of the payloads of a transcript is what the
decision asks at the payloads: the names are the same. -/
theorem recorded_commitAll (answers : QueryImpl prim Id)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (claim : Claim) (transcript : View × Handles Label (Unsalted Payload)) :
    P.recorded names claim transcript.1 (P.commitAll answers (payloadsOf transcript.2)) =
      P.askedAt names claim transcript := by
  have table : P.commitAll answers (payloadsOf transcript.2) =
      Handles.mapHandle (fun label (handle : Unsalted Payload label) =>
        ((P.commitOf answers ⟨label, handle.2⟩).1, handle.2,
          (P.commitOf answers ⟨label, handle.2⟩).2)) transcript.2 := by
    simp [Provider.commitAll, payloadsOf, Handles.mapHandle, List.map_map]
  rw [recorded, table, Handles.indexed_mapHandle, queriesOf_byPosition_mapHandle, askedAt,
    List.map_map]
  rfl

/-- **The compiled prover** of a prover at payloads that returns the view: the prover under the
handler that commits, and then the provider's prover of the opening phase at what was committed
and the queries recorded at the view returned, each value said as plain. -/
def speaking (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (speaker : Speaking own (Heard Plain Label (Unsalted Payload)) Coin View) (claim : Claim) :
    Speaking (own + prim) (Heard Plain Label Com) Coin Unit :=
  (simulateQ P.committing speaker).run [] >>= fun ended =>
    simulateQ (Speaking.through Heard.plain
        (⟨fun asked => liftM ((own + prim).query (.inr asked))⟩ :
          QueryImpl prim (OracleComp (own + prim))))
      (P.respond ended.2 most (P.recorded names claim ended.1 ended.2))

/-- **A transcript of the interaction at payloads and a view returned compile**: the view is the
transcript's, the ideal decision accepts the transcript, and the decision asks at each label at
most the bound. Nothing is asked of the commitments, and nothing of how the primitive answers. -/
def Compiles (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (claim : Claim) (transcript : View × Handles Label (Unsalted Payload)) (view : View) : Prop :=
  view = transcript.1 ∧
    (∃ output, (names.ideal (fun _ => Unit) P.read).accepts claim transcript output) ∧
    ∀ label, (P.askedAt names claim transcript).countP
      (fun query => decide (query.1 = label)) ≤ most label

variable [DecidableEq CoinType]

/-- **The completeness of the compiled interaction.** Where the provider opens and the primitive
answers as one function: against any chooser of coins, the run of the compiled prover ends the
compiled interaction at a transcript that its decision accepts, where the run of the prover at
payloads against the chooser through the commitments ends the interaction at payloads at a
transcript that compiles with the view returned. -/
theorem speaking_ends (opens : P.Opens) (answers : QueryImpl prim Id) (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (speaker : Speaking own (Heard Plain Label (Unsalted Payload)) Coin View)
    (fixed : QueryImpl own Option) (claim : Claim)
    (choose : Path (Heard Plain Label Com) CoinType Coin → (type : CoinType) → Coin type)
    (ended : Ends ((names.over (Unsalted Payload)).hearing claim)
      (P.Compiles most names claim)
      (Speaking.said fixed (fun path type => some (choose
        (Path.mapHeard (Heard.mapHandle (P.commitHandle answers)) path) type)) speaker [])) :
    Ends ((P.compile most names).hearing claim)
      (fun transcript (_ : Unit) =>
        ∃ output, ((P.compile most names).answered answers).accepts claim transcript output)
      (Speaking.said (fixed + answering answers) (fun path type => some (choose path type))
        (P.speaking most names speaker claim) []) := by
  classical
  let change : ∀ label, Unsalted Payload label → Com label := P.commitHandle answers
  -- The prover's run at payloads.
  obtain ⟨view, pathS, transcriptS, run, reachedS, rfl, ⟨output, accepted⟩, within⟩ :=
    ended
  have handlesS : transcriptS.2 = Heard.handles (Path.messages pathS) := by
    have := Hearing.positioned_handles pathS (names.hearing claim) [] transcriptS reachedS
    simpa using this
  have entries : P.committedAlong answers pathS =
      P.commitAll answers (payloadsOf transcriptS.2) := by
    rw [committedAlong, handlesS]
  -- The same run under the handler that commits.
  have first := P.said_committing answers fixed (fun path type => some (choose path type))
    speaker []
  rw [run] at first
  let path0 := Path.mapHeard (Heard.mapHandle change) pathS
  let transcriptC := (transcriptS.1, Handles.mapHandle change transcriptS.2)
  have reachedC : ((names.over Com).hearing claim).advance path0 = some (.done transcriptC) :=
    Hearing.Along.advance_done pathS (Hearing.along_positioned change (names.hearing claim) [])
      transcriptS reachedS
  -- The opening phase.
  let handlesC := Handles.mapHandle change transcriptS.2
  let chooseP : Path Plain CoinType Coin → (type : CoinType) → Coin type := fun path =>
    choose (path0 ++ Path.mapHeard (Heard.plain : Plain → Heard Plain Label Com) path)
  have handlesOf : (payloadsOf transcriptS.2).map (P.handleOf answers) = handlesC := by
    simp only [payloadsOf, handlesC, Handles.mapHandle, List.map_map]
    rfl
  have atName : ∀ asked ∈ queriesOf (⟨fun asked => P.read asked.1 asked.2.1.2.2 asked.2.2⟩ :
        QueryImpl (Queries Label (fun label => Nat × Unsalted Payload label) Position Reply) Id)
        (simulateQ (byPosition (Handles.indexed transcriptS.2))
          (names.decision claim transcriptS.1).run).run,
      (payloadsOf transcriptS.2)[asked.2.1.1]? = some ⟨asked.1, asked.2.1.2.2⟩ := by
    intro asked asking
    have inside := Handles.getElem?_of_mem_indexed
      (mem_of_queriesOf_byPosition _ (Handles.indexed transcriptS.2) _ asked asking)
    simp [payloadsOf, List.getElem?_map, inside]
  have members : ∀ query ∈ P.askedAt names claim transcriptS,
      ∃ payload, (payloadsOf transcriptS.2)[query.2.1]? = some ⟨query.1, payload⟩ := by
    intro query inside
    simp only [Provider.askedAt, List.mem_map] at inside
    obtain ⟨asked, asking, rfl⟩ := inside
    exact ⟨asked.2.1.2.2, atName asked asking⟩
  have opened := opens answers (payloadsOf transcriptS.2) most
    (P.askedAt names claim transcriptS) chooseP members within
  rw [handlesOf] at opened
  obtain ⟨⟨⟩, pathO, openedO, openedRun, reachedO, table, checked, answersTable⟩ :=
    opened
  -- The whole run.
  have lifted : (⟨fun asked => simulateQ (fixed + answering answers)
      ((⟨fun asked => liftM ((own + prim).query (.inr asked))⟩ :
        QueryImpl prim (OracleComp (own + prim))) asked)⟩ : QueryImpl prim Option) =
      answering answers := by
    congr 1
  have whole : Speaking.said (fixed + answering answers)
      (fun path type => some (choose path type)) (P.speaking most names speaker claim) [] =
      some ((), path0 ++ Path.mapHeard (Heard.plain : Plain → Heard Plain Label Com) pathO) := by
    rw [speaking, Speaking.said_bind]
    have firstRun : Speaking.said (fixed + answering answers)
        (fun path type => some (choose path type))
        ((simulateQ (P.committing (own := own)) speaker).run []) [] =
        some ((transcriptS.1, P.committedAlong answers pathS), path0) := first
    rw [firstRun]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [entries, recorded_commitAll]
    have shifted := Speaking.said_shift (fixed + answering answers)
      (fun path type => some (choose path type))
      (simulateQ (Speaking.through (Heard.plain : Plain → Heard Plain Label Com)
        (⟨fun asked => liftM ((own + prim).query (.inr asked))⟩ :
          QueryImpl prim (OracleComp (own + prim))))
        (P.respond (P.commitAll answers (payloadsOf transcriptS.2)) most
          (P.askedAt names claim transcriptS))) path0 []
    rw [List.append_nil] at shifted
    rw [shifted]
    have plain := Speaking.said_through (Heard.plain : Plain → Heard Plain Label Com)
      (⟨fun asked => liftM ((own + prim).query (.inr asked))⟩ :
        QueryImpl prim (OracleComp (own + prim)))
      (fixed + answering answers) (fun path type => some (choose (path0 ++ path) type))
      (P.respond (P.commitAll answers (payloadsOf transcriptS.2)) most
        (P.askedAt names claim transcriptS)) []
    rw [lifted] at plain
    have empty : Path.mapHeard (Heard.plain : Plain → Heard Plain Label Com)
        ([] : Path Plain CoinType Coin) = [] := rfl
    rw [empty] at plain
    rw [plain, openedRun]
    rfl
  rw [whole]
  refine Ends.some_iff.mpr ⟨(transcriptC, openedO), ?_, output, ?_⟩
  · show (((names.over Com).hearing claim).bind _).advance _ = _
    rw [Hearing.advance_append, Hearing.advance_bind_of_advance _ _ reachedC]
    simp only [Option.bind_some, Hearing.bind]
    rw [Hearing.advance_map, Hearing.Along.advance_done pathO
      (Hearing.along_reading_plain (P.opening handlesC most)) openedO reachedO]
    rfl
  · have answered : ∀ asked ∈ queriesOf (⟨fun asked => P.read asked.1 asked.2.1.2.2 asked.2.2⟩ :
          QueryImpl (Queries Label (fun label => Nat × Unsalted Payload label) Position Reply) Id)
          (simulateQ (byPosition (Handles.indexed transcriptS.2))
            (names.decision claim transcriptS.1).run).run,
        AnswerTable.within transcriptC.2 table asked.1 asked.2.1.1 asked.2.2 =
          some (P.read asked.1 asked.2.1.2.2 asked.2.2) :=
      fun asked asking => by
        have inHandles : ∃ commitment,
            transcriptC.2[asked.2.1.1]? = some ⟨asked.1, commitment⟩ := by
          have found := atName asked asking
          simp only [payloadsOf, List.getElem?_map, Option.map_eq_some_iff] at found
          obtain ⟨entry, held, same⟩ := found
          obtain ⟨label, payload⟩ := entry
          have labelled : label = asked.1 := congrArg Sigma.fst same
          subst labelled
          exact ⟨change _ payload, by
            simp [transcriptC, Handles.mapHandle, List.getElem?_map, held]⟩
        obtain ⟨commitment, held⟩ := inHandles
        simp only [AnswerTable.within, held, ↓reduceIte]
        exact answersTable ⟨asked.1, asked.2.1.1, asked.2.2⟩
          (List.mem_map_of_mem asking) asked.2.1.2.2 (atName asked asking)
    change (simulateQ (reads P.read) (Option.join <$>
      (simulateQ (byPosition transcriptS.2) (names.decision claim transcriptS.1).run).run)).run =
        some output at accepted
    have same := tableAnswers_of_answered P.read (AnswerTable.within transcriptC.2 table)
      transcriptS.2 output
      (names.decision claim transcriptS.1).run answered accepted
    change (simulateQ answers
        ((P.compile most names).decision claim (transcriptC, openedO)).run).run = some output
    simp only [Provider.compile, OptionT.run_bind, simulateQ_bind, Option.elimM]
    rw [show simulateQ answers (P.check transcriptC.2 openedO).run = (pure (some table) : Id _)
      from checked]
    simp only [pure_bind, Option.elim_some, decideWith, OptionT.run_mk, simulateQ_answerFrom]
    simp
    exact same

end Provider

end

end Demonstrandum
