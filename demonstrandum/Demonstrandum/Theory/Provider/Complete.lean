module

public import Demonstrandum.Theory.Compose.Complete
public import Demonstrandum.Theory.Compose.Seq
public import Demonstrandum.Theory.Provider.Ideal
public import Demonstrandum.Theory.Commitment.Notes
import Demonstrandum.Theory.StateRestoration.Replay
import Demonstrandum.Theory.Provider.Extracting.Broken

/-!
# The completeness of a compiled interaction

A record of completeness of an interaction at names whose prover says payloads, read through
the provider's read (`NamedInteraction.ideal` with no salt), carries to the compiled interaction
(`Provider.compile`) with the prover that commits and opens (`Provider.speaker`): at a path of
the interaction it says what the record's prover says at the path that it stands for, each
payload as its commitment (`Provider.commitOf`); past the interaction's end, at the transcript
that the record's prover reached, it says what the provider's prover says in the opening phase
(`Provider.respond`) for the payloads committed, in order, and the queries that the
interaction's decision asks at that transcript (`Provider.askedAt`). The path that a path of the
compiled interaction stands for is the record's prover replayed along it (`Path.replay`): each
value heard is what that prover says there, and each coin is the coin drawn.

**The statement** (`Provider.compile_spoken_passes`). Against any chooser of coins, the run of
the compiled prover passes the compiled interaction whose primitive answers as one function,
read with an output function of the interaction's view, where the record is perfect and the
provider opens (`Provider.Opens`), at each path that the record's prover says to an end:

* the payloads that it committed to have distinct handles (`apart`). The law of the prover's
  side assumes it, since a check that finds two payloads at one handle answers both alike, and
  it is not a property of the interaction: a commitment of two payloads collides where the
  primitive's answers make it. What a random primitive adds to the record's error for it is not
  bounded here. With one oracle message it holds at every answer, as at the instance of the
  tests, and the control of the tests is a collision that the compiled decision rejects;
* the decision asks, at each label, at most as many queries as the bound of the label
  (`within`). It is a property of the interaction and adds no error; the control of the tests
  is a decision past the bound that the compiled decision rejects.

This is the form that a bridge of completeness takes, as the line's bridge takes the record's
prover against the line's coins (`Complete.spoken_passes`): the world's random function at a
table that agrees with a cache is one function, and the chooser is the table's. No consumer
takes a record of completeness of the compiled interaction itself: the line's goal of
completeness takes the record's run against the line's chooser at a table, and this theorem
gives that run for the compiled interaction, so the record stays at the interaction.

**The proof.** The interaction at names positioned at payloads and at commitments hears alike
through the commitment of each payload (`Hearing.along_positioned`), and two processes that hear
alike run alike with speakers that agree through the map (`Hearing.Along.spokenPath_eq`): so the
compiled prover's run of the interaction is the record's run with each payload as its
commitment. The opening phase read as plain values runs as the opening phase itself
(`Hearing.along_reading_plain`), and the law of the prover's side gives what it opens and the
table that its check verifies, answering each query of the decision as the payload reads. The
compiled decision then answers each query that the interaction's decision asks from the table as
the interaction's ideal decision answers it from the payload
(`tableAnswers_byPosition_mapHandle`), so it gives the record's output.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-! ## Paths through a map, and what a speaker says along a path -/

section Paths

variable {Message Other CoinType : Type} {Coin : CoinType → Type}

/-- A path with each value heard through a map. -/
def Path.mapHeard (change : Message → Other) (path : Path Message CoinType Coin) :
    Path Other CoinType Coin :=
  path.map (Path.Step.map change)

/-- A path through a map, appended, is the paths through the map. -/
theorem Path.mapHeard_append (change : Message → Other)
    (first second : Path Message CoinType Coin) :
    Path.mapHeard change (first ++ second) =
      Path.mapHeard change first ++ Path.mapHeard change second :=
  List.map_append

/-- Whether a speaker says each value heard along a path, after a path before it. -/
def Path.SaidFrom (speak : Path Message CoinType Coin → Option Message) :
    Path Message CoinType Coin → Path Message CoinType Coin → Prop
  | _, [] => True
  | before, .heard message :: rest =>
    speak before = some message ∧ Path.SaidFrom speak (before ++ [.heard message]) rest
  | before, .coin type value :: rest => Path.SaidFrom speak (before ++ [.coin type value]) rest

/-- **The path that a speaker says along a path of another**, after a path before it: at each
value heard, what the speaker says there, and each coin as it is. It stops where the speaker
says nothing. -/
def Path.replay (speak : Path Message CoinType Coin → Option Message) :
    Path Message CoinType Coin → Path Other CoinType Coin → Path Message CoinType Coin
  | before, [] => before
  | before, .heard _ :: rest =>
    match speak before with
    | some message => Path.replay speak (before ++ [.heard message]) rest
    | none => before
  | before, .coin type value :: rest => Path.replay speak (before ++ [.coin type value]) rest

variable {speak : Path Message CoinType Coin → Option Message}

/-- A path that a speaker says, with one more value that it says. -/
theorem Path.saidFrom_heard : ∀ {before : Path Message CoinType Coin}
    (path : Path Message CoinType Coin) {message : Message},
    Path.SaidFrom speak before path → speak (before ++ path) = some message →
      Path.SaidFrom speak before (path ++ [.heard message])
  | _, [], _, _, spoke => ⟨by simpa using spoke, trivial⟩
  | _, .heard _ :: rest, _, ⟨first, said⟩, spoke =>
    ⟨first, Path.saidFrom_heard rest said (by simpa using spoke)⟩
  | _, .coin _ _ :: rest, _, said, spoke => Path.saidFrom_heard rest said (by simpa using spoke)

/-- A path that a speaker says, with one more coin. -/
theorem Path.saidFrom_coin : ∀ {before : Path Message CoinType Coin}
    (path : Path Message CoinType Coin) {type : CoinType} {value : Coin type},
    Path.SaidFrom speak before path → Path.SaidFrom speak before (path ++ [.coin type value])
  | _, [], _, _, _ => trivial
  | _, .heard _ :: rest, _, _, ⟨first, said⟩ => ⟨first, Path.saidFrom_coin rest said⟩
  | _, .coin _ _ :: rest, _, _, said => Path.saidFrom_coin rest said

/-- A path along which each value heard is what the speaker says at the path before it is a path
that the speaker says. -/
theorem Path.saidFrom_of_split : ∀ {before : Path Message CoinType Coin}
    (path : Path Message CoinType Coin),
    (∀ earlier message rest, path = earlier ++ .heard message :: rest →
      speak (before ++ earlier) = some message) → Path.SaidFrom speak before path
  | _, [], _ => trivial
  | _, .heard message :: rest, spoke =>
    ⟨by simpa using spoke [] message rest rfl,
      Path.saidFrom_of_split rest fun earlier said more split => by
        simpa using spoke (.heard message :: earlier) said more (by simp [split])⟩
  | _, .coin type value :: rest, spoke =>
    Path.saidFrom_of_split rest fun earlier said more split => by
      simpa using spoke (.coin type value :: earlier) said more (by simp [split])

/-- A path that a speaker says, through a map, replays to itself. -/
theorem Path.replay_mapHeard (change : Message → Other) : ∀ {before : Path Message CoinType Coin}
    (path : Path Message CoinType Coin), Path.SaidFrom speak before path →
      Path.replay speak before (Path.mapHeard change path) = before ++ path
  | _, [], _ => by simp [Path.replay, Path.mapHeard]
  | _, .heard _ :: rest, ⟨spoke, said⟩ => by
    simp only [Path.mapHeard, List.map_cons, Path.Step.map, Path.replay, spoke]
    exact (Path.replay_mapHeard change rest said).trans (by simp)
  | _, .coin _ _ :: rest, said => by
    simp only [Path.mapHeard, List.map_cons, Path.Step.map, Path.replay]
    exact (Path.replay_mapHeard change rest said).trans (by simp)

end Paths

/-! ## Runs of hearing processes -/

section Runs

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}
  (speak : Path Message CoinType Coin → Option Message)
  (choose : Path Message CoinType Coin → (type : CoinType) → Coin type)

/-- A hearing process followed by another, run with its path: the other one at the transcript of
the first, from the path at its end. -/
theorem Hearing.spokenPath_bind (after : Transcript → Hearing Message CoinType Coin Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      (hearing.bind after).spokenPath speak choose before =
        match hearing.spokenPath speak choose before with
        | some (path, transcript) => (after transcript).spokenPath speak choose path
        | none => none
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.bind, Hearing.spokenPath]
    cases speak before with
    | none => rfl
    | some message => exact Hearing.spokenPath_bind after (next message) _
  | .coin type next, before => by
    simp only [Hearing.bind, Hearing.spokenPath]
    exact Hearing.spokenPath_bind after (next _) _

/-- A hearing process mapped, run with its path, is the run with its transcript mapped. -/
theorem Hearing.spokenPath_map (change : Transcript → Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      (hearing.map change).spokenPath speak choose before =
        (hearing.spokenPath speak choose before).map fun ended => (ended.1, change ended.2)
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.map, Hearing.spokenPath]
    cases speak before with
    | none => rfl
    | some message => exact Hearing.spokenPath_map change (next message) _
  | .coin type next, before => by
    simp only [Hearing.map, Hearing.spokenPath]
    exact Hearing.spokenPath_map change (next _) _

/-- A run with its path from a path is the run from the rest of it, with the speaker and the
chooser told the start, and the start put in front of its path. -/
theorem Hearing.spokenPath_shift (start : Path Message CoinType Coin) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      hearing.spokenPath speak choose (start ++ before) =
        (hearing.spokenPath (fun path => speak (start ++ path)) (fun path => choose (start ++ path))
          before).map fun ended => (start ++ ended.1, ended.2)
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.spokenPath]
    cases speak (start ++ before) with
    | none => rfl
    | some message =>
      dsimp only
      rw [List.append_assoc]
      exact Hearing.spokenPath_shift start (next message) _
  | .coin type next, before => by
    simp only [Hearing.spokenPath]
    rw [List.append_assoc]
    exact Hearing.spokenPath_shift start (next _) _

variable [DecidableEq CoinType]

/-- **Two processes that hear alike run alike**, with speakers that agree through the map where
the second hears, after a path that the first's speaker says: the second's run is the first's
with each value heard through the map and its transcript carried. The first's chooser is the
second's at the path through the map. `root` is the second process from the start. -/
theorem Hearing.Along.spokenPath_eq {change : Message → Other} {carry : Transcript → Later}
    (root : Hearing Other CoinType Coin Later)
    (speakOther : Path Other CoinType Coin → Option Other)
    (chooseOther : Path Other CoinType Coin → (type : CoinType) → Coin type)
    (agree : ∀ path next, Path.SaidFrom speak [] path →
      root.advance (Path.mapHeard change path) = some (.hear next) →
        speakOther (Path.mapHeard change path) = change <$> speak path) :
    {hearing : Hearing Message CoinType Coin Transcript} →
    {other : Hearing Other CoinType Coin Later} → Hearing.Along change carry hearing other →
    (before : Path Message CoinType Coin) → Path.SaidFrom speak [] before →
    root.advance (Path.mapHeard change before) = some other →
      other.spokenPath speakOther chooseOther (Path.mapHeard change before) =
        (hearing.spokenPath speak (fun path => chooseOther (Path.mapHeard change path))
          before).map fun ended => (Path.mapHeard change ended.1, carry ended.2)
  | _, _, .done _, _, _, _ => rfl
  | _, _, .reject, _, _, _ => rfl
  | _, _, .hear (next := next) (after := after) alike, before, said, reached => by
    have agrees := agree before after said reached
    simp only [Hearing.spokenPath, agrees]
    cases spoke : speak before with
    | none => rfl
    | some message =>
      dsimp only [Option.map_some]
      have inner := Hearing.Along.spokenPath_eq root speakOther chooseOther agree (alike message)
        (before ++ [.heard message]) (Path.saidFrom_heard before said (by simpa using spoke))
        (by rw [Path.mapHeard_append, Hearing.advance_append, reached]
            simp [Path.mapHeard, Path.Step.map, Hearing.advance])
      rw [Path.mapHeard_append] at inner
      exact inner
  | _, _, .coin type alike, before, said, reached => by
    simp only [Hearing.spokenPath]
    have inner := Hearing.Along.spokenPath_eq root speakOther chooseOther agree
      (alike (chooseOther (Path.mapHeard change before) type))
      (before ++ [.coin type (chooseOther (Path.mapHeard change before) type)])
      (Path.saidFrom_coin before said)
      (by rw [Path.mapHeard_append, Hearing.advance_append, reached]
          simp [Path.mapHeard, Path.Step.map, Hearing.advance])
    rw [Path.mapHeard_append] at inner
    exact inner

end Runs

/-- The plain values of a path of heard values, and its coins. -/
def plainPath {Plain Label CoinType : Type} {Coin : CoinType → Type} {Com : Label → Type} :
    Path (Heard Plain Label Com) CoinType Coin → Path Plain CoinType Coin
  | [] => []
  | .heard heard :: rest =>
    match plainOnly heard with
    | some value => .heard value :: plainPath rest
    | none => plainPath rest
  | .coin type value :: rest => .coin type value :: plainPath rest

/-- A path of plain values, heard as plain values, reads back as itself. -/
theorem plainPath_mapHeard {Plain Label CoinType : Type} {Coin : CoinType → Type}
    {Com : Label → Type} :
    (path : Path Plain CoinType Coin) →
      plainPath (Path.mapHeard (Heard.plain : Plain → Heard Plain Label Com) path) = path
  | [] => rfl
  | .heard _ :: rest => by
    simp only [Path.mapHeard, List.map_cons, Path.Step.map, plainPath, plainOnly]
    exact congrArg _ (plainPath_mapHeard rest)
  | .coin _ _ :: rest => by
    simp only [Path.mapHeard, List.map_cons, Path.Step.map, plainPath]
    exact congrArg _ (plainPath_mapHeard rest)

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

/-- **A decision at handles through a map answered from a table is the decision answered from
the payloads**, where the table answers each query that the second asks, at the handle through
the map, as the payload reads. -/
theorem tableAnswers_byPosition_mapHandle
    (read : (label : Label) → Payload label → Position label → Reply label)
    (table : AnswerTable Label Com Position Reply)
    (change : ∀ label, Salted Salt Payload label → Com label)
    (handles : Handles Label (Salted Salt Payload)) {Result : Type}
    (computation : OracleComp (Queries Label (Name Label) Position Reply) (Option Result))
    (answered : ∀ asked ∈ queriesOf (reads read) (simulateQ (byPosition handles) computation).run,
      table asked.1 (change asked.1 asked.2.1) asked.2.2 =
        some (read asked.1 asked.2.1.2 asked.2.2)) :
    (simulateQ (tableAnswers table) (Option.join <$>
        (simulateQ (byPosition (Handles.mapHandle change handles)) computation).run)).join =
      (simulateQ (reads read)
        (Option.join <$> (simulateQ (byPosition handles) computation).run)).run := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp
  | query_bind asked continuation same =>
    obtain ⟨label, name, position⟩ := asked
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM] at answered ⊢
    rcases found : handles[name]? with _ | ⟨other, salted⟩
    · have refused : (byPosition (Reply := Reply) handles) ⟨label, (name, position)⟩ = failure := by
        simp [byPosition, found]
      have refusedMapped : (byPosition (Reply := Reply) (Handles.mapHandle change handles))
          ⟨label, (name, position)⟩ = failure := by
        simp [byPosition, Handles.mapHandle, found]
      rw [refused, refusedMapped]
      simp
    · by_cases sameLabel : other = label
      · subst sameLabel
        have asks : (byPosition (Reply := Reply) handles) ⟨other, (name, position)⟩ =
            OptionT.lift (liftM ((Queries Label (Salted Salt Payload) Position Reply).query
              ⟨other, (salted, position)⟩)) := by
          simp [byPosition, found]
        have asksMapped : (byPosition (Reply := Reply) (Handles.mapHandle change handles))
            ⟨other, (name, position)⟩ =
            OptionT.lift (liftM ((Queries Label Com Position Reply).query
              ⟨other, (change other salted, position)⟩)) := by
          simp [byPosition, Handles.mapHandle, List.getElem?_map, found]
        rw [asks] at answered
        rw [asks, asksMapped]
        have head := answered ⟨other, (salted, position)⟩ (by
          change _ ∈ (⟨other, (salted, position)⟩ :
            (label : Label) × Salted Salt Payload label × Position label) :: _
          exact List.mem_cons_self)
        have rest := fun asked inside => answered asked (by
          change _ ∈ (⟨other, (salted, position)⟩ :
            (label : Label) × Salted Salt Payload label × Position label) :: _
          exact List.mem_cons_of_mem _ inside)
        simp only [OptionT.run_lift, map_bind, simulateQ_bind, simulateQ_spec_query]
        have readIdeal :
            (reads read) ⟨other, ((salted), position)⟩ = read other salted.2 position := rfl
        have answer : (tableAnswers table) ⟨other, (change other salted, position)⟩ =
            table other (change other salted) position := rfl
        rw [readIdeal, answer, head]
        exact same (read other salted.2 position) rest
      · have refused :
            (byPosition (Reply := Reply) handles) ⟨label, (name, position)⟩ = failure := by
          simp [byPosition, found, sameLabel]
        have refusedMapped : (byPosition (Reply := Reply) (Handles.mapHandle change handles))
            ⟨label, (name, position)⟩ = failure := by
          simp [byPosition, Handles.mapHandle, found, sameLabel]
        rw [refused, refusedMapped]
        simp

end Queries

/-! ## The compiled prover -/

namespace Provider

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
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
payloads, each answered as its payload reads: the payload and the position of each, in order. -/
def askedAt (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (claim : Claim) (transcript : View × Handles Label (Unsalted Payload)) :
    List ((entry : (label : Label) × Payload label) × Position entry.1) :=
  (queriesOf (reads P.read)
      (simulateQ (byPosition transcript.2) (names.decision claim transcript.1).run).run).map
    fun asked => ⟨⟨asked.1, asked.2.1.2⟩, asked.2.2⟩

variable [DecidableEq CoinType]

/-- **The compiled prover** of a prover of the interaction at payloads: at a path of the
interaction, what that prover says at the path that it stands for (`Path.replay`), each payload
as its commitment; past the interaction's end, at the transcript that the path it stands for
reaches, the provider's prover in the opening phase for the payloads committed and the queries
that the decision asks at that transcript, each payload as its commitment. -/
def speaker (answers : QueryImpl prim Id) (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (speak : Path (Heard Plain Label (Unsalted Payload)) CoinType Coin →
      Option (Heard Plain Label (Unsalted Payload)))
    (claim : Claim) (path : Path (Heard Plain Label Com) CoinType Coin) :
    Option (Heard Plain Label Com) :=
  match ((names.over Com).hearing claim).seam path with
  | none => Heard.mapHandle (P.commitHandle answers) <$> speak (Path.replay speak [] path)
  | some (front, _, rest) =>
    match ((names.over (Unsalted Payload)).hearing claim).seam (Path.replay speak [] front) with
    | some (_, transcript, _) =>
      Heard.plain <$> P.respond (P.commitAll answers (payloadsOf transcript.2)) most
        ((P.askedAt names claim transcript).map fun query =>
          ⟨query.1.1, (P.commitOf answers query.1).1, query.2⟩)
        (plainPath rest)
    | none => none

/-- The witness that the compiled prover carries to a path: what the prover of the interaction
at payloads carries to the path that the interaction's part of it stands for. -/
def _root_.Demonstrandum.NamedInteraction.carried
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    {OutputWitness : Type}
    (speak : Path (Heard Plain Label (Unsalted Payload)) CoinType Coin →
      Option (Heard Plain Label (Unsalted Payload)))
    (carry : Path (Heard Plain Label (Unsalted Payload)) CoinType Coin → Option OutputWitness)
    (claim : Claim) (path : Path (Heard Plain Label Com) CoinType Coin) : Option OutputWitness :=
  match ((names.over Com).hearing claim).seam path with
  | some (front, _, _) => carry (Path.replay speak [] front)
  | none => none

/-- **The completeness of the compiled interaction.** Where the provider opens, the record of
the interaction at payloads is perfect, and at each path that its prover says to an end the
payloads committed have distinct handles (`apart`) and the decision asks at each label at most
the bound (`within`): against any chooser of coins, the run of the compiled prover passes the
compiled interaction whose primitive answers as one function, read with the output function of
the view, carrying the record's witness. -/
theorem compile_spoken_passes [∀ type, SampleableType (Coin type)] (opens : P.Opens)
    (answers : QueryImpl prim Id) (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    {Witness OutputWitness : Type} {output : Claim → View → Output}
    {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
    (complete : Complete (names.ideal (fun _ => Unit) P.read)
      (fun claim transcript => output claim transcript.1) relationIn relationOut 0)
    {claim : Claim} {witness : Witness} (related : relationIn claim witness)
    (apart : ∀ path transcript, Path.SaidFrom (complete.speak claim witness) [] path →
      ((names.over (Unsalted Payload)).hearing claim).advance path = some (.done transcript) →
      ∀ first ∈ payloadsOf transcript.2, ∀ second ∈ payloadsOf transcript.2,
        P.handleOf answers first = P.handleOf answers second → first = second)
    (within : ∀ path transcript, Path.SaidFrom (complete.speak claim witness) [] path →
      ((names.over (Unsalted Payload)).hearing claim).advance path = some (.done transcript) →
      ∀ label, (P.askedAt names claim transcript).countP
        (fun query => decide (query.1.1 = label)) ≤ most label)
    (choose : Path (Heard Plain Label Com) CoinType Coin → (type : CoinType) → Coin type) :
    ((P.compile most names).answered answers).passes (fun claim transcript => output claim
        transcript.1.1) relationOut
      (names.carried (Com := Com) (complete.speak claim witness) (complete.carry claim witness)
        claim) claim
      (((P.compile most names).hearing claim).spokenPath
        (P.speaker answers most names (complete.speak claim witness) claim) choose []) := by
  classical
  -- The record's run against the chooser through the commitments.
  let speak := complete.speak claim witness
  let change : ∀ label, Unsalted Payload label → Com label := P.commitHandle answers
  let chooseIdeal : Path (Heard Plain Label (Unsalted Payload)) CoinType Coin →
      (type : CoinType) → Coin type :=
    fun path => choose (Path.mapHeard (Heard.mapHandle change) path)
  have idealPasses := complete.spoken_passes related chooseIdeal
  rcases idealRun : ((names.ideal (fun _ => Unit) P.read).hearing claim).spokenPath speak
    chooseIdeal [] with _ | ⟨pathS, transcriptS⟩
  · rw [idealRun] at idealPasses
    exact idealPasses.elim
  rw [idealRun] at idealPasses
  obtain ⟨accepted, carried⟩ := idealPasses
  obtain ⟨own, ownIs, reachedS, heardS, -⟩ :=
    Hearing.spokenPath_reaches speak chooseIdeal _ [] pathS transcriptS idealRun
  rw [List.nil_append] at ownIs
  subst ownIs
  have saidS : Path.SaidFrom speak [] pathS := Path.saidFrom_of_split pathS heardS
  -- The compiled prover's run of the interaction.
  let path0 := Path.mapHeard (Heard.mapHandle change) pathS
  let transcriptC := (transcriptS.1, Handles.mapHandle change transcriptS.2)
  have firstRun : ((names.over Com).hearing claim).spokenPath
      (P.speaker answers most names speak claim) choose [] = some (path0, transcriptC) := by
    have alike := Hearing.Along.spokenPath_eq speak ((names.over Com).hearing claim)
      (P.speaker answers most names speak claim) choose (fun path next said reached => by
        simp only [Provider.speaker, Hearing.seam_eq_none_of_hear reached,
          Path.replay_mapHeard _ path said, List.nil_append]
        rfl)
      (Hearing.along_positioned change (names.hearing claim) []) [] True.intro
      (by simp [Path.mapHeard, Hearing.advance, Handles.mapHandle, NamedInteraction.over])
    exact alike.trans (by rw [show ((names.hearing claim).positioned []).spokenPath speak
      chooseIdeal [] = some (pathS, transcriptS) from idealRun]; rfl)
  obtain ⟨ownC, ownCIs, reachedC, -, -⟩ :=
    Hearing.spokenPath_reaches _ choose _ [] path0 transcriptC firstRun
  rw [List.nil_append] at ownCIs
  subst ownCIs
  have seamC : ∀ rest, ((names.over Com).hearing claim).seam (path0 ++ rest) =
      some (path0, transcriptC, rest) :=
    fun rest => Hearing.seam_eq_some.mpr ⟨rfl, reachedC⟩
  have seamS : ((names.over (Unsalted Payload)).hearing claim).seam pathS =
      some (pathS, transcriptS, []) :=
    Hearing.seam_of_advance reachedS
  have replayS : Path.replay speak [] path0 = pathS :=
    (Path.replay_mapHeard _ pathS saidS).trans (List.nil_append _)
  -- The opening phase.
  let handlesC := Handles.mapHandle change transcriptS.2
  let respondS := P.respond (P.commitAll answers (payloadsOf transcriptS.2)) most
    ((P.askedAt names claim transcriptS).map fun query =>
      ⟨query.1.1, (P.commitOf answers query.1).1, query.2⟩)
  let chooseP : Path Plain CoinType Coin → (type : CoinType) → Coin type := fun path =>
    choose (path0 ++ Path.mapHeard (Heard.plain : Plain → Heard Plain Label Com) path)
  have speakAfter : ∀ rest, P.speaker answers most names speak claim (path0 ++ rest) =
      Heard.plain <$> respondS (plainPath rest) := by
    intro rest
    simp only [Provider.speaker, seamC, replayS, seamS]
    rfl
  have handlesOf : (payloadsOf transcriptS.2).map (P.handleOf answers) = handlesC := by
    simp only [payloadsOf, handlesC, Handles.mapHandle, List.map_map]
    rfl
  have members : ∀ query ∈ P.askedAt names claim transcriptS,
      query.1 ∈ payloadsOf transcriptS.2 := by
    intro query inside
    simp only [Provider.askedAt, List.mem_map] at inside
    obtain ⟨asked, asking, rfl⟩ := inside
    exact List.mem_map_of_mem (f := fun entry =>
      (⟨entry.1, entry.2.2⟩ : (label : Label) × Payload label))
      (mem_of_queriesOf_byPosition _ transcriptS.2 _ asked asking)
  obtain ⟨opened, openedRun, table, checked, answersTable⟩ :=
    opens answers (payloadsOf transcriptS.2) most (P.askedAt names claim transcriptS) chooseP
      (apart pathS transcriptS saidS reachedS) members (within pathS transcriptS saidS reachedS)
  rw [handlesOf] at openedRun checked
  rw [Hearing.spoken_eq_spokenPath] at openedRun
  rcases openedPath : (P.opening handlesC most).spokenPath respondS chooseP [] with
    _ | ⟨pathO, openedO⟩
  · rw [openedPath] at openedRun
    exact absurd openedRun (by simp)
  rw [openedPath, Option.map_some, Option.some.injEq] at openedRun
  subst openedRun
  have alike : (((P.opening handlesC most).reading plainOnly).spokenPath
      (fun path => P.speaker answers most names speak claim (path0 ++ path))
      (fun path => choose (path0 ++ path)) []) =
      ((P.opening handlesC most).spokenPath respondS chooseP []).map
        fun ended => (Path.mapHeard (Heard.plain : Plain → Heard Plain Label Com) ended.1,
          ended.2) :=
    Hearing.Along.spokenPath_eq respondS ((P.opening handlesC most).reading plainOnly)
      (fun path => P.speaker answers most names speak claim (path0 ++ path))
      (fun path => choose (path0 ++ path))
      (fun path _ _ _ => by rw [speakAfter, plainPath_mapHeard])
      (Hearing.along_reading_plain (P.opening handlesC most)) [] True.intro
      (by simp [Path.mapHeard, Hearing.advance])
  have openingRun : ((((P.opening handlesC most).reading plainOnly).map
      fun found => (transcriptC, found)).spokenPath (P.speaker answers most names speak claim)
        choose path0) =
      some (path0 ++ Path.mapHeard (Heard.plain : Plain → Heard Plain Label Com) pathO,
        (transcriptC, openedO)) := by
    rw [Hearing.spokenPath_map]
    have shifted := Hearing.spokenPath_shift (P.speaker answers most names speak claim) choose
      path0 ((P.opening handlesC most).reading plainOnly) []
    rw [List.append_nil] at shifted
    rw [shifted, alike, openedPath]
    rfl
  have wholeRun : ((P.compile most names).hearing claim).spokenPath
      (P.speaker answers most names speak claim) choose [] =
      some (path0 ++ Path.mapHeard (Heard.plain : Plain → Heard Plain Label Com) pathO,
        (transcriptC, openedO)) := by
    show (((names.over Com).hearing claim).bind _).spokenPath _ _ _ = _
    rw [Hearing.spokenPath_bind, firstRun]
    exact openingRun
  rw [wholeRun]
  refine ⟨?_, ?_⟩
  · have answered : ∀ asked ∈ queriesOf (reads P.read)
        (simulateQ (byPosition transcriptS.2) (names.decision claim transcriptS.1).run).run,
        table asked.1 (change asked.1 asked.2.1) asked.2.2 =
          some (P.read asked.1 asked.2.1.2 asked.2.2) :=
      fun asked asking => answersTable ⟨⟨asked.1, asked.2.1.2⟩, asked.2.2⟩
        (List.mem_map_of_mem asking)
    have same := tableAnswers_byPosition_mapHandle P.read table change transcriptS.2
      (names.decision claim transcriptS.1).run answered
    change (simulateQ answers
        ((P.compile most names).decision claim (transcriptC, openedO)).run).run =
      some (output claim transcriptS.1)
    change (simulateQ (reads P.read) (Option.join <$>
      (simulateQ (byPosition transcriptS.2) (names.decision claim transcriptS.1).run).run)).run =
        some (output claim transcriptS.1) at accepted
    simp only [Provider.compile, OptionT.run_bind, simulateQ_bind, Option.elimM]
    simp only at checked
    rw [show simulateQ answers (P.check transcriptC.2 openedO).run = (pure (some table) : Id _)
      from checked]
    simp only [pure_bind, Option.elim_some, NamedInteraction.over, decideWith, OptionT.run_mk,
      simulateQ_answerFrom]
    simp
    simp at same accepted
    exact same.trans accepted
  · obtain ⟨found, carriedIs, holds⟩ := carried
    refine ⟨found, ?_, holds⟩
    simp only [NamedInteraction.carried, seamC]
    exact (congrArg (complete.carry claim witness) replayS).trans carriedIs

end Provider

end

end Demonstrandum
