module

public import Demonstrandum.Theory.Interaction
public import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# A prover as a program at the wire

A prover is a program (`Speaking`) over two kinds of operations: the wire's (`Wire`), at which
it says a value or awaits a coin of a type, and its own, which the wire does not see: private
randomness, a store, a random function. It is an object of its own, beside the interaction of
the verifier, and no part of it.

The handler that listens (`listen`) runs such a program alone. Its state is the path so far: a
value said is appended as heard, a coin awaited is drawn from a source at the path so far and
appended as drawn, and an own operation is answered by a handler of the own operations. What a
speaker says from a path (`Speaking.said`) is its result and the path after it. The hearing of
the verifier is not run beside the speaker: it reads the path afterwards
(`Demonstrandum.Hearing.advance`), so the two sides meet at a path and at nothing else.

What a speaker and then another say is what the first says and then, from its path, what the
second says (`Speaking.said_bind`), with no hypothesis: this is the law that the composition of
provers rests on. A step at the wire or an own step is one step of the handler
(`Speaking.said_say`, `Speaking.said_coin`, `Speaking.said_own`). What a speaker says after a
path in front is what it says without it, its coins drawn at the whole path, with that path in
front (`Speaking.said_shift`); where the source of coins does not read the path, that is what it
says from the empty path, after that path (`Speaking.said_from`).

The own operations may be passed on unanswered, in the free monad of the own operations
(`onward`). Where a run at a chooser of coins with no own operation answered returns, the run
that passes the own operations on is that return: the speaker performed none
(`Speaking.said_onward_of_some`). Where a run with the coins of a chooser returns, its path
extends the path it started from, and every coin of the extension is what the chooser gives at
the path before it (`Speaking.said_chosen_coins`).

The steps of a speaker have names: a value said (`Speaking.say`), a coin awaited
(`Speaking.await`), a computation over its own operations, which says nothing
(`Speaking.asking`), and a list of values said in order (`Speaking.sayAll`). A speaker is carried
to another wire and other own operations by a handler of its steps (`Speaking.through`): each
value said through a map, each coin awaited as it is, and each own operation by a computation
over the other own operations; a path goes through the map with it (`Path.mapHeard`). A function
that answers every own operation is a handler in the monad of options (`answering`). Their laws
are in `Demonstrandum.Theory.Speaking.Through`.

The two sides meet where an end of a run passes a hearing at a condition (`Ends`): the run
returned, its path ends the hearing at a transcript, and the condition holds of the transcript
and the result.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type}

/-- What a speaker does at the wire: it says a value, or awaits a coin of a type. -/
inductive Wire (Message CoinType : Type) where
  | say (message : Message)
  | coin (type : CoinType)

/-- The wire as an interface: a value said answers nothing, a coin answers its value. -/
@[reducible] def wireSpec (Message : Type) {CoinType : Type} (Coin : CoinType → Type) :
    OracleSpec.{0, 0} (Wire Message CoinType) :=
  fun | .say _ => Unit | .coin type => Coin type

/-- **A speaker**: a program over the wire and its own operations. -/
abbrev Speaking {ι : Type} (own : OracleSpec.{0, 0} ι) (Message : Type) {CoinType : Type}
    (Coin : CoinType → Type) (α : Type) : Type :=
  OracleComp (wireSpec Message Coin + own) α

variable {ι : Type} {own : OracleSpec.{0, 0} ι} {α β : Type} {m : Type → Type} [Monad m]

/-- **The handler that listens**: a value said is appended to the path as heard; a coin awaited
is drawn from the source at the path so far and appended as drawn; an own operation is answered.
Its state is the path. -/
def listen (answer : QueryImpl own m)
    (draw : Path Message CoinType Coin → (type : CoinType) → m (Coin type)) :
    QueryImpl (wireSpec Message Coin + own) (StateT (Path Message CoinType Coin) m) :=
  ⟨fun
    | .inl (.say message) => StateT.mk fun path => pure ((), path ++ [.heard message])
    | .inl (.coin type) => StateT.mk fun path =>
      draw path type >>= fun value => pure (value, path ++ [.coin type value])
    | .inr asked => StateT.mk fun path => (·, path) <$> answer asked⟩

/-- **What a speaker says**: its result and the path after it, from a path. -/
def Speaking.said (answer : QueryImpl own m)
    (draw : Path Message CoinType Coin → (type : CoinType) → m (Coin type))
    (speaker : Speaking own Message Coin α) (start : Path Message CoinType Coin) :
    m (α × Path Message CoinType Coin) :=
  (simulateQ (listen answer draw) speaker).run start

/-! ## The laws of the handler -/

section Laws

variable [LawfulMonad m]

/-- A speaker and then another: what the whole says is what the first says and then, from its
path, what the second says. No hypothesis. -/
theorem Speaking.said_bind (answer : QueryImpl own m)
    (draw : Path Message CoinType Coin → (type : CoinType) → m (Coin type))
    (speaker : Speaking own Message Coin α) (next : α → Speaking own Message Coin β)
    (start : Path Message CoinType Coin) :
    Speaking.said answer draw (speaker >>= next) start =
      Speaking.said answer draw speaker start >>= fun out =>
        Speaking.said answer draw (next out.1) out.2 := by
  simp only [Speaking.said, simulateQ_bind, StateT.run_bind]

theorem run_query_bind {κ σ : Type} {spec : OracleSpec.{0, 0} κ}
    (impl : QueryImpl spec (StateT σ m)) (asked : spec.Domain)
    (next : spec.Range asked → OracleComp spec β) (state : σ) :
    (simulateQ impl (liftM (spec.query asked) >>= next)).run state =
      (impl asked).run state >>= fun answer => (simulateQ impl (next answer.1)).run answer.2 := by
  rw [simulateQ_query_bind, StateT.run_bind]
  rfl

/-- A value said, and then the rest. -/
theorem Speaking.said_say (answer : QueryImpl own m)
    (draw : Path Message CoinType Coin → (type : CoinType) → m (Coin type)) (message : Message)
    (next : (wireSpec Message Coin + own).Range (.inl (.say message)) →
      Speaking own Message Coin α) (start : Path Message CoinType Coin) :
    Speaking.said answer draw
        (liftM ((wireSpec Message Coin + own).query (.inl (.say message))) >>= next) start =
      Speaking.said answer draw (next ()) (start ++ [.heard message]) := by
  unfold Speaking.said
  rw [run_query_bind]
  exact pure_bind _ _

/-- A coin awaited, and then the rest. -/
theorem Speaking.said_coin (answer : QueryImpl own m)
    (draw : Path Message CoinType Coin → (type : CoinType) → m (Coin type)) (type : CoinType)
    (next : (wireSpec Message Coin + own).Range (.inl (.coin type)) →
      Speaking own Message Coin α) (start : Path Message CoinType Coin) :
    Speaking.said answer draw
        (liftM ((wireSpec Message Coin + own).query (.inl (.coin type))) >>= next) start =
      draw start type >>= fun value =>
        Speaking.said answer draw (next value) (start ++ [.coin type value]) := by
  unfold Speaking.said
  rw [run_query_bind]
  refine (bind_assoc (draw start type) _ _).trans ?_
  congr 1
  funext value
  exact pure_bind _ _

/-- An own operation, and then the rest. -/
theorem Speaking.said_own (answer : QueryImpl own m)
    (draw : Path Message CoinType Coin → (type : CoinType) → m (Coin type)) (asked : ι)
    (next : (wireSpec Message Coin + own).Range (.inr asked) → Speaking own Message Coin α)
    (start : Path Message CoinType Coin) :
    Speaking.said answer draw
        (liftM ((wireSpec Message Coin + own).query (.inr asked)) >>= next) start =
      answer asked >>= fun value => Speaking.said answer draw (next value) start := by
  unfold Speaking.said
  rw [run_query_bind]
  exact bind_map_left _ _ _

/-- **A path in front.** What a speaker says after a path in front is what it says without it,
its coins drawn at the whole path, with that path in front. -/
theorem Speaking.said_shift (answer : QueryImpl own m)
    (draw : Path Message CoinType Coin → (type : CoinType) → m (Coin type))
    (speaker : Speaking own Message Coin α) (front extra : Path Message CoinType Coin) :
    Speaking.said answer draw speaker (front ++ extra) =
      (fun out => (out.1, front ++ out.2)) <$>
        Speaking.said answer (fun path => draw (front ++ path)) speaker extra := by
  induction speaker using OracleComp.inductionOn generalizing extra with
  | pure value => simp [Speaking.said]
  | query_bind asked next ih =>
    rcases asked with (message | type) | asked
    · rw [Speaking.said_say, Speaking.said_say, List.append_assoc]
      exact ih _ _
    · rw [Speaking.said_coin, Speaking.said_coin, map_bind]
      congr 1
      funext value
      rw [List.append_assoc]
      exact ih _ _
    · rw [Speaking.said_own, Speaking.said_own, map_bind]
      congr 1
      funext value
      exact ih _ _

/-- Where the source of coins does not read the path, what a speaker says after a path is what
it says without it, with that path in front. -/
theorem Speaking.said_after (answer : QueryImpl own m)
    (source : (type : CoinType) → m (Coin type)) (speaker : Speaking own Message Coin α)
    (start extra : Path Message CoinType Coin) :
    Speaking.said answer (fun _ => source) speaker (start ++ extra) =
      (fun out => (out.1, start ++ out.2)) <$>
        Speaking.said answer (fun _ => source) speaker extra :=
  Speaking.said_shift answer (fun _ => source) speaker start extra

/-- What a speaker says from a path is what it says from the empty path, after that path. -/
theorem Speaking.said_from (answer : QueryImpl own m) (source : (type : CoinType) → m (Coin type))
    (speaker : Speaking own Message Coin α) (start : Path Message CoinType Coin) :
    Speaking.said answer (fun _ => source) speaker start =
      (fun out => (out.1, start ++ out.2)) <$>
        Speaking.said answer (fun _ => source) speaker [] := by
  simpa using Speaking.said_after answer source speaker start []

end Laws

/-! ## A run at a chooser of coins -/

section Onward

/-- The handler that passes each own operation on, in the free monad of the own operations. -/
def onward : QueryImpl own (OracleComp own) := ⟨fun asked => liftM (own.query asked)⟩

/-- Where a run at a chooser with no own operation answered returns, the run that passes the
own operations on is that return: the speaker performed none. -/
theorem Speaking.said_onward_of_some
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type)
    (speaker : Speaking own Message Coin α) (start : Path Message CoinType Coin)
    {out : α × Path Message CoinType Coin}
    (found : Speaking.said (m := Option) ⟨fun _ => none⟩
      (fun path type => some (choose path type)) speaker start = some out) :
    Speaking.said onward (fun path type => pure (choose path type)) speaker start = pure out := by
  induction speaker using OracleComp.inductionOn generalizing start with
  | pure value =>
    simp only [Speaking.said, simulateQ_pure, StateT.run_pure] at found ⊢
    cases found
    rfl
  | query_bind asked next ih =>
    rcases asked with (message | type) | asked
    · rw [Speaking.said_say] at found ⊢
      exact ih _ _ found
    · rw [Speaking.said_coin] at found ⊢
      rw [pure_bind]
      exact ih _ _ found
    · rw [Speaking.said_own] at found
      cases found

/-- **Every coin of a run at a chooser is the chooser's.** Where a run with the coins of a
chooser returns, its path extends the path it started from, and every coin of the extension is
what the chooser gives at the path before it. -/
theorem Speaking.said_chosen_coins (fixed : QueryImpl own Option)
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type)
    (speaker : Speaking own Message Coin α) (start : Path Message CoinType Coin)
    {out : α × Path Message CoinType Coin}
    (found : Speaking.said fixed (fun path type => some (choose path type)) speaker start =
      some out) :
    ∃ after, out.2 = start ++ after ∧ ∀ more type value rest,
      after = more ++ .coin type value :: rest → value = choose (start ++ more) type := by
  induction speaker using OracleComp.inductionOn generalizing start with
  | pure value =>
    simp only [Speaking.said, simulateQ_pure, StateT.run_pure] at found
    cases found
    exact ⟨[], (List.append_nil _).symm, fun more type value rest split => by simp at split⟩
  | query_bind asked next ih =>
    rcases asked with (message | type) | asked
    · rw [Speaking.said_say] at found
      obtain ⟨after, extended, coins⟩ := ih _ _ found
      refine ⟨.heard message :: after, by rw [extended, List.append_assoc]; rfl, ?_⟩
      intro more kind value rest split
      cases more with
      | nil => cases split
      | cons first more =>
        simp only [List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, split⟩ := split
        have same := coins more kind value rest split
        rwa [List.append_assoc] at same
    · rw [Speaking.said_coin] at found
      obtain ⟨after, extended, coins⟩ := ih _ _ found
      refine ⟨.coin type (choose start type) :: after,
        by rw [extended, List.append_assoc]; rfl, ?_⟩
      intro more kind value rest split
      cases more with
      | nil =>
        cases split
        rw [List.append_nil]
      | cons first more =>
        simp only [List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, split⟩ := split
        have same := coins more kind value rest split
        rwa [List.append_assoc] at same
    · rw [Speaking.said_own] at found
      rcases answered : fixed asked with _ | value
      · rw [answered] at found
        cases found
      · rw [answered] at found
        exact ih _ _ found

end Onward

/-! ## The steps of a speaker by name, and a speaker carried to another wire -/

section Steps

variable {Other κ : Type} {other : OracleSpec.{0, 0} κ}

/-- A path with each value heard through a map. -/
def Path.mapHeard (change : Message → Other) (path : Path Message CoinType Coin) :
    Path Other CoinType Coin :=
  path.map (Path.Step.map change)

/-- A function that answers every operation, as a handler in the monad of options. -/
def answering {spec : OracleSpec.{0, 0} ι} (answers : QueryImpl spec Id) : QueryImpl spec Option :=
  ⟨fun asked => some (answers asked)⟩

namespace Speaking

/-- A value said. -/
def say (message : Message) : Speaking own Message Coin Unit :=
  liftM ((wireSpec Message Coin + own).query (.inl (.say message)))

/-- A coin awaited. -/
def await (type : CoinType) : Speaking own Message Coin (Coin type) :=
  liftM ((wireSpec Message Coin + own).query (.inl (.coin type)))

/-- A computation over the own operations, as a speaker that says nothing. -/
def asking (computation : OracleComp own α) : Speaking own Message Coin α :=
  simulateQ ⟨fun asked => liftM ((wireSpec Message Coin + own).query (.inr asked))⟩ computation

/-- Values said in order. -/
def sayAll : List Message → Speaking own Message Coin Unit
  | [] => pure ()
  | message :: rest => say message >>= fun _ => sayAll rest

/-- **The handler that carries a speaker to another wire and other own operations**: a value
said is said through the map, a coin awaited is awaited, and an own operation is the
computation over the other own operations that stands for it. -/
def through (change : Message → Other) (lift : QueryImpl own (OracleComp other)) :
    QueryImpl (wireSpec Message Coin + own) (Speaking other Other Coin) :=
  ⟨fun
    | .inl (.say message) => say (change message)
    | .inl (.coin type) => await type
    | .inr asked => asking (lift asked)⟩

end Speaking

end Steps

/-! ## An end of a run against a hearing -/

section Ends

variable [DecidableEq CoinType] {Transcript : Type}

/-- An end of a speaker's run **passes** a hearing at a condition: the run returned a result and
a path, the path ends the hearing at a transcript, and the condition holds of the transcript and
the result. It says what exists and does not compute on the end, so reading it at a written
program does not run the program. -/
def Ends (hearing : Hearing Message CoinType Coin Transcript) (good : Transcript → α → Prop)
    (ended : Option (α × Path Message CoinType Coin)) : Prop :=
  ∃ result path transcript, ended = some (result, path) ∧
    hearing.advance path = some (.done transcript) ∧ good transcript result

/-- An end at a result and a path passes where the path ends the hearing at a transcript of
which the condition holds. -/
@[simp]
theorem Ends.some_iff {hearing : Hearing Message CoinType Coin Transcript}
    {good : Transcript → α → Prop} {result : α} {path : Path Message CoinType Coin} :
    Ends hearing good (some (result, path)) ↔
      ∃ transcript, hearing.advance path = some (.done transcript) ∧ good transcript result :=
  ⟨fun ⟨_, _, transcript, same, reached, holds⟩ => by
      cases same
      exact ⟨transcript, reached, holds⟩,
    fun ⟨transcript, reached, holds⟩ => ⟨result, path, transcript, rfl, reached, holds⟩⟩

/-- A run that did not return passes at no condition. -/
@[simp]
theorem Ends.not_none {hearing : Hearing Message CoinType Coin Transcript}
    {good : Transcript → α → Prop} :
    ¬ Ends hearing good (none : Option (α × Path Message CoinType Coin)) :=
  fun ⟨_, _, _, same, _⟩ => nomatch same

end Ends

end

end Demonstrandum
