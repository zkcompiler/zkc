module

public import Demonstrandum.Theory.Speaking

/-!
# A speaker through a change of its wire and of its own operations

The laws of the named steps of a speaker and of the handler that carries it, whose definitions
are with the speaker (`Demonstrandum.Theory.Speaking`). A computation over the own operations is
answered by the handler of the own operations and leaves the path as it is
(`Speaking.said_asking`); a list of values said is appended to the path, as heard
(`Speaking.said_sayAll`).

What a speaker carried to another wire and other own operations says (`Speaking.through`) is
what the speaker says, with each value heard along its path through the map (`Path.mapHeard`),
its own operations answered as the computations are, and its coins drawn at the path through
the map (`Speaking.said_through`). No hypothesis: the law is an induction on the program.

A computation under a function that answers every own operation (`answering`) is the
computation answered by the function (`simulateQ_answering`): the form in which a prover that
asks a primitive is run where the primitive answers as one function.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message Other CoinType : Type} {Coin : CoinType → Type}

/-! ## A path through a map -/

/-- A path through a map, appended, is the paths through the map. -/
theorem Path.mapHeard_append (change : Message → Other)
    (first second : Path Message CoinType Coin) :
    Path.mapHeard change (first ++ second) =
      Path.mapHeard change first ++ Path.mapHeard change second :=
  List.map_append

/-- A path through the map that changes nothing is the path. -/
theorem Path.mapHeard_id (path : Path Message CoinType Coin) :
    Path.mapHeard (fun message => message) path = path := by
  induction path with
  | nil => rfl
  | cons step rest same =>
    cases step <;> exact congrArg (List.cons _) same

variable {ι κ : Type} {own : OracleSpec.{0, 0} ι} {other : OracleSpec.{0, 0} κ} {α β : Type}

/-! ## One function that answers -/

/-- A computation under a function that answers is the computation answered by the function. -/
theorem simulateQ_answering {spec : OracleSpec.{0, 0} ι} (answers : QueryImpl spec Id)
    (computation : OracleComp spec α) :
    simulateQ (answering answers) computation = some (simulateQ answers computation).run := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp
  | query_bind asked rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact ih _

/-! ## The steps of a speaker -/

namespace Speaking

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **A computation over the own operations, and then the rest**: the computation answered by
the handler of the own operations, and then the rest from the same path. -/
theorem said_asking (answer : QueryImpl own m)
    (draw : Path Message CoinType Coin → (type : CoinType) → m (Coin type))
    (computation : OracleComp own α) (next : α → Speaking own Message Coin β)
    (start : Path Message CoinType Coin) :
    Speaking.said answer draw (asking computation >>= next) start =
      simulateQ answer computation >>= fun value =>
        Speaking.said answer draw (next value) start := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [asking]
  | query_bind asked rest ih =>
    simp only [asking, simulateQ_bind, simulateQ_spec_query, bind_assoc] at ih ⊢
    rw [Speaking.said_own]
    congr 1
    funext value
    exact ih value

/-- **Values said in order, and then the rest**: the rest from the path with the values appended,
as heard. -/
theorem said_sayAll (answer : QueryImpl own m)
    (draw : Path Message CoinType Coin → (type : CoinType) → m (Coin type))
    (messages : List Message) (next : Unit → Speaking own Message Coin β)
    (start : Path Message CoinType Coin) :
    Speaking.said answer draw (sayAll messages >>= next) start =
      Speaking.said answer draw (next ()) (start ++ messages.map .heard) := by
  induction messages generalizing start with
  | nil => simp [sayAll]
  | cons message rest ih =>
    rw [sayAll, bind_assoc, say, Speaking.said_say, ih, List.map_cons, List.append_assoc]
    rfl

/-- Values said in order and nothing after: the path with the values appended, as heard. -/
theorem said_sayAll_alone (answer : QueryImpl own m)
    (draw : Path Message CoinType Coin → (type : CoinType) → m (Coin type))
    (messages : List Message) (start : Path Message CoinType Coin) :
    Speaking.said answer draw (sayAll messages) start =
      pure ((), start ++ messages.map .heard) := by
  rw [← bind_pure (sayAll messages), said_sayAll]
  simp [Speaking.said]

/-- **What a carried speaker says** is what the speaker says, each value heard along its path
through the map, its own operations answered as the computations that stand for them are, and
its coins drawn at the path through the map. -/
theorem said_through (change : Message → Other) (lift : QueryImpl own (OracleComp other))
    (answer : QueryImpl other m)
    (draw : Path Other CoinType Coin → (type : CoinType) → m (Coin type))
    (speaker : Speaking own Message Coin α) (start : Path Message CoinType Coin) :
    Speaking.said answer draw (simulateQ (through change lift) speaker)
        (Path.mapHeard change start) =
      (fun out => (out.1, Path.mapHeard change out.2)) <$>
        Speaking.said ⟨fun asked => simulateQ answer (lift asked)⟩
          (fun path => draw (Path.mapHeard change path)) speaker start := by
  induction speaker using OracleComp.inductionOn generalizing start with
  | pure value => simp [Speaking.said]
  | query_bind asked next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases asked with (message | type) | asked
    · change Speaking.said answer draw (say (change message) >>= _) _ = _
      rw [say, Speaking.said_say, Speaking.said_say]
      have step := ih () (start ++ [.heard message])
      rw [Path.mapHeard_append] at step
      exact step
    · change Speaking.said answer draw (await type >>= _) _ = _
      rw [await, Speaking.said_coin, Speaking.said_coin, map_bind]
      congr 1
      funext value
      have step := ih value (start ++ [.coin type value])
      rw [Path.mapHeard_append] at step
      exact step
    · change Speaking.said answer draw (asking (lift asked) >>= _) _ = _
      rw [said_asking, Speaking.said_own, map_bind]
      congr 1
      funext value
      exact ih value start

end Speaking

end

end Demonstrandum
