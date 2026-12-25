module

public import Demonstrandum.Theory.Interaction.Paths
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
A coin of a path through a map is a coin of the path at the place that maps to its place
(`Path.mapHeard_split`), and the map keeps the coins since the last value heard
(`Path.coinsSince_mapHeard`).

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

/-- A coin of a mapped path is a coin of the path, at the place that maps to its place. -/
theorem Path.mapHeard_split (change : Message → Other) (path : Path Message CoinType Coin)
    (more : Path Other CoinType Coin) (type : CoinType) (value : Coin type)
    (rest : Path Other CoinType Coin)
    (split : Path.mapHeard change path = more ++ .coin type value :: rest) :
    ∃ before after, path = before ++ .coin type value :: after ∧
      Path.mapHeard change before = more ∧ Path.mapHeard change after = rest := by
  obtain ⟨before, tail, whole, first, second⟩ := List.map_eq_append_iff.mp split
  obtain ⟨step, after, tailed, stepped, last⟩ := List.map_eq_cons_iff.mp second
  subst whole tailed
  cases step with
  | heard message => cases stepped
  | coin kind drawn =>
    cases stepped
    exact ⟨before, after, rfl, first, last⟩

/-- The coins since the last value heard are those of the mapped path. -/
theorem Path.coinsSince_mapHeard (change : Message → Other) (path : Path Message CoinType Coin) :
    Path.coinsSince (Path.mapHeard change path) = Path.coinsSince path := by
  induction path using List.reverseRecOn with
  | nil => rfl
  | append_singleton path step same =>
    rw [Path.mapHeard_append]
    cases step with
    | heard message =>
      exact (Path.coinsSince_heard _ (change message)).trans (Path.coinsSince_heard _ _).symm
    | coin type value =>
      exact (Path.coinsSince_coin _ type value).trans
        ((congrArg (· + 1) same).trans (Path.coinsSince_coin _ _ _).symm)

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
