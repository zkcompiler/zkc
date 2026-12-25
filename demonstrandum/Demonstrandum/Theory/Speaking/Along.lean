module

public import Demonstrandum.Theory.Speaking

/-!
# What a speaker says along its path

Two laws of the run of a speaker whose own operations and coins may fail (`Speaking.said` at
`Option`), each an induction on the program with no hypothesis on it.

The path at which a run ends extends the path at which it starts (`Speaking.said_extends`). And
a run depends on its source of coins only along its own path: where a run at one source ends,
and a second source gives the same coin at every place of that path where a coin is drawn, the
run at the second source ends at the same result and path (`Speaking.said_congr`). So a run
against a chooser of coins is a run against the draws of a line where the path's coins are the
line's draws.

A function over the result of a speaker goes through its run (`Speaking.said_map`).

SKELETON: real.
-/

namespace Demonstrandum.Speaking

open OracleSpec OracleComp

@[expose] public section

variable {κ : Type} {own : OracleSpec.{0, 0} κ} {Message CoinType : Type}
  {Coin : CoinType → Type} {α β : Type}

/-- The path of a run extends the path it started from. -/
theorem said_extends (fixed : QueryImpl own Option)
    (draw : Path Message CoinType Coin → (type : CoinType) → Option (Coin type))
    (speaker : Speaking own Message Coin α) (start : Path Message CoinType Coin)
    {out : α × Path Message CoinType Coin}
    (found : said fixed draw speaker start = some out) :
    ∃ after, out.2 = start ++ after := by
  induction speaker using OracleComp.inductionOn generalizing start with
  | pure value =>
    simp only [Speaking.said, simulateQ_pure, StateT.run_pure] at found
    cases found
    exact ⟨[], (List.append_nil _).symm⟩
  | query_bind asked next ih =>
    rcases asked with (message | type) | asked
    · rw [said_say] at found
      obtain ⟨after, extended⟩ := ih _ _ found
      exact ⟨.heard message :: after, by rw [extended, List.append_assoc]; rfl⟩
    · rw [said_coin] at found
      rcases drawn : draw start type with _ | value
      · rw [drawn] at found
        cases found
      · rw [drawn] at found
        obtain ⟨after, extended⟩ := ih value _ found
        exact ⟨.coin type value :: after, by rw [extended, List.append_assoc]; rfl⟩
    · rw [said_own] at found
      rcases answered : fixed asked with _ | value
      · rw [answered] at found
        cases found
      · rw [answered] at found
        exact ih _ _ found

/-- A run at one source of coins is the run at another that gives the same coins along its
path. -/
theorem said_congr (fixed : QueryImpl own Option)
    (draw other : Path Message CoinType Coin → (type : CoinType) → Option (Coin type))
    (speaker : Speaking own Message Coin α) (start : Path Message CoinType Coin)
    {out : α × Path Message CoinType Coin}
    (found : said fixed other speaker start = some out)
    (same : ∀ more type value rest, out.2 = start ++ more ++ .coin type value :: rest →
      draw (start ++ more) type = other (start ++ more) type) :
    said fixed draw speaker start = some out := by
  induction speaker using OracleComp.inductionOn generalizing start with
  | pure value =>
    simp only [Speaking.said, simulateQ_pure, StateT.run_pure] at found ⊢
    exact found
  | query_bind asked next ih =>
    rcases asked with (message | type) | asked
    · rw [said_say] at found ⊢
      refine ih _ _ found fun more kind value rest split => ?_
      have agree := same (.heard message :: more) kind value rest
        (by rw [split]; simp only [List.append_assoc, List.cons_append, List.nil_append])
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using agree
    · rw [said_coin] at found ⊢
      rcases drawn : other start type with _ | value
      · rw [drawn] at found
        cases found
      · rw [drawn] at found
        replace found : said fixed other (next value)
            (start ++ [.coin type value]) = some out := found
        obtain ⟨after, extended⟩ := said_extends fixed other _ _ found
        have first := same [] type value after
          (by rw [extended]; simp only [List.append_assoc, List.cons_append, List.nil_append,
            List.append_nil])
        rw [List.append_nil] at first
        rw [first, drawn]
        refine ih value _ found fun more kind coin rest split => ?_
        have agree := same (.coin type value :: more) kind coin rest
          (by rw [split]; simp only [List.append_assoc, List.cons_append, List.nil_append])
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using agree
    · rw [said_own] at found ⊢
      rcases answered : fixed asked with _ | value
      · rw [answered] at found
        cases found
      · rw [answered] at found
        exact ih _ _ found same

/-- A function over the result of a speaker goes through its run. -/
theorem said_map (fixed : QueryImpl own Option)
    (draw : Path Message CoinType Coin → (type : CoinType) → Option (Coin type))
    (change : α → β) (speaker : Speaking own Message Coin α)
    (start : Path Message CoinType Coin) :
    said fixed draw (change <$> speaker) start =
      (fun out => (change out.1, out.2)) <$> said fixed draw speaker start := by
  simp only [said, simulateQ_map, StateT.run_map]

end

end Demonstrandum.Speaking
