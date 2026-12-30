module

public import QuodLibraryTests.Transport.Table
public import Demonstrandum.Bridge.Line.Transport
public import Demonstrandum.Theory.Interaction
import Demonstrandum.Theory.Compose.Seq
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The round-by-round record of a protocol that guesses a coin, shared by the scheme of programs
written by hand (`QuodLibraryTests.Transport.Line`) and the one of generated programs
(`QuodLibraryTests.Transport.Generated`): a bit is heard, a Boolean coin is drawn, and what follows
draws no other coin (`guessThen`). Where a false claim is accepted only if the bit is the coin, the
error is one half at the one block (`guessingRecord`). -/

namespace QuodLibraryTests.Transport.Guess

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodLibraryTests.Transport.Table

@[expose] public section

/-- The hearings over the vocabulary, with the transcripts as universal values. -/
abbrev Heard (Message : Type) : Type := Hearing Message Coins (CoinOf L) (Val L.carrier)

/-- What follows the bit and the coin. -/
abbrev After (Message : Type) : Type := El L.carrier .bool → CoinOf L boolCoin → Heard Message

/-- The hearing at a reader: a bit is heard, a Boolean coin is drawn, and `after` follows; a message
that does not read is a rejection. -/
def guessThen {Message : Type} (read : Reader L Message) (after : After Message) :
    Heard Message :=
  .hear fun first =>
    match read .bool first with
    | none => .reject
    | some guess => .coin boolCoin (after guess)

section

variable {Message : Type} {read : Reader L Message} {after : After Message}

/-- Where a path leads: nowhere, to a rejection after a message that does not read, to the coin
after a bit that reads, or past the coin to where the rest of the path leads. -/
theorem guessThen_advance {path : Path Message Coins (CoinOf L)} {hearing : Heard Message}
    (found : (guessThen read after).advance path = some hearing) :
    (path = [] ∧ hearing = guessThen read after) ∨ hearing = .reject ∨
      ∃ (first : Message) (guess : El L.carrier .bool), read .bool first = some guess ∧
        ((path = [.heard first] ∧ hearing = .coin boolCoin (after guess)) ∨
          ∃ (coin : CoinOf L boolCoin) (rest : Path Message Coins (CoinOf L)),
            path = .heard first :: .coin boolCoin coin :: rest ∧
              (after guess coin).advance rest = some hearing) := by
  rcases path with _ | ⟨step, rest⟩
  · exact .inl ⟨rfl, (Option.some.inj found).symm⟩
  rcases step with first | ⟨type, value⟩
  swap
  · cases found
  change (match read .bool first with
    | none => Hearing.reject
    | some guess => Hearing.coin boolCoin (after guess)).advance rest = _ at found
  split at found
  · rcases rest with _ | ⟨step, rest⟩ <;> cases found
    exact .inr (.inl rfl)
  rename_i guess reads
  refine .inr (.inr ⟨first, guess, reads, ?_⟩)
  rcases rest with _ | ⟨step, rest⟩
  · exact .inl ⟨rfl, (Option.some.inj found).symm⟩
  rcases step with second | ⟨type, coin⟩
  · cases found
  change (if same : type = boolCoin then (after guess (same ▸ coin)).advance rest
    else none) = _ at found
  split at found
  · rename_i same
    subst same
    exact .inr ⟨coin, rest, rfl, found⟩
  · cases found

/-- A path to a transcript: a bit that reads, a coin, and a path of what follows to it. -/
theorem guessThen_done {path : Path Message Coins (CoinOf L)} {transcript : Val L.carrier}
    (found : (guessThen read after).advance path = some (.done transcript)) :
    ∃ (first : Message) (guess : El L.carrier .bool) (coin : CoinOf L boolCoin)
      (rest : Path Message Coins (CoinOf L)),
      path = .heard first :: .coin boolCoin coin :: rest ∧ read .bool first = some guess ∧
        (after guess coin).advance rest = some (.done transcript) := by
  rcases guessThen_advance found with
    ⟨_, same⟩ | same | ⟨first, guess, reads, ⟨_, same⟩ | ⟨coin, rest, path, ends⟩⟩
  · cases same
  · cases same
  · cases same
  · exact ⟨first, guess, coin, rest, path, reads, ends⟩

/-- A hearing of no block stands at no coin, however far it is heard. -/
theorem quiet_advance {hearing reached : Heard Message} (quiet : hearing.blocksAtMost 0) :
    {path : Path Message Coins (CoinOf L)} → hearing.advance path = some reached →
      reached.atCoin = false
  | [], found => by
    cases hearing <;> cases found <;> first | rfl | exact quiet.elim
  | step :: rest, found => by
    cases hearing <;> cases step <;>
      first | cases found | exact quiet.elim | exact quiet_advance (quiet _) found

/-- The block of a hearing of no block draws nothing. -/
theorem quiet_block {hearing : Heard Message} (quiet : hearing.blocksAtMost 0) :
    hearing.block = pure ([], hearing) := by
  cases hearing <;> first | rfl | exact quiet.elim

/-- A path to a coin, where what follows the coin draws no other: one bit that reads. -/
theorem guessThen_atCoin (quiet : ∀ guess coin, (after guess coin).blocksAtMost 0)
    {path : Path Message Coins (CoinOf L)} {hearing : Heard Message}
    (found : (guessThen read after).advance path = some hearing) (coin : hearing.atCoin = true) :
    ∃ (first : Message) (guess : El L.carrier .bool), path = [.heard first] ∧
      read .bool first = some guess ∧ hearing = .coin boolCoin (after guess) := by
  rcases guessThen_advance found with
    ⟨_, rfl⟩ | rfl | ⟨first, guess, reads, ⟨path, same⟩ | ⟨drawn, rest, _, ends⟩⟩
  · cases coin
  · cases coin
  · exact ⟨first, guess, path, reads, same⟩
  · rw [quiet_advance (quiet guess drawn) ends] at coin
    cases coin

/-- The hearing has at most one block, where what follows the coin has none. -/
theorem guessThen_blocks (quiet : ∀ guess coin, (after guess coin).blocksAtMost 0) :
    (guessThen read after).blocksAtMost 1 := by
  intro first
  change (match read .bool first with
    | none => .reject
    | some guess => .coin boolCoin (after guess) : Heard Message).blocksAtMost 1
  split
  · trivial
  · exact fun coin => Hearing.blocksInside_of_blocksAtMost _ (quiet _ coin)

/-- The block at the coin: one uniform Boolean coin. -/
theorem block_after (quiet : ∀ guess coin, (after guess coin).blocksAtMost 0)
    (guess : El L.carrier .bool) :
    Hearing.block (.coin boolCoin (after guess)) =
      (fun coin => ([.coin boolCoin coin], after guess coin)) <$> ($ᵗ (CoinOf L boolCoin)) := by
  simp only [Hearing.block, map_eq_bind_pure_comp]
  refine bind_congr fun coin => ?_
  rw [quiet_block (quiet guess coin)]
  rfl

end

/-- The predicate of the record: the claim holds, or the path starts with a guess of the
coin. -/
def guessed (stated : El L.carrier .bool) (path : Path (Val L.carrier) Coins (CoinOf L))
    (_ : Unit) : Prop :=
  stated = true ∨ ∃ (guess : Bool) (rest : Path (Val L.carrier) Coins (CoinOf L)),
    path = .heard (.bool guess) :: .coin boolCoin guess :: rest

/-- **The record of soundness of a protocol that guesses a coin**, over universal values: a false
claim is accepted only where the bit is the coin (`rejects`), which a uniform coin is with one
half. -/
noncomputable def guessingRecord
    {interaction : Interaction (Val L.carrier) Coins (CoinOf L) (El L.carrier .bool)
      (Val L.carrier) Unit}
    {after : After (Val L.carrier)}
    (closed : ∀ stated, interaction.hearing stated = guessThen (decode L.carrier) after)
    (quiet : ∀ guess coin, (after guess coin).blocksAtMost 0)
    (rejects : ∀ {guess coin : Bool} {rest : Path (Val L.carrier) Coins (CoinOf L)}
      {transcript : Val L.carrier}, (after guess coin).advance rest = some (.done transcript) →
        guess ≠ coin → ¬ interaction.accepts false transcript ()) :
    RoundByRound interaction (fun stated (_ : Unit) => stated = true) (fun _ (_ : Unit) => True)
      (Backward.unit (Val L.carrier) Coins (CoinOf L) (El L.carrier .bool))
      (fun _ _ => (1 : ENNReal) / 2) where
  holds := guessed
  start := fun _ _ held => ⟨(), rfl, held.resolve_right fun ⟨_, _, empty⟩ => by cases empty⟩
  heard := fun _ path _ _ held => ⟨(), rfl, held.imp_right fun ⟨guess, rest, same⟩ => by
    rcases path with _ | ⟨first, _ | ⟨second, path⟩⟩
    · simp at same
    · simp at same
    · simp only [List.cons_append, List.cons.injEq] at same
      exact ⟨guess, path, by rw [same.1, same.2.1]⟩⟩
  finish := fun stated path transcript _ _ found accepted _ => ⟨(), rfl, by
    rcases Bool.eq_false_or_eq_true stated with held | refused
    · exact .inl held
    · right
      rw [closed] at found
      obtain ⟨first, guess, coin, rest, rfl, reads, ends⟩ := guessThen_done found
      rw [decode_bool reads]
      refine ⟨guess, rest, ?_⟩
      by_cases same : guess = coin
      · rw [same]
      · subst refused
        exact (rejects ends same accepted).elim⟩
  bound := fun stated path hearing found atCoin => by
    rw [closed] at found
    obtain ⟨first, guess, rfl, reads, rfl⟩ := guessThen_atCoin quiet found atCoin
    rw [decode_bool reads, block_after quiet, prEvent_map]
    rcases Bool.eq_false_or_eq_true stated with held | refused
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun coin event => ?_) zero_le
      obtain ⟨_, _, fresh⟩ := event
      exact fresh ⟨(), Backward.unit_along _ _ _ _, .inl held⟩
    · subst refused
      calc _ ≤ Pr{let coin ← $ᵗ (CoinOf L boolCoin)}[coin = guess] :=
            prEvent_mono _ _ _ fun coin event => by
              obtain ⟨_, after, _⟩ := event
              rcases after with held | ⟨other, rest, same⟩
              · cases held
              · obtain ⟨front, tail⟩ := List.cons.inj same
                obtain ⟨said, -⟩ := List.cons.inj tail
                exact (eq_of_heq (Path.Step.coin.inj said).2).trans
                  (Val.bool.inj (Path.Step.heard.inj front)).symm
        _ = 1 / 2 :=
          (SampleableType.prEvent_uniformSample_eq_singleton_natCard (α := CoinOf L boolCoin)
            guess).trans (by show ((Nat.card Bool : Nat) : ENNReal)⁻¹ = 1 / 2; simp)

end

end QuodLibraryTests.Transport.Guess
