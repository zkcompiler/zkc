module

public import Demonstrandum.Theory.Compose.Inside
public import DemonstrandumTests.Theory.Compose.Seq

/-!
Rounds of a body, at the first part of the tests of a sequence: a bit is heard and a bit is
said, and the output claim is that the claim holds or the two bits are the same. Three rounds
of it, each at the output of the one before, are its iteration: the hearing hears and draws
three times, the decision accepts the output that the rounds give, the record is that of the
sequence round by round, a run has three blocks and not two, and the error of a position is at
most three halves. No round accepts its claim alone, and the transcripts of rounds read back
from their list.
-/

namespace DemonstrandumTests.Theory.Compose.Iterate

open Demonstrandum OracleSpec OracleComp DemonstrandumTests.Theory.Compose.Seq

@[expose] public section

/-- Three rounds of the guess, from the round zero. -/
def threeGuesses : Interaction Bool Unit Bit Bool (Rounds (Bool × Bool) 3) Bool :=
  Interaction.iterate (fun _ => guess) (fun _ => guessOutput) 3 0

/-- Their record, from the record of one guess, at the one relation that the claim holds. -/
noncomputable def threeSound :
    RoundByRound threeGuesses holdsTrue holdsTrue
      (Backward.iterate (fun _ => guess) (fun _ => guessOutput) (fun _ => keeps Bool Bool) 3 0)
      (Interaction.iterateError (fun _ => guess) (fun _ => guessOutput)
        (fun _ _ _ => 1 / 2) 3 0) :=
  RoundByRound.iterate (fun _ => guess) (fun _ => guessOutput) (fun _ => holdsTrue)
    (fun _ => guessSound) 3 0

/-- The same as an export. -/
noncomputable def threeExport : Export threeGuesses holdsTrue holdsTrue :=
  Export.iterate (fun _ => guessOutput) (fun _ => holdsTrue)
    (fun _ => ⟨Unit, keeps Bool Bool, fun _ _ => 1 / 2, guessSound⟩) 3 0

end

-- The hearing: a bit heard and a coin, three times, then the end.
example : ((threeGuesses.hearing false).advance [.heard true]).map (·.atCoin) = some true := rfl
example : ((threeGuesses.hearing false).advance [.heard true, .coin () true]).map (·.atCoin) =
    some false := rfl
example : (threeGuesses.hearing false).advance [.heard true, .coin () false, .heard true,
    .coin () true, .heard false, .coin () false] =
    some (.done ((true, false), (true, true), (false, false), ())) := rfl

-- The claim of each round is the output of the one before: false, then false, then true.
example : Interaction.iterateOutput (fun _ => guessOutput) 3 0 false
    ((true, false), (true, true), (false, false), ()) = true := rfl
example : threeGuesses.accepts false ((true, false), (true, true), (false, false), ()) true :=
  ⟨rfl, rfl, rfl, rfl⟩
-- The control: the rounds accept no other output.
example : ¬ threeGuesses.accepts false ((true, false), (true, true), (false, false), ()) false :=
  fun accepted => Bool.false_ne_true
    (Interaction.iterate_accepts (fun _ => guess) (fun _ => guessOutput) 3 0 _ _ _ accepted)
-- With no bit the same, the output stays false.
example : threeGuesses.accepts false ((true, false), (true, false), (false, true), ()) false :=
  ⟨rfl, rfl, rfl, rfl⟩

-- No round accepts its claim as its output and nothing else.
example : (Interaction.iterate (fun _ => guess) (fun _ => guessOutput) 0 0).accepts true ()
    true := rfl
example : ¬ (Interaction.iterate (fun _ => guess) (fun _ => guessOutput) 0 0).accepts true ()
    false := Bool.false_ne_true

-- Three blocks, the product of the rounds and the blocks of a round; not two.
example (claim : Bool) : (threeGuesses.hearing claim).blocksAtMost 3 :=
  Interaction.iterate_blocksAtMost (fun _ => guess_blocks) 3 0 claim
example : ¬ (threeGuesses.hearing false).blocksAtMost 2 := fun atMost =>
  atMost true true true true true

-- The error of a position is at most three halves.
example (claim : Bool) (path : Path Bool Unit Bit) :
    Interaction.iterateError (fun _ => guess) (fun _ => guessOutput) (fun _ _ _ => 1 / 2) 3 0
      claim path ≤ 3 * (1 / 2) :=
  Interaction.iterateError_le (fun _ => guess) (fun _ => guessOutput)
    (fun _ _ _ => le_rfl) 3 0 claim path

-- Past the first round, the error is that of the rest at the rest of the path.
example (claim heard said : Bool) :
    Interaction.iterateError (fun _ => guess) (fun _ => guessOutput) (fun _ _ _ => 1 / 2) 3 0
      claim [.heard heard, .coin () said] =
    Interaction.iterateError (fun _ => guess) (fun _ => guessOutput) (fun _ _ _ => 1 / 2) 2 1
      (guessOutput claim (heard, said)) [] := rfl

-- The transcripts of rounds as a list, and back.
example : Rounds.toList 3 (((true, false), (true, true), (false, false), ()) :
    Rounds (Bool × Bool) 3) = [(true, false), (true, true), (false, false)] := rfl
example : (Rounds.ofList 3 [(true, false), (true, true), (false, false)] :
    Rounds (Bool × Bool) 3) = ((true, false), (true, true), (false, false), ()) := rfl

-- The record carries to the rounds with their transcripts as a list.
noncomputable example :
    RoundByRound (threeGuesses.throughTranscript (Rounds.toList 3) (Rounds.ofList 3)) holdsTrue
      holdsTrue
      (Backward.iterate (fun _ => guess) (fun _ => guessOutput) (fun _ => keeps Bool Bool) 3 0)
      (Interaction.iterateError (fun _ => guess) (fun _ => guessOutput)
        (fun _ _ _ => 1 / 2) 3 0) :=
  threeSound.ofInside (Interaction.throughTranscript_inside _ _ (Rounds.ofList_toList 3))
example : (threeGuesses.throughTranscript (Rounds.toList 3) (Rounds.ofList 3)).accepts false
    [(true, false), (true, true), (false, false)] true := ⟨rfl, rfl, rfl, rfl⟩

end DemonstrandumTests.Theory.Compose.Iterate
