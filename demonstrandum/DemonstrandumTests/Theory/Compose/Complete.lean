module

public import Demonstrandum.Theory.Compose.Complete
public import DemonstrandumTests.Theory.Compose.Seq
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
Completeness as a record, at the two interactions of one coin each of the tests of a sequence.
The first hears a bit and says one, and its output claim is that its claim holds or the two bits
are the same; the second says a bit and hears one, and accepts where its claim holds or the bit
said is one. At a true claim an honest prover passes both at every coin, so each has a record of
completeness with the error zero; so has their sequence, and so have three rounds of the first.

The control: at a claim that may be false, no prover of the first passes at every coin, since
the coin is drawn after the bit is heard; so there is no record with the error zero at the
relation that holds of every claim.
-/

namespace DemonstrandumTests.Theory.Compose.Complete

open Demonstrandum OracleSpec OracleComp DemonstrandumTests.Theory.Compose.Seq

@[expose] public section

/-- The first part is complete at a true claim: its prover says one, and the output claim is
true whatever the coin. -/
noncomputable def guessComplete : Complete guess guessOutput holdsTrue holdsTrue 0 where
  speak _ _ _ := some true
  carry _ _ _ := some ()
  fails claim _ related := by
    have holds : claim = true := related
    subst holds
    simp [guess, Hearing.honest, Interaction.passes, guessOutput, holdsTrue]

/-- The second part is complete at a true claim: its prover hears the coin and says zero. -/
noncomputable def drawComplete :
    Complete drawFirst (fun _ _ => ()) holdsTrue (fun _ (_ : Unit) => True) 0 where
  speak _ _ _ := some false
  carry _ _ _ := some ()
  fails claim _ related := by
    have holds : claim = true := related
    subst holds
    simp [drawFirst, Hearing.honest, Interaction.passes]

/-- The sequence of the two parts is complete at a true claim, with the errors added. -/
noncomputable def joinedComplete :
    Complete joined (fun claim transcript => (fun _ _ => ()) (guessOutput claim transcript.1)
      transcript.2) holdsTrue (fun _ (_ : Unit) => True) 0 :=
  (guessComplete.seq drawComplete).mono (by simp)

-- Perfect completeness: every end of the honest run of the sequence at the true claim passes.
example (ended : Option (Path Bool Unit Bit × ((Bool × Bool) × (Bool × Bool))))
    (inside : ended ∈ support ((joined.hearing true).honest (joinedComplete.speak true ()))) :
    joined.passes (fun claim transcript => (fun _ _ => ()) (guessOutput claim transcript.1)
      transcript.2) (fun _ (_ : Unit) => True) (joinedComplete.carry true ()) true ended :=
  joinedComplete.passes_of_zero rfl inside

-- The prover of the sequence says the first part's bit at the start, and the second part's
-- past the seam, after the first part's coin and the second's.
example : joinedComplete.speak true () [] = some true := rfl
example : joinedComplete.speak true () [.heard true, .coin () false, .coin () true] =
    some false := rfl

/-- Three rounds of the first part, each at the output claim of the one before, are complete at
a true claim with three times the error of a round. -/
noncomputable def threeComplete :
    Complete (Interaction.iterate (fun _ => guess) (fun _ => guessOutput) 3 0)
      (Interaction.iterateOutput (fun _ => guessOutput) 3 0) holdsTrue holdsTrue (3 * 0) :=
  Complete.iterate (fun _ => holdsTrue) 3 0 fun _ _ _ => guessComplete

example : threeComplete.speak true () [.heard true, .coin () false] = some true := rfl

/-- The control: no prover of the first part passes at every coin at a false claim, so there is
no record with the error zero at the relation that holds of every claim. -/
theorem guess_not_complete :
    ¬ Nonempty (Complete guess guessOutput (fun _ (_ : Unit) => True) holdsTrue 0) := by
  rintro ⟨complete⟩
  cases said : complete.speak false () [] with
  | none =>
    exact complete.passes_of_zero (claim := false) (witness := ()) trivial (ended := none)
      (by simp only [guess, Hearing.honest, said, support_pure, Set.mem_singleton_iff])
  | some bit =>
    have passed := complete.passes_of_zero (claim := false) (witness := ()) trivial
      (ended := some ([.heard bit, .coin () (!bit)], (bit, !bit)))
      (by
        simp only [guess, Hearing.honest, said, support_map, support_bind, support_pure,
          Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨_, ⟨!bit, mem_support_uniformSample _, _, rfl, rfl⟩, rfl⟩)
    simp [Interaction.passes, guess, guessOutput, holdsTrue] at passed

end

end DemonstrandumTests.Theory.Compose.Complete
