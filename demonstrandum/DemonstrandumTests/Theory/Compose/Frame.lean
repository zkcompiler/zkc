module

public import Demonstrandum.Theory.Compose.Frame
public import DemonstrandumTests.Theory.Compose.Inside

/-!
A record in a frame, at the first part of the tests of a sequence called from a caller that holds
a bit of its own beside the claim.

While the part runs, the caller still owes that its bit is one. The part's export and its record
of completeness carry into the frame: the relation of the frame is that the caller's bit is one
and the claim holds, and the caller's output relation is that its bit is one and the output
claim holds, which gives back what the caller owed and the part's output relation.

The controls: a caller whose output relation forgets what it owed has no record of soundness at
the part's error, since at a frame where its bit is zero and the claim is true every end is
accepted into that relation; and a caller that owes nothing, at that same output relation, has no
record of completeness, since the frame after keeps the bit zero.
-/

namespace DemonstrandumTests.Theory.Compose.Frame

open Demonstrandum OracleSpec OracleComp DemonstrandumTests.Theory.Compose.Seq
  DemonstrandumTests.Theory.Compose.Complete DemonstrandumTests.Theory.Compose.Inside

@[expose] public section

/-! ## A child in a frame -/

/-- The first part of the tests in a product frame: the caller's bit beside the claim. -/
abbrev guessInProduct : Interaction Bool Unit Bit (Bool × Bool) (Bool × Bool) (Bool × Bool) :=
  guess.inProduct

-- It hears as the part at the claim read off the frame, and keeps the caller's bit after it.
example (frame : Bool × Bool) : guessInProduct.hearing frame = guess.hearing frame.2 := rfl
example : guessInProduct.accepts (true, false) (true, true) (true, true) := ⟨true, rfl, rfl⟩

/-- Control of the frame after: it is the caller's part with the output put in, not another
part. -/
theorem guessInProduct_keeps_part : ¬ guessInProduct.accepts (true, false) (true, true) (false, true) :=
  fun ⟨_, _, after⟩ => Bool.noConfusion (Prod.mk.inj after).1

/-- The first part in a frame that keeps the part's transcript too. -/
def guessKeeping : Interaction Bool Unit Bit Bool (Bool × Bool) ((Bool × Bool) × Bool) :=
  guess.inFrame id fun _ transcript output => (transcript, output)

example : guessKeeping.accepts false (true, true) ((true, true), true) := ⟨true, rfl, rfl⟩

/-- Control of `inFrame`: the frame after holds the transcript heard, not another. -/
theorem guessKeeping_keeps_transcript :
    ¬ guessKeeping.accepts false (true, true) ((false, false), true) :=
  fun ⟨_, _, after⟩ => Bool.noConfusion (Prod.mk.inj (Prod.mk.inj after).1).1

-- `inFrame_fixes`: the frame after the part's fixed output is fixed in the frame.
example : guessInProduct.Fixes fun frame transcript => (frame.1, guessOutput frame.2 transcript) :=
  Interaction.inFrame_fixes guessOutput_fixes Prod.snd fun frame _ output => (frame.1, output)

/-- Control of `inFrame_fixes`: at the part's output function that is not fixed, the frame after
it is not fixed either; at the frame of a false claim, the part accepts false. -/
theorem one_inFrame_not_fixes : ¬ guessInProduct.Fixes fun frame _ => (frame.1, true) :=
  fun fixes => Bool.noConfusion (Prod.mk.inj (fixes (true, false) (true, false) (true, false)
    ⟨false, rfl, rfl⟩)).2

/-! ## The backward maps in a frame -/

-- `inFrame_along`: the part's backward maps, the caller's bit kept.
example : ((keeps Bool Bool).inFrame (Frame := Bool × Bool) (After := Bool × Bool) Prod.snd
    (fun _ => Prod.snd) (id : Bool × Unit → Bool × Unit)).along (true, false) [] oneZero (true, ()) =
      some (true, ()) := by
  rw [Backward.inFrame_along, keeps_along]
  rfl

/-- Backward maps with no step back. -/
def dropsAll : Backward Bool Unit Bit Bool Bool Unit Unit Unit where
  step _ _ _ _ := none
  first _ _ := none
  last _ _ _ _ := none

/-- Control of `inFrame_along`: where the part's maps have no candidate before, the frame's have
none either; the caller's part is no candidate of its own. -/
theorem dropsAll_inFrame_along :
    (dropsAll.inFrame (Frame := Bool × Bool) (After := Bool × Bool) Prod.snd (fun _ => Prod.snd)
      (id : Bool × Unit → Bool × Unit)).along (true, false) [] [.heard true] (true, ()) = none := by
  rw [Backward.inFrame_along]
  rfl

/-! ## The records in a frame -/

/-- What the caller still owes: its bit is one. -/
def owesOne (frame : Bool × Bool) (_ : Unit) : Prop := frame.1 = true

/-- The caller's output relation: its bit is one and the output claim holds. -/
def bothOne (after : Bool × Bool) (_ : Unit × Unit) : Prop := after.1 = true ∧ after.2 = true

/-- **The part's export in the frame.** -/
noncomputable def productExport :
    Export guessInProduct
      (fun frame (witness : Unit × Unit) => owesOne frame witness.1 ∧ holdsTrue frame.2 witness.2)
      bothOne :=
  guessExport.inFrame Prod.snd (fun frame _ output => (frame.1, output)) (fun _ => Prod.snd)
    (fun _ _ _ _ _ _ => rfl) owesOne bothOne id fun _ _ _ _ _ _ _ related => related

-- The errors are the part's at the claim read off the frame; a candidate keeps the caller's
-- part.
example : productExport.error (true, false) [.heard true] = 1 / 2 := rfl
example : productExport.back.first (true, true) ((), ()) = some ((), ()) := rfl

/-- The caller's output relation that forgets what it owed: the output claim holds. -/
def secondOne (after : Bool × Bool) (_ : Unit × Unit) : Prop := after.2 = true

/-- **Control of `Export.inFrame`**: where the caller's output relation does not give back what
it owed, there is no record at the part's error, whatever the backward maps. At the frame whose
bit is zero and whose claim is true, no witness relates and every end is accepted into that
relation. -/
theorem forgetting_no_record {Candidate : Type}
    (back : Backward Bool Unit Bit (Bool × Bool) (Bool × Bool) (Unit × Unit) (Unit × Unit)
      Candidate) :
    ¬ Nonempty (RoundByRound guessInProduct
      (fun frame (witness : Unit × Unit) => owesOne frame witness.1 ∧ holdsTrue frame.2 witness.2)
      secondOne back fun _ _ => 1 / 2) := by
  rintro ⟨sound⟩
  have charged := no_record sound (claim := (false, true)) (fun heard said => (heard, said)) rfl
    (fun _ held => Bool.noConfusion held.1) (fun _ => ⟨(false, true), ((), ()), ⟨true, rfl, rfl⟩,
      rfl⟩) true
  exact absurd charged (by norm_num)

/-- **The part's record of completeness in the frame.** -/
noncomputable def productComplete :
    Complete guessInProduct (fun frame transcript => (frame.1, guessOutput frame.2 transcript))
      (fun frame (witness : Unit × Unit) => owesOne frame witness.1 ∧ holdsTrue frame.2 witness.2)
      bothOne 0 :=
  guessComplete.inFrame Prod.snd (fun frame _ output => (frame.1, output)) owesOne bothOne Prod.mk
    fun _ _ _ _ _ owes holds => ⟨owes, holds⟩

-- The prover is the part's at the claim read off the frame.
example : productComplete.speak (true, true) ((), ()) [] = some true := rfl
example : productComplete.carry (true, true) ((), ()) [] = some ((), ()) := rfl

/-- **Control of `Complete.inFrame`**: a caller that owes nothing cannot give back its output
relation; at the frame whose bit is zero there is no record below one. -/
theorem owing_nothing_not_complete (failure : ENNReal) (below : failure < 1) :
    ¬ Nonempty (Complete guessInProduct
      (fun frame transcript => (frame.1, guessOutput frame.2 transcript))
      (fun frame (witness : Unit × Unit) => True ∧ holdsTrue frame.2 witness.2) bothOne failure) :=
  no_complete below (claim := (false, true)) (witness := ((), ())) ⟨trivial, rfl⟩
    fun _ _ _ held => Bool.noConfusion held.1

end

end DemonstrandumTests.Theory.Compose.Frame
