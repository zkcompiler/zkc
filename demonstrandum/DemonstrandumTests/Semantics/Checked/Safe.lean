module

import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Checked.SafeLaws

/-! A safe process and a value that reads, on small cases: what is safe, what is not, and the
form of a value that reads at a type. -/

namespace DemonstrandumTests.Semantics.Checked.Safe

open Demonstrandum Quod.Datum

abbrev vocabulary : Vocabulary := ⟨[], [], [], []⟩

variable (I : Interpretation vocabulary)

/-- The sample of a Boolean. -/
def sampleBool : Operation I := ⟨Core.sample, [], [.bool], rfl, ()⟩

/-- The operations that sample. -/
def samples : Operation I → Prop := keyed I [Core.sample.key]

-- A sample and then a stop is safe where a sample is allowed: a stop is no fault.
example : Safe I (samples I) (fun _ : Unit => True)
    (perform (sampleBool I) >>= fun _ => exit .stop) :=
  safe_bind I (safe_perform I (sampleBool I) (by simp [samples, keyed, sampleBool])
    (good := fun _ => True) fun _ => trivial) fun _ _ => safe_exit I (by decide)

-- A fault is not safe, whatever is allowed; neither is a sample and then a fault.
example : ¬ Safe I (fun _ => True) (fun _ : Unit => True) (exit .fault) :=
  fun safe => (safe_end_bind_iff I _ _).mp safe rfl

example : ¬ Safe I (fun _ => True) (fun _ : Unit => True)
    (perform (sampleBool I) >>= fun _ => exit .fault) :=
  fun safe => ((safe_end_bind_iff I _ _).mp (((safe_operation_bind_iff I _ _).mp safe).2 true)) rfl

-- A sample is not safe where no operation is allowed.
example : ¬ Safe I (fun _ => False) (fun _ : Bool => True) (perform (sampleBool I)) :=
  fun safe => ((safe_operation_bind_iff I _ _).mp safe).1

-- The rounds of a loop that samples each round: safe at every bound, with the round counted
-- in the state.
example (bound : Nat) :
    Safe I (samples I) (fun result : Nat × (Fin bound → Bool) => result.1 = bound)
      (rounds bound (fun _ count => (fun bit : Bool => (count + 1, bit)) <$>
        perform (sampleBool I)) 0) :=
  safe_mono I
    (safe_rounds I bound _ (fun round count => count = round) (fun _ _ => True)
      (fun round count same => safe_map I (mid := fun _ => True)
        (safe_perform I (sampleBool I) (by simp [samples, keyed, sampleBool]) fun _ => trivial)
        fun _ _ => ⟨by omega, trivial⟩) 0 rfl)
    (fun _ allowed => allowed) fun _ good => good.1

-- A value that reads at a tuple is a tuple of values that read; a natural does not read as a
-- Boolean, and a natural at a bound reads below it alone.
example : Reads I (.tuple [.bool, .nat]) (.tuple [.bool true, .nat 3]) :=
  (reads_tuple I).mpr ⟨_, rfl, (readsAll_cons I).mpr ⟨(reads_bool I).mpr ⟨true, rfl⟩,
    (readsAll_cons I).mpr ⟨(reads_nat I).mpr ⟨3, rfl⟩, readsAll_nil I⟩⟩⟩

example : ¬ Reads I .bool (.nat 3) := fun reads => by
  obtain ⟨bit, same⟩ := (reads_bool I).mp reads
  cases same

example : ¬ Reads I (.bounded 3) (.nat 3) := fun reads => by
  obtain ⟨number, same, below⟩ := (reads_bounded I).mp reads
  cases same
  omega

-- A payload reads at a variant by the case that it is injected at.
example : ¬ Reads I (.variant [.bool, .nat]) (.inject 1 (.bool true)) := fun reads => by
  obtain ⟨position, payload, type, same, found, payloadReads⟩ := (reads_variant I).mp reads
  cases same
  cases Option.some.inj found
  obtain ⟨number, same⟩ := (reads_nat I).mp payloadReads
  cases same

end DemonstrandumTests.Semantics.Checked.Safe
