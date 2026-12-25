module

import Demonstrandum.Bridge.Program.Samples

/-! A process with its samples read from a tape.

Two samples of one type are two places of the tape, so they may differ. A process that asks no
sample is itself at every tape. The control: an operation that is no sample stays, and the tape
after it is the tape before it, so a tape answers samples and nothing else. -/

namespace DemonstrandumTests.Bridge.Program.Samples

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v}

-- Two samples of one type: the first and the second place of the tape.
example (operation : Operation I) (samples : operation.declaration.key = Core.sample.key)
    (tape : Tape I) :
    resolved I tape (liftM ((signature I).query (.inl operation)) >>= fun first =>
      liftM ((signature I).query (.inl operation)) >>= fun second =>
        (pure (first, second) : Process I _)) =
      pure (tape 0 ⟨operation.reply, sample_isCoin operation samples⟩,
        tape 1 ⟨operation.reply, sample_isCoin operation samples⟩) := by
  rw [resolved_sample operation samples (sample_isCoin operation samples),
    resolved_sample operation samples (sample_isCoin operation samples)]
  rfl

-- A process that performs one operation, which is no sample, is itself at every tape.
example (operation : Operation I) (other : operation.declaration.key ≠ Core.sample.key)
    (tape : Tape I) :
    resolved I tape (liftM ((signature I).query (.inl operation)) >>= fun reply =>
      (pure reply : Process I _)) =
      liftM ((signature I).query (.inl operation)) >>= fun reply => pure reply := by
  rw [resolved_other operation other]
  rfl

-- The control: after an operation that is no sample, a sample is still the first place of the
-- tape.
example (operation drawn : Operation I) (other : operation.declaration.key ≠ Core.sample.key)
    (samples : drawn.declaration.key = Core.sample.key) (tape : Tape I) :
    resolved I tape (liftM ((signature I).query (.inl operation)) >>= fun _ =>
      liftM ((signature I).query (.inl drawn)) >>= fun value => (pure value : Process I _)) =
      liftM ((signature I).query (.inl operation)) >>= fun _ =>
        pure (tape 0 ⟨drawn.reply, sample_isCoin drawn samples⟩) := by
  rw [resolved_other operation other]
  refine bind_congr fun _ => ?_
  rw [resolved_sample drawn samples (sample_isCoin drawn samples)]
  rfl

end DemonstrandumTests.Bridge.Program.Samples
