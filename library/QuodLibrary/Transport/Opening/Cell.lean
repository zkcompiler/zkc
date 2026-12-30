module

public import Demonstrandum.Bridge.Opening.Charges
public import QuodLibrary.Transport.Line

/-! # The line's hash in a table of services

At a valid assembly, the run of the line's hash of the bytes `line` is the line's random oracle at
those bytes, with every cache of the primitives as it was (`ServiceTable.line_answer`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Transport.ServiceTable

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary}

open QuodLibrary.Transport

/-- **The line's hash of bytes is the line's random oracle at those bytes**: at a valid assembly,
where the line's port pays the hash of the bytes `line` and projects it to those bytes, the run of
the hash, its reply read as a seed, is the line's random oracle at the bytes, with the cache of the
primitives as it was. -/
theorem line_answer {width capacity : Nat}
    (s : ServiceTable v ByteArray (QuodLibrary.Transport.Seed width capacity))
    (valid : s.assembly.valid = true)
    (admitted : admits v (hash width capacity) [] [] = true) (line : List UInt8)
    (paid : within (s.linePorts.map (·.operation))
      (hashAt s.model.interpretation admitted line) = true)
    (projected : (s.linePort.project ⟨hashAt s.model.interpretation admitted line, paid⟩).val =
      ⟨line.toArray⟩)
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed width capacity).QueryCache)
    (hashCache : s.prim.QueryCache) :
    (Execution.run s.model.services
        ((fun reply => cast (seed_values s.model.interpretation.carrier width capacity
            [] []).symm reply) <$>
          perform (hashAt s.model.interpretation admitted line))).run
        (s.state lineCache hashCache) =
      (fun answer => (Except.ok answer.1, s.state answer.2 hashCache)) <$>
        ((ByteArray →ₒ QuodLibrary.Transport.Seed width capacity).randomOracle
          ⟨line.toArray⟩).run lineCache := by
  change (Execution.run s.model.services (perform (hashAt s.model.interpretation admitted line) >>=
      fun reply => pure (cast (seed_values s.model.interpretation.carrier width capacity
        [] []).symm reply))).run (s.state lineCache hashCache) = _
  rw [s.run_cell_bind valid _ paid]
  simp only [Execution.run_pure, map_eq_bind_pure_comp]
  erw [projected]
  congr 1
  funext result
  erw [StateT.run_pure, cast_cast, cast_eq]
  rfl

end QuodLibrary.Transport.ServiceTable

end
