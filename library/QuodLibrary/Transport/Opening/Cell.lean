module

public import Demonstrandum.Bridge.Opening.Charges
public import QuodLibrary.Transport.Line

/-! # The cell of the line in a table of services

At a valid assembly, an operation that the line's port pays is answered by the line's random
oracle at the port's projection, with every cache of the primitives as it was
(`ServiceTable.run_line_bind`); at the line's hash of the bytes `line`, the run is the line's
random oracle at those bytes (`ServiceTable.line_answer`).

SKELETON: real.
-/

@[expose] public section

/-! ## A cell step leaves every primitive cache unchanged -/

namespace QuodLibrary.Transport.ServiceTable

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]
  (a : ServiceTable v X Seed)

/-- **An operation that the line's port pays is answered by the line's random oracle**: at a valid
assembly, the run of the operation and then `rest` at the table's state is the line's random oracle
at the port's projection of the operation, and then `rest` at its answer, with the cache of the
primitives as it was. -/
theorem run_line_bind (valid : a.assembly.valid = true) (op : Operation a.model.interpretation)
    (paid : within (a.linePorts.map (·.operation)) op = true) {α : Type}
    (rest : El a.model.interpretation.carrier op.reply → Process a.model.interpretation α)
    (lineCache : (X →ₒ Seed).QueryCache) (hashCache : a.prim.QueryCache) :
    (Execution.run a.model.services (perform op >>= rest)).run (a.state lineCache hashCache) =
      ((X →ₒ Seed).randomOracle (a.linePort.project ⟨op, paid⟩).val).run lineCache >>=
        fun answer => (Execution.run a.model.services
          (rest (cast (a.linePort.project ⟨op, paid⟩).property answer.1))).run
            (a.state answer.2 hashCache) := by
  let ref : Ideal.Reference a.lineService.install a.model.ideals := .here _
  refine (Assembly.run_service_bind valid ref op paid rest [] []
    (lineCache, HashService.states a.hashes hashCache)).trans ?_
  erw [a.linePort.answer ⟨_, paid⟩ lineCache, bind_map_left]
  rfl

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
  rw [run_line_bind s valid _ paid]
  simp only [Execution.run_pure, map_eq_bind_pure_comp]
  erw [projected]
  congr 1
  funext result
  erw [StateT.run_pure, cast_cast, cast_eq]
  rfl

end QuodLibrary.Transport.ServiceTable

end
