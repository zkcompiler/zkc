module

public import QuodLibrary.Transport.Line
public import Demonstrandum.Bridge.Provider.Entry

/-!
# The line at a table of two services

The line of a provider's verifier is the line of `QuodLibrary.Transport` in a world with a
second service, the hash of the provider's primitive, and what follows the line there asks that
service: the checks of the openings hash, and the decision's queries are answered from what the
checks admit. This module is the line's run at acceptance at such a table.

At a table whose first service is the line's hash, the model's world answers a cell of the line
as the random function of the line at the cell's bytes, from the first cache, and leaves the
second cache as it was (`lineCell_answers`). So the line's process, followed by any process of
its result, accepts as the hearing replayed at the line's random function from the first cache
and then the decision and what follows run in the model's world, from the cache that the replay
leaves and the second cache untouched (`tableLine_accepts`, from
`QuodLibrary.Transport.lineProcess_accepts`). The decision and what follows may ask the second
service; an operation of it is answered from the second cache
(`Demonstrandum.ProviderTable.run_hash_bind`).

SKELETON: real. Owed and not stated here: the equation of a provider's verifier in hand with
the line's process followed by the commitment's checks, and the comparison of those checks with
the compiled decision; both are parts of the law of a provider's code
(`QuodLibrary.Provider.providerCodeLaw`).
-/

namespace QuodLibrary.Provider

open Quod.Datum Demonstrandum OracleSpec OracleComp QuodLibrary.Transport

public section

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [SampleableType D]

/-- The hash of the line performed at a table of two services, where the hash is one of the
ports of the first service and the port reads the line off the operation. -/
private theorem hash_answer
    (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) A D)
    (valid : a.assembly.valid = true)
    (admitted : admits v (hash lineWidth lineCapacity) [] [] = true) (line : List UInt8)
    (paid : within (a.linePorts.map (·.operation))
      (hashAt a.model.interpretation admitted line) = true)
    (projected : (a.linePort.project ⟨hashAt a.model.interpretation admitted line, paid⟩).val =
      ⟨line.toArray⟩)
    (lineCache : (ByteArray →ₒ Seed lineWidth lineCapacity).QueryCache)
    (hashCache : (A →ₒ D).QueryCache) :
    (Execution.run a.model.services
        ((fun reply => cast (seed_values a.model.interpretation.carrier lineWidth lineCapacity
            [] []).symm reply) <$>
          perform (hashAt a.model.interpretation admitted line))).run
        (a.state lineCache hashCache) =
      (fun answer => (Except.ok answer.1, a.state answer.2 hashCache)) <$>
        ((ByteArray →ₒ Seed lineWidth lineCapacity).randomOracle ⟨line.toArray⟩).run
          lineCache := by
  change (Execution.run a.model.services (perform (hashAt a.model.interpretation admitted line) >>=
      fun reply => pure (cast (seed_values a.model.interpretation.carrier lineWidth lineCapacity
        [] []).symm reply))).run (a.state lineCache hashCache) = _
  rw [a.run_line_bind valid _ paid]
  simp only [Execution.run_pure, map_eq_bind_pure_comp]
  erw [projected]
  congr 1
  funext result
  erw [StateT.run_pure, cast_cast, cast_eq]
  rfl

/-- **The model's world answers a cell of the line from the first cache**: at a table of two
services whose first is the line's hash at the line's port, the cell of a root, an input and
the chunks heard, run from the state of two caches, is the random function of the line at the
cell's bytes from the first cache, with the second cache as it was. -/
theorem lineCell_answers
    (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) A D)
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (hash lineWidth lineCapacity).key =
      some (hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [port lineWidth lineCapacity] (linePort a.library.interpretation lineFound))
    (admitted : admits v (hash lineWidth lineCapacity) [] [] = true) (root input : List UInt8)
    (before : List (List UInt8))
    (lineCache : (ByteArray →ₒ Seed lineWidth lineCapacity).QueryCache)
    (hashCache : (A →ₒ D).QueryCache) :
    (Execution.run a.model.services
        (lineCell a.model.interpretation admitted root input before)).run
        (a.state lineCache hashCache) =
      (fun answer => (Except.ok answer.1, a.state answer.2 hashCache)) <$>
        ((ByteArray →ₒ Seed lineWidth lineCapacity).randomOracle
          ⟨(addressCell root input before).toArray⟩).run lineCache := by
  obtain ⟨library, sampling, lineName, lineCharge, linePorts, linePort', hashName, hashCharge,
    hashPorts, hashPort⟩ := a
  unfold ProviderTable.lineService at lineServed
  injection lineServed with _ _ ports _ _ _ _ port
  dsimp only at ports port
  subst ports
  cases port
  exact hash_answer _ valid admitted _ (by simp [within, hashAt, port]) rfl lineCache hashCache

/-- **The run of the line's process at a table of two services, at acceptance.** At a table
whose first service is the line's hash, and at a hearing program that asks only `receive` and
`coin`: the line's process on the bytes of a proof, followed by any process of its result,
accepts from the state of two caches as often as this computation does. Bytes that are not
chunks are no acceptance; the hearing is replayed over the chunks at the random function of the
line, from the first cache; no transcript is no acceptance; and at a transcript the decision and
what follows run in the model's world, from the first cache as the replay leaves it and the
second cache as it was.

The decision and what follows may ask the second service, and nothing is asked of how the
hearing program, the decision or what follows end. -/
theorem tableLine_accepts
    (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) A D)
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (hash lineWidth lineCapacity).key =
      some (hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [port lineWidth lineCapacity] (linePort a.library.interpretation lineFound))
    {α : Type} (profile : Nat) (root input : List UInt8)
    (hearing : Process a.model.interpretation (Val a.model.interpretation.carrier))
    (decision : Val a.model.interpretation.carrier →
      Process a.model.interpretation (Val a.model.interpretation.carrier))
    (rest : Val a.model.interpretation.carrier → Process a.model.interpretation α)
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing) (proof : List UInt8)
    (lineCache : (ByteArray →ₒ Seed lineWidth lineCapacity).QueryCache)
    (hashCache : (A →ₒ D).QueryCache) :
    (accepts <$> Execution.run a.model.services
        (lineProcess a.model.interpretation profile (hash_admitted lineFound) root input hearing
          decision proof >>= rest)).run' (a.state lineCache hashCache) =
      match chunkFrames.parse proof with
      | none => pure false
      | some heard =>
        (replay (lineDraw a.model.interpretation lineWidth lineCapacity)
          (fun before => (ByteArray →ₒ Seed lineWidth lineCapacity).randomOracle
            ⟨(addressCell root input before).toArray⟩)
          (hearingOfBy a.model.interpretation (chunkReader a.model.interpretation profile)
            hearing) [] heard).run lineCache >>=
          fun answer =>
            match answer.1 with
            | none => pure false
            | some read =>
              (accepts <$> Execution.run a.model.services (decision read.2 >>= rest)).run'
                (a.state answer.2 hashCache) := by
  refine (lineProcess_accepts a.model (hash_admitted lineFound)
    (fun cache => a.state cache hashCache) profile root input hearing decision rest _
    (fun before cache => lineCell_answers a valid lineFound lineServed _ root input before cache
      hashCache)
    only proof lineCache).trans ?_
  cases chunkFrames.parse proof with
  | none => rfl
  | some heard =>
    refine bind_congr fun answer => ?_
    rcases answer with ⟨_ | read, after⟩ <;> rfl

end

end QuodLibrary.Provider
