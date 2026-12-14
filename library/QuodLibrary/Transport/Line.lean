module

public import QuodLibrary.Transport.Datum
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Bridge.Line
public import Demonstrandum.Bridge.Transport

/-!
# The goal of a verifier deployed over the line

A scheme whose verifier is the wrapper of the line around a program that hears and draws and
a decision (`lineEntry`) meets its goal of soundness where its author has a round-by-round
record of soundness of the two programs heard over universal values (`goal_of_line`). The
record, the bound on the blocks and that the hearing never ends without a result are all
stated over universal values, with nothing about chunks, a hash or a seed. Two hypotheses
are about bytes: that the claim is written injectively, which formats that read back what
they write give at every type of data (`Demonstrandum.writeValue_injective`), and the bias
of a slot of the seed against a uniform coin, which is owed for a vocabulary with no
primitive coin type (`Demonstrandum.slotCoin_within`) and not stated for one with.

The steps are these. The record over values is a record over chunks, since the program heard
over chunks is the program over values read node by node. The run of the wrapper against the
random function of the hash is the acceptance of the line of that interaction over chunks,
with the coins of a block drawn from the slots of one seed (`lineEntry_reads`). The line is
written injectively, by frames. The bound of a goal from one equation of the verifier's run
then gives the goal. An end of the hearing over chunks is an end of the hearing over values,
so the hearing over chunks never ends without a result either.

SKELETON: the composition is real and rests on two bodies that are owed: the equation of the
wrapper's run, here, and the bias of a block of slots, in the theory of slots. Owed and not
stated: the same for completeness, which needs the package of the sender; a tag or a context
in the line; and a format of proofs other than chunks by length.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {width capacity : Nat}

/-- The table of the line: a library with the hash of the line as its one random function,
asked at the bytes of a line. -/
def lineTable (library : Library v) (sampling : Sampling library.interpretation)
    (name charge : Key)
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity)) :
    OracleTable v ByteArray (Seed width capacity) :=
  ⟨library, sampling, name, charge, [port width capacity], linePort library.interpretation found⟩

end

public section

variable {v : Vocabulary} {width capacity : Nat}

set_option warn.sorry false in
/-- The run of the wrapper of the line is the acceptance of the line: on a tag, a claim and
the bytes of a proof, against a random function of the hash, the verifier in code does not
reject exactly as the line of the two programs heard over chunks accepts, with the coins of a
block drawn from the slots of the seed at the line of the chunks heard before the block. The
two are equal as computations, from every state of the random function.

The hearing program never ends without a result: where it stops with bytes of the proof
left, the code stops, which is no rejection, and the reader of the line rejects. The decision
asks nothing.

HOLE(line.run): a simulation of the package of the line by the reader of frames, one node of
the hearing program at a time, behind the guard; then the decision on both sides. -/
theorem lineEntry_reads (a : OracleTable v ByteArray (Seed width capacity))
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier width capacity ∈ a.library.units)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)] (ratio : ENNReal)
    (within : ∀ {Message Transcript : Type}
      (hearing : Hearing Message (CoinTypeOf v) (CoinOf a.model.interpretation) Transcript),
      hearing.atCoin = true →
        DrawWithin (slotDraw (Fin width → Fin 256) capacity
          (slotCoin a.model.interpretation width)) ratio hearing)
    (identity : ByteArray) (profile : Nat) (hearing decision : Resolved) (naturals : List Nat)
    (claimType transcriptType outputType : Ty) (claim : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (checked : (lineEntry identity profile width capacity hearing decision naturals.length
      [claimType, transcriptType, outputType] []).checked v = true)
    (settled : ∀ stated path,
      ((chunkInteraction a.model.interpretation profile hearing decision naturals claim).hearing
        stated).advance path ≠ some (.done none))
    (decides : ∀ stated transcript,
      ∃ outcome : Except Ending (Val a.model.interpretation.carrier),
        meaning a.model.interpretation decision naturals
          [encode a.model.interpretation.carrier claim stated, transcript] = orEnd outcome)
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache) :
    (notRejected <$> a.model.runs
        (lineEntry identity profile width capacity hearing decision naturals.length
          [claimType, transcriptType, outputType] []) naturals
        (encodeAll a.model.interpretation.carrier _ given)).run' (a.state cache) =
      lineAccepts
        (chunkInteraction a.model.interpretation profile hearing decision naturals claim)
        ⟨Seed width capacity,
          slotDraw (Fin width → Fin 256) capacity (slotCoin a.model.interpretation width),
          ratio, within⟩
        (chunkLine a.model.interpretation identity profile claim)
        (Demonstrandum.chunkRead a.model.interpretation claim given) cache := sorry

/-- The goal of soundness of a scheme whose verifier is the wrapper of the line, from a
round-by-round record of its two programs heard over universal values.

The error of the goal is at least the charge of the hash and the blocks of the hearing, times
the bias of a slot to the power of the capacity, times the largest error of a block. -/
theorem goal_of_line (a : OracleTable v ByteArray (Seed width capacity))
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier width capacity ∈ a.library.units)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (ratio : ENNReal) (one : 1 ≤ ratio)
    (each : SlotWithin (Fin width → Fin 256) (slotCoin a.model.interpretation width) ratio)
    (scheme : Scheme Resolved) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    {claim witness : GroundTy}
    (inputs : soundnessInputs scheme scheme.goals[position] = some ⟨claim, .bytes, witness⟩)
    (identity : ByteArray) (profile : Nat) (hearing decision : Resolved)
    (claimType transcriptType outputType : Ty)
    (wrapped : scheme.verify = lineEntry identity profile width capacity hearing decision
      scheme.naturals.length [claimType, transcriptType, outputType] [])
    (typed : claim = claimType.eval scheme.naturals [] [])
    (checked : scheme.verify.checked v = true)
    (written : Function.Injective (writeValue a.model.interpretation.formats profile claim))
    (settled : ∀ stated path,
      ((valueInteraction a.model.interpretation hearing decision scheme.naturals
        claim).hearing stated).advance path ≠ some (.done none))
    (decides : ∀ stated transcript,
      ∃ outcome : Except Ending (Val a.model.interpretation.carrier),
        meaning a.model.interpretation decision scheme.naturals
          [encode a.model.interpretation.carrier claim stated, transcript] = orEnd outcome)
    (valid : El a.model.interpretation.carrier claim → Prop)
    {error : El a.model.interpretation.carrier claim →
      Path (Val a.model.interpretation.carrier) (CoinTypeOf v)
        (CoinOf a.model.interpretation) → ENNReal}
    (sound : RoundByRound
      (valueInteraction a.model.interpretation hearing decision scheme.naturals claim)
      (fun stated (_ : Unit) => valid stated) (fun _ (_ : Unit) => True)
      (Backward.unit _ _ _ _) error)
    (blocks : Nat)
    (atMost : ∀ stated,
      ((valueInteraction a.model.interpretation hearing decision scheme.naturals claim).hearing
        stated).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ stated path, error stated path ≤ largest)
    (related : ∀ stated, valid stated ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation scheme.goals[position].relation scheme.naturals
          [encode a.model.interpretation.carrier claim stated,
            encode a.model.interpretation.carrier witness witnessed])
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound ∧
        ((budget a.charge + blocks : Nat) : ENNReal) * (ratio ^ capacity * largest) ≤ bound) :
    GoalStatement a.model scheme position := by
  classical
  have reads := fun stated => hearingOfBy_reads a.model.interpretation
    (chunkReader a.model.interpretation profile)
    (meaning a.model.interpretation hearing scheme.naturals
      [encode a.model.interpretation.carrier claim stated])
  refine a.goal_of_reads
    (Drawing.slots (Fin width → Fin 256) capacity (slotCoin a.model.interpretation width) ratio
      one each)
    installed scheme position property alone inputs
    (chunkInteraction a.model.interpretation profile hearing decision scheme.naturals claim)
    valid
    (RoundByRound.ofReads (first := valueInteraction a.model.interpretation hearing decision
      scheme.naturals claim)
      (second := chunkInteraction a.model.interpretation profile hearing decision
        scheme.naturals claim) reads (fun _ _ _ accepted => accepted) sound)
    blocks (fun stated => (reads stated).blocksAtMost (atMost stated))
    largest (readingError_le reads below)
    (chunkLine a.model.interpretation identity profile claim)
    (chunkLine_injective a.model.interpretation identity profile claim written)
    (Demonstrandum.chunkRead a.model.interpretation claim) (fun given => related given.2.1) ?_ stated
  intro given cache
  rw [wrapped]
  exact lineEntry_reads a found line installed supplied (ratio ^ capacity)
    (Drawing.slots (Fin width → Fin 256) capacity (slotCoin a.model.interpretation width) ratio
      one each).within
    identity profile hearing decision scheme.naturals claimType transcriptType outputType claim
    typed (wrapped ▸ checked)
    (chunkInteraction_settled a.model.interpretation profile hearing decision scheme.naturals
      claim settled) decides given cache

end

end QuodLibrary.Transport
