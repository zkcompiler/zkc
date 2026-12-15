module

public import QuodLibrary.Transport.Datum
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Bridge.Deployed
public import Demonstrandum.Bridge.Transport
public import QuodLibrary.Transport.Law
import Demonstrandum.Bridge.RandomOracle
import Demonstrandum.Bridge.Restrict

/-!
# The goal of a verifier deployed over the line

A scheme deployed over the line (`lineDeployment`, data that the reader of the line's unit
`lineReader` reads), at an assembly whose units supply that reader (the table of the line,
`lineTable`, whose registry of deployments is `lineDeployments`), and whose generated verifier
is then the wrapper of the line around the program that hears and draws and the decision of
its claim's stage (`lineEntry`), meets its goal of soundness where its author has a
round-by-round record of soundness of the two programs heard over universal values
(`goal_of_line`). Admission at that registry compares what the claim's hearer needs, read off
its demand of coins, with the profile: its widest block within the capacity of the seed, and
each coin type that it draws within the bytes of a slot (`lineSupports`); the line supports no
primitive coin type. The record and the bound on the blocks are stated over universal values,
that the hearing program ends with a verdict on every path is stated of the program, and the
decision asks nothing: projection gives checked code, which the restriction keeps the meaning
and the signature of, so a decision with an empty interface ends with a value or an exit
(`Demonstrandum.Effects.orEnd_of_only`); nothing is stated about chunks, a hash or a seed. Two
hypotheses are about bytes: that the claim is written injectively, which formats that read back
what they write give at every type of data (`Demonstrandum.writeValue_injective`), and the bias
of a slot of the seed against a uniform coin, which is owed for a vocabulary with no primitive
coin type (`Demonstrandum.slotCoin_within`).

The claim of the line is the tag with the claim, and the record is carried to it through the
second projection (`Demonstrandum.RoundByRound.comap`). The line is written injectively: the
cell of a block is the frame of the root, the frame of the input of the tag, the naturals of the
instance and the claim's bytes, and the frames of the chunks heard
(`Demonstrandum.taggedLine`).

The steps are these. What an installation of the unit in the library's own table gives is one
structure (`LineTable`), proved once (`lineTable_installs`). The record over values is a record
over chunks, since the program heard over chunks is the program over values read node by node.
The run of the wrapper against the random function of the hash is the acceptance of the line of
that interaction over chunks, with the coins of a block drawn from the slots of one seed
(`lineEntry_reads`): it follows from the wrapper's equation, the fusion of the reader with the
stream of the hearing, and the world's answer to a cell. The goal then follows from that one
equation of the verifier's run by the deployed route at the trivial provider
(`Demonstrandum.OracleTable.goal_of_reads`): the line is the instance of the theory's route at
the provider of no oracle message, not a route beside it.

SKELETON: the composition is real and rests on bodies that are owed: the bias of a block of
slots, in the theory of slots; the entry of the game of soundness at a table of one service
into the non-interactive game at the trivial provider; and the transfer of the trivial
provider. Owed and not stated: the same for completeness, which needs the package of the
sender; a decoder of a primitive coin type at a width that the deployment's format names, with
the bias of a slot stated for it, without which the line refuses a primitive coin type; and a
format of proofs other than chunks by length.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {width capacity : Nat}

/-- The deployment over the line at a purpose and a profile, as data: the coins of a block are
drawn from the slots of a seed of `capacity` slots of `width` bytes, frames are written in the
format of `profile`, and no kind of oracle message is given a provider. -/
def lineDeployment (purpose : List UInt8) (profile width capacity : Nat) :
    Deployment :=
  { coins := .line purpose ⟨profile, width, capacity⟩ }

mutual

/-- The bytes of one slot that the line's reader of coins (`Demonstrandum.slotCoin`) takes for
a coin of a type, where the type fixes them: a byte for a Boolean, the bytes of the bits below
a positive bound, the sum over a sequence or a tuple. None where the reader reads no coin of
the type (a natural, bytes, a variant, a handle and a bound of zero), and at a primitive coin
type, which the reader reads by its format: the model fixes the format, and the deployment
names no width of it, so the line does not support it. -/
def slotBytes : GroundTy → Option Nat
  | .bool => some 1
  | .bounded bound => if bound = 0 then none else some ((bitLength (bound - 1) + 7) / 8)
  | .sequence length item =>
    (List.finRange length).foldr
      (fun position total => do pure ((← slotBytes (item position)) + (← total))) (some 0)
  | .tuple items => slotBytesAll items
  | .nat | .bytes | .primitive _ | .variant _ | .handle _ _ _ => none
termination_by structural type => type

/-- The bytes of one slot that the line's reader takes for a tuple of coins, one after another. -/
def slotBytesAll : List GroundTy → Option Nat
  | [] => some 0
  | type :: rest => do pure ((← slotBytes type) + (← slotBytesAll rest))
termination_by structural types => types

end

/-- The coin types that the line supports at a width of slot: those of which the reader takes
at most the bytes of one slot. -/
def lineSupports (width : Nat) (type : GroundTy) : Bool :=
  (slotBytes type).any (· ≤ width)

/-- **The reader of the line's unit.** It reads a deployment over the line with no provider into
the wrapper of the line around the hearer and the decision of a stage with no context, at the
stage's naturals and its types of claim, transcript and output, the decision asking nothing
besides; it has no sender for it (the package of the sender is owed); and its decoder draws the
coin types that the line supports at the width of its slots (`lineSupports`). -/
def lineReader : DeploymentReader where
  reads := fun deployment =>
    match deployment with
    | ⟨.line .., []⟩ => true
    | _ => false
  verifier := fun deployment context signature hearing decision =>
    match deployment with
    | ⟨.line purpose ⟨profile, width, capacity⟩, []⟩ =>
      if context.isEmpty then
        some (lineEntry purpose profile width capacity hearing decision signature.naturals
          [signature.claim, signature.transcript, signature.output] [])
      else none
    | _ => none
  prover := fun _ _ _ _ => none
  decodes := fun deployment type =>
    match deployment with
    | ⟨.line _ ⟨_, width, _⟩, []⟩ => lineSupports width type
    | _ => false

/-- The registry of deployments of an assembly whose units supply the reader of the line: the
statement layer's readers and the line's. -/
def lineDeployments : Deployments := .ofReaders [lineReader]

/-- The table of the line: a library with the hash of the line as its one random function,
asked at the bytes of a line, whose units supply the reader of the line. -/
def lineTable (library : Library v) (sampling : Sampling library.interpretation)
    (name charge : Key)
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity)) :
    OracleTable v ByteArray (Seed width capacity) :=
  ⟨library, sampling, name, charge, [port width capacity], linePort library.interpretation found,
    [lineReader]⟩

end

public section

variable {v : Vocabulary} {width capacity : Nat}

/-- What an installation of the unit in the library's own table gives: the installation of
the package, the validity of the library, the world's answer to a cell of the line as the
random function at the cell's bytes, with the state of the world the state of the cache, and
the guard on the bytes of a proof as the parse of its frames. -/
structure LineTable (a : OracleTable v ByteArray (Seed width capacity)) : Prop where
  installation : LineInstallation a.model.interpretation width capacity
  valid : a.assembly.valid = true
  answers : ∀ (root input : List UInt8) (before : List (List UInt8))
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache),
    (Execution.run a.model.services
        (lineCell a.model.interpretation installation.admitted root input before)).run
        (a.state cache) =
      (fun answer => (Except.ok answer.1, a.state answer.2)) <$>
        ((ByteArray →ₒ Seed width capacity).randomOracle
          ⟨(addressCell root input before).toArray⟩).run cache
  guard : ∀ bytes, isChunked bytes = (chunkFrames.parse bytes).isSome

/-- The guard of a proof is the parse of its frames. -/
theorem isChunked_eq (bytes : List UInt8) :
    isChunked bytes = (chunkFrames.parse bytes).isSome := by
  unfold isChunked Frames.parse
  generalize bytes.length = fuel
  induction fuel generalizing bytes with
  | zero => cases bytes <;> rfl
  | succ fuel ih =>
    cases bytes with
    | nil => rfl
    | cons byte rest =>
      simp only [chunkedWithin, Frames.parseWith]
      have same : nextChunk (byte :: rest) = chunkFrames.next (byte :: rest) := rfl
      rw [same]
      cases chunkFrames.next (byte :: rest) with
      | none => rfl
      | some read => simp [ih]

/-- The world of an oracle table answers the hash at a line as the random function at the
line's bytes, where the hash is one of the table's ports and the port reads the line off the
operation: the hash reaches the port of the table's one service, whose answer is the random
function at the bytes that the port reads, cast to the seed and back. -/
private theorem hash_answer (a : OracleTable v ByteArray (Seed width capacity))
    (installed : a.assembly.valid = true)
    (admitted : admits v (hash width capacity) [] [] = true) (line : List UInt8)
    (paid : within (a.ports.map (·.operation)) (hashAt a.model.interpretation admitted line) = true)
    (projected : (a.port.project ⟨hashAt a.model.interpretation admitted line, paid⟩).val =
      ⟨line.toArray⟩)
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache) :
    (Execution.run a.model.services
        ((fun reply =>
            cast (seed_values a.model.interpretation.carrier width capacity [] []).symm reply) <$>
          perform (hashAt a.model.interpretation admitted line))).run (a.state cache) =
      (fun answer => (Except.ok answer.1, a.state answer.2)) <$>
        ((ByteArray →ₒ Seed width capacity).randomOracle ⟨line.toArray⟩).run cache := by
  let ref : Ideal.Reference a.service.install a.model.ideals := .here []
  have provided :
      within a.model.serviceKeys (hashAt a.model.interpretation admitted line) = true := by
    have deep := ref.provided _ paid
    simp only [within, Model.serviceKeys, List.contains_append, Bool.or_eq_true] at deep ⊢
    exact Or.inr (Or.inr (Or.inr deep))
  have ordinary : within (storeKeys v) (hashAt a.model.interpretation admitted line) = false := by
    refine Bool.eq_false_iff.mpr fun hit => ?_
    simp only [within, storeKeys, hashAt, List.contains_iff_mem, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hit
    obtain ⟨kind, -, same | same⟩ := hit <;> cases same
  change (Execution.run a.model.services (perform (hashAt a.model.interpretation admitted line) >>=
      fun reply => pure (cast (seed_values a.model.interpretation.carrier width capacity [] []).symm
        reply))).run (a.state cache) = _
  rw [Execution.run_service_bind _ _ ordinary provided]
  simp only [Execution.run_pure]
  erw [StateT.run_bind, Assembly.service_step installed ref _ provided paid [] []
    (a.service.install.single cache), a.port.answer ⟨_, paid⟩ cache]
  simp only [map_eq_bind_pure_comp]
  erw [projected, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
  congr 1
  funext result
  erw [Function.comp_apply, pure_bind, Function.comp_apply, pure_bind, StateT.run_pure,
    cast_cast, cast_eq]
  rfl

/-- The world of the library's table answers the hash at the cell of a line as the random
function at the cell's bytes, from the state of a cache, with the state of the world the state
of the cache that the random function leaves. -/
theorem lineTable_answers (a : OracleTable v ByteArray (Seed width capacity))
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (admitted : admits v (hash width capacity) [] [] = true) (root input : List UInt8)
    (before : List (List UInt8)) (cache : (ByteArray →ₒ Seed width capacity).QueryCache) :
    (Execution.run a.model.services (lineCell a.model.interpretation admitted root input before)).run
        (a.state cache) =
      (fun answer => (Except.ok answer.1, a.state answer.2)) <$>
        ((ByteArray →ₒ Seed width capacity).randomOracle
          ⟨(addressCell root input before).toArray⟩).run cache := by
  obtain ⟨library, sampling, name, charge, ports, answering⟩ := a
  dsimp only [lineTable] at line
  cases line
  exact hash_answer _ installed admitted _ (by simp [within, hashAt, port]) rfl cache

/-- The library of a valid assembly holds the vocabulary of each of its units. -/
theorem holds_of_supplied (a : OracleTable v ByteArray (Seed width capacity))
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier width capacity ∈ a.library.units) :
    v.holds (vocabulary width capacity) = true := by
  have valid := installed
  simp only [OracleTable.assembly, Assembly.valid, Bool.and_eq_true] at valid
  have owned := valid.1.1
  simp only [Ownership.valid, Bool.and_eq_true, List.all_eq_true] at owned
  have fits := owned.1.1.1.1.2 (entry a.library.carrier width capacity).declarations
    (List.mem_map_of_mem supplied)
  simp only [Ownership.fits, Bool.and_eq_true] at fits
  simpa [entry, declarations] using fits.1.1.1.1.2

/-- The hash is admitted at no static value where the vocabulary declares it. -/
theorem hash_admitted
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity)) :
    admits v (hash width capacity) [] [] = true := by
  simp only [admits, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨found, rfl⟩, rfl⟩, ?_⟩
  simp only [hash, seed, seedOf, slotType, Statics.ground, Ty.eval, GroundTy.hasValue,
    everyPosition_eq_true]
  intro _ _
  rw [Size.eval_literal]
  exact decide_eq_true (by norm_num)

/-- The functions of the unit in a valid library have their meanings. -/
theorem lineFunctions_of_supplied (library : Library v)
    (valid : Ownership.valid v library.declarations = true)
    (supplied : entry library.carrier width capacity ∈ library.units) :
    LineFunctions library.interpretation width capacity where
  same left right := by
    exact (library.apply_of_valid valid supplied (key := same.key) (found := ⟨same,
      (entry library.carrier width capacity).functions.1⟩) rfl (by decide) _ _).trans rfl
  concat left right := by
    exact (library.apply_of_valid valid supplied (key := concat.key) (found := ⟨concat,
      (entry library.carrier width capacity).functions.2.2.1⟩) rfl (by decide) _ _).trans rfl
  chunked bytes := by
    exact (library.apply_of_valid valid supplied (key := chunked.key) (found := ⟨chunked,
      (entry library.carrier width capacity).functions.2.2.2.1⟩) rfl (by decide) _ _).trans rfl
  slot seed index := by
    refine (library.apply_of_valid valid supplied (key := slot.key) (found := ⟨slot,
      (entry library.carrier width capacity).functions.2.1⟩) rfl (by decide) _ _).trans ?_
    unfold FunctionMeaning.call
    split
    · rename_i fits
      have decoded : decodeAll library.carrier
          (Ty.evalAll ((Statics.declared ⟨[width, capacity], []⟩ slot.statics fits).values.naturals)
            ((Statics.declared ⟨[width, capacity], []⟩ slot.statics fits).values.families) []
            slot.parameters) [encode library.carrier _ seed, .nat index] = some (seed, index, ()) :=
        decodeAll_encodeAll library.carrier
          [(seedOf (.parameter 0) (.parameter 1)).eval [width, capacity] [] [], .nat]
          (seed, index, ())
      dsimp only
      erw [decoded]
      simp only [inScope, Except.bind]
      unfold FunctionMeaning.finish
      simp only [entry, FunctionMeaning.total, inDomain, Except.map]
      split <;> rename_i found <;> erw [found] <;> rfl
    · rename_i apart
      exact absurd rfl apart

/-- The installation of the unit in the library's own table. -/
theorem lineTable_installs (a : OracleTable v ByteArray (Seed width capacity))
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier width capacity ∈ a.library.units) : LineTable a := by
  have valid := installed
  simp only [OracleTable.assembly, Assembly.valid, Bool.and_eq_true] at valid
  exact ⟨⟨holds_of_supplied a installed supplied, hash_admitted found,
      lineFunctions_of_supplied a.library valid.1.1 supplied⟩, installed,
    fun root input before cache =>
      lineTable_answers a found line installed (hash_admitted found) root input before cache,
    isChunked_eq⟩

/-- No rejection of a process that is an outcome is that it is not the rejection. -/
theorem notRejected_iff {I : Interpretation v} {α : Type} (outcome : Except Ending α) :
    notRejected outcome = true ↔ (orEnd outcome : Process I α) ≠ exit .reject := by
  have exitAt_exit : ∀ which : Ending, exitAt (exit which : Process I α) = some which := by
    intro which; rfl
  cases outcome with
  | ok value =>
    simp only [notRejected, verdict, bne_iff_ne, ne_eq]
    refine ⟨fun _ same => ?_, fun _ => by simp⟩
    have stands := congrArg exitAt same
    have standsNot : exitAt (orEnd (I := I) (Except.ok value)) = none := rfl
    rw [exitAt_exit, standsNot] at stands
    cases stands
  | error which =>
    constructor
    · intro kept same
      have stands := congrArg exitAt same
      simp only [orEnd, exitAt_exit, Option.some.injEq] at stands
      subst stands
      simp [notRejected, verdict] at kept
    · intro apart
      cases which with
      | reject => exact absurd rfl apart
      | stop => rfl
      | fault => rfl

/-- The run of the wrapper of the line is the acceptance of the line: on a tag, a claim and
the bytes of a proof, against the random function of the hash, the verifier in code does not
reject exactly as the line of the two programs heard over chunks accepts the tag with the claim,
with the coins of a block drawn from the slots of the seed at the cell of the root, the input
and the chunks heard before the block. The two are equal as computations, from every state of
the random function.

It follows from the wrapper's equation (`lineInstance_world`), the fusion of the reader with
the stream of the hearing (`Demonstrandum.reader_stream`), the stream on frames as the replay
(`stream_write`), and the world's answer to a cell (`LineTable.answers`). The hearing program
asks only `receive` and `coin`, and ends with a verdict on every path: where it stopped, the code
would stop, which is no rejection, and the strict hearing of the line rejects; this is where the
strict reading needs it. The decision asks nothing. -/
theorem lineEntry_reads (a : OracleTable v ByteArray (Seed width capacity))
    (table : LineTable a) [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (ratio : ENNReal)
    (within : ∀ {Message Transcript : Type}
      (hearing : Hearing Message (CoinTypeOf v) (CoinOf a.model.interpretation) Transcript),
      hearing.atCoin = true →
        DrawWithin (lineDraw a.model.interpretation width capacity) ratio hearing)
    (purpose : List UInt8) (profile : Nat)
    (hearing decision : Resolved) (naturals : List Nat)
    (claimType transcriptType outputType : Ty) (claim : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (only : ∀ stated, Effects.Only [Core.coin.key, Core.receive.key]
      (meaning a.model.interpretation hearing naturals
        [encode a.model.interpretation.carrier claim stated]))
    (total : ∀ stated, EndsByVerdict
      (meaning a.model.interpretation hearing naturals
        [encode a.model.interpretation.carrier claim stated]))
    (decides : ∀ stated transcript,
      ∃ outcome : Except Ending (Val a.model.interpretation.carrier),
        meaning a.model.interpretation decision naturals
          [encode a.model.interpretation.carrier claim stated, transcript] = orEnd outcome)
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache) :
    (notRejected <$> a.model.runs
        (lineEntry purpose profile width capacity hearing decision naturals.length
          [claimType, transcriptType, outputType] []) naturals
        (encodeAll a.model.interpretation.carrier _ given)).run' (a.state cache) =
      lineAccepts
        ((chunkInteraction a.model.interpretation profile hearing decision naturals
          claim).comap Prod.snd)
        ⟨Seed width capacity, lineDraw a.model.interpretation width capacity, ratio, within⟩
        (taggedLine a.model.interpretation
          (lineRoot purpose profile width capacity hearing decision naturals.length
            [claimType, transcriptType, outputType] [])
          profile naturals claim)
        (taggedRead a.model.interpretation claim given) cache := by
  classical
  have process := lineInstance_world a.model table.installation
    (lineRoot purpose profile width capacity hearing decision naturals.length
      [claimType, transcriptType, outputType] [])
    profile hearing decision naturals claimType transcriptType outputType [] claim typed given
  rw [show lineEntry purpose profile width capacity hearing decision naturals.length
      [claimType, transcriptType, outputType] [] = lineInstance (lineRoot purpose profile
        width capacity hearing decision naturals.length [claimType, transcriptType, outputType] [])
        profile width capacity hearing decision naturals.length
        [claimType, transcriptType, outputType] [] from rfl, process,
    lineProcess_stream profile _ _ _ _ _ (only given.2.1) (total given.2.1), table.guard]
  simp only [lineAccepts, taggedRead]
  cases parsed : chunkFrames.parse given.2.2.1.data.toList with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Execution.run_exit]
    rfl
  | some heard =>
    simp only [Option.isSome_some, ite_true]
    rw [← chunkFrames.write_of_parse parsed,
      (stream_write chunkFrames (lineDraw a.model.interpretation width capacity)
        (lineCell a.model.interpretation table.installation.admitted _ _) _).1 [] heard,
      Execution.run_bind]
    have replayed := run_replay (a.state)
      (lineCell a.model.interpretation table.installation.admitted
        (lineRoot purpose profile width capacity hearing decision naturals.length
          [claimType, transcriptType, outputType] []).data.toList
        (lineInput a.model.interpretation profile naturals claim given.1 given.2.1))
      (fun before => (ByteArray →ₒ Seed width capacity).randomOracle
        ⟨(addressCell (lineRoot purpose profile width capacity hearing decision
          naturals.length [claimType, transcriptType, outputType] []).data.toList
          (lineInput a.model.interpretation profile naturals claim given.1 given.2.1)
          before).toArray⟩)
      (fun before state => table.answers _ _ before state)
      (lineDraw a.model.interpretation width capacity)
      (hearingOfBy a.model.interpretation (chunkReader a.model.interpretation profile)
        (meaning a.model.interpretation hearing naturals
          [encode a.model.interpretation.carrier claim given.2.1])) [] heard cache
    erw [StateT.run'_eq, StateT.run_map, StateT.run_bind, replayed, bind_map_left]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr (m := ProbComp) fun answer => ?_
    rcases answer with ⟨_ | ⟨path, transcript⟩, state⟩
    · simp only [streamEnd, exit_bind, Execution.run_exit, Function.comp_apply]
      rfl
    · obtain ⟨outcome, decided⟩ := decides given.2.1 transcript
      have runs : Execution.run a.model.services
          (orEnd outcome : Process a.model.interpretation _) = pure outcome := by
        cases outcome <;> simp [orEnd]
      simp only [streamEnd, pure_bind, decided, runs, Function.comp_apply, Interaction.comap,
        chunkInteraction]
      exact congrArg (pure : Bool → ProbComp Bool)
        (Bool.eq_iff_iff.mpr ((notRejected_iff outcome).trans decide_eq_true_iff.symm))

/-- The goal of soundness of a scheme deployed over the line, from a round-by-round record of
the two programs that projection gives of its claim's stage, heard over universal values, where
the decision asks nothing.

The record is of the claim; the line's claim is the tag with the claim, and the record is
carried to it through the second projection. The error of the goal is at least the charge of
the hash and the blocks of the hearing, times the bias of a slot to the power of the capacity,
times the largest error of a block. -/
theorem goal_of_line (a : OracleTable v ByteArray (Seed width capacity))
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier width capacity ∈ a.library.units)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (ratio : ENNReal) (one : 1 ≤ ratio)
    (each : SlotWithin (Fin width → Fin 256) (slotCoin a.model.interpretation width) ratio)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    (purpose : List UInt8) (profile : Nat)
    (deployed : scheme.deployment = lineDeployment purpose profile width capacity)
    (bare : scheme.setupStage = none)
    {stage : ResolvedDescription} (last : scheme.claimStage = some stage)
    (counted : stage.source.signature.naturals = scheme.naturals.length)
    {hearing decision : Resolved} (heard : scheme.hearer v = some hearing)
    (decided : scheme.decision v = some decision)
    {claim witness : GroundTy}
    (inputs : scheme.inputs v a.assembly.deployments = some ⟨claim, .bytes, witness⟩)
    (typed : claim = stage.source.signature.claim.eval scheme.naturals [] [])
    (written : Function.Injective (writeValue a.model.interpretation.formats profile claim))
    (only : ∀ stated, Effects.Only [Core.coin.key, Core.receive.key]
      (meaning a.model.interpretation hearing scheme.naturals
        [encode a.model.interpretation.carrier claim stated]))
    (total : ∀ stated, EndsByVerdict
      (meaning a.model.interpretation hearing scheme.naturals
        [encode a.model.interpretation.carrier claim stated]))
    (quiet : decision.signature.interface.keys = [])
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
        relates a.model.interpretation scheme.relation scheme.naturals
          [encode a.model.interpretation.carrier claim stated,
            encode a.model.interpretation.carrier witness witnessed])
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound ∧
        ((budget a.charge + blocks : Nat) : ENNReal) * (ratio ^ capacity * largest) ≤ bound) :
    GoalStatement a.assembly.deployments a.model scheme position := by
  classical
  have registry : a.assembly.deployments = lineDeployments :=
    congrArg (fun table => table.assembly.deployments) line
  have read : lineDeployments.reader? scheme.deployment = some lineReader := by
    rw [lineDeployments, Deployments.reader?_ofReaders _ _
      (by simp [deployed, lineDeployment, Deployment.direct])
      (by simp [deployed, lineDeployment, Deployment.channel])]
    simp [deployed, lineDeployment, lineReader]
  have generated : scheme.verifier v a.assembly.deployments =
      some (lineEntry purpose profile width capacity hearing decision scheme.naturals.length
      [stage.source.signature.claim, stage.source.signature.transcript,
        stage.source.signature.output] []) := by
    rw [registry]
    unfold CheckedScheme.verifier Deployments.verifier
    rw [read]
    simp [last, heard, decided, deployed, CheckedScheme.context, bare, lineReader, lineDeployment,
      counted]
  obtain ⟨projected, projects, restricted⟩ :
      ∃ projected, stage.program? v .decide = some projected ∧ decision = projected.restrict :=
    ResolvedDescription.roleProgram_spec.mp (by simpa [CheckedScheme.decision, last] using decided)
  have checked := (ResolvedDescription.program_spec.mp projects).2
  have decides : ∀ stated transcript, ∃ outcome : Except Ending (Val a.model.interpretation.carrier),
      meaning a.model.interpretation decision scheme.naturals
        [encode a.model.interpretation.carrier claim stated, transcript] = orEnd outcome := by
    intro stated transcript
    rw [restricted, meaning_restrict a.model.interpretation checked]
    exact Effects.orEnd_of_only (by
      have bound := Effects.of_checked a.model.interpretation false projected checked
        scheme.naturals [encode a.model.interpretation.carrier claim stated, transcript]
      rwa [← Resolved.signature_restrict projected, ← restricted, quiet] at bound)
  have reads := fun stated => hearingOfBy_reads a.model.interpretation
    (chunkReader a.model.interpretation profile)
    (meaning a.model.interpretation hearing scheme.naturals
      [encode a.model.interpretation.carrier claim stated])
  have record := RoundByRound.ofReads (first := valueInteraction a.model.interpretation hearing
      decision scheme.naturals claim)
    (second := chunkInteraction a.model.interpretation profile hearing decision
      scheme.naturals claim) reads (fun _ _ _ accepted => accepted) sound
  refine a.goal_of_reads
    (Drawing.slots (Fin width → Fin 256) capacity (slotCoin a.model.interpretation width) ratio
      one each)
    installed scheme position property alone unconstructed generated bare inputs
    ((chunkInteraction a.model.interpretation profile hearing decision scheme.naturals
      claim).comap Prod.snd)
    (fun tagged => valid tagged.2) (record.comap Prod.snd)
    blocks (fun tagged => (reads tagged.2).blocksAtMost (atMost tagged.2))
    largest (fun tagged path => readingError_le reads below tagged.2 path)
    (taggedLine a.model.interpretation
      (lineRoot purpose profile width capacity hearing decision scheme.naturals.length
        [stage.source.signature.claim, stage.source.signature.transcript,
          stage.source.signature.output] []) profile scheme.naturals claim)
    (taggedLine_injective a.model.interpretation _ profile scheme.naturals claim written)
    (taggedRead a.model.interpretation claim) (fun given => related given.2.1) ?_ stated
  intro given cache
  exact lineEntry_reads a (lineTable_installs a found line installed supplied) (ratio ^ capacity)
    (Drawing.slots (Fin width → Fin 256) capacity (slotCoin a.model.interpretation width) ratio
      one each).within
    purpose profile hearing decision scheme.naturals stage.source.signature.claim
    stage.source.signature.transcript stage.source.signature.output
    claim typed only total decides given cache

end

end QuodLibrary.Transport
