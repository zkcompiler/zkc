module

public import QuodLibrary.Transport.Datum
public import QuodLibrary.Transport.Generated
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Bridge.Goal.Deployed
public import Demonstrandum.Bridge.Line.Transport
public import QuodLibrary.Transport.Law
import Demonstrandum.Bridge.World.RandomOracle
import Demonstrandum.Semantics.Types.Size

/-!
# The goal of a verifier deployed over the line

A scheme deployed over the line (`lineDeployment`, data that the reader of the line's unit
`lineReader` reads, in `QuodLibrary.Transport.Wrapper`), at an assembly whose registry reads
it with that reader (the table of the line, `lineTable`, whose library has the unit that
supplies it), and whose generated verifier is then the wrapper of the line around the program
that hears and draws and the decision of its claim's stage (`lineEntry`), meets its goal of
soundness where its author has a
round-by-round record of soundness of the two programs heard over universal values
(`goal_of_line`). Admission at that registry compares what the claim's hearer needs, read off
its demand of coins, with the profile: its widest block within the capacity of the seed, and
each coin type that it draws one that a slot reduces to (`Demonstrandum.coinReduces`): a
Boolean, a natural below a bound and a primitive type whose values the library ranks, at a size
that divides the number of values of a slot or is at most the number of values of half of its
bits. The record and the bound on the blocks are
stated over universal values, nothing is asked of how the hearing program ends, since the run
is read at acceptance, and the decision asks nothing: projection gives checked code, which the
restriction keeps the meaning and the signature of, so a decision with an empty interface ends
with a value or an exit (`Demonstrandum.CheckedScheme.decision_ends`); nothing is stated about
chunks, a hash or a seed. One hypothesis is about bytes: that the claim is written injectively.
The bias of a slot of the seed against a uniform coin is
no hypothesis: it is the ratio of the slot's width at every coin type
(`Demonstrandum.slotCoin_within`, `Demonstrandum.slotDrawing`).

The claim of the line is the tag with the claim, and the record is carried to it through the
second projection (`Demonstrandum.RoundByRound.comap`). The line is written injectively: the
cell of a block is the frame of the root, the frame of the input of the tag, the naturals of the
instance and the claim's bytes, and the frames of the chunks heard
(`Demonstrandum.taggedLine`).

What the statement layer computes of a scheme deployed over the line at a table is one
structure of facts of data (`LineDeployed`), which a scheme fills once for all its goals: the
unit installed in the table, the deployment and its reader, no setup, the claim's stage, the
hearer and the decision that projection gives, the types of the stage and of the relation, and the
keys of the two interfaces. The generated verifier (`LineDeployed.verifier`), the calling
convention of the games (`LineDeployed.inputs`), that the hearer only hears and draws
(`LineDeployed.only`) and that the decision is how it ends (`LineDeployed.decides`) follow from it;
the premises about what the programs mean are stated beside it.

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

SKELETON: real. The goal of completeness is in `QuodLibrary.Transport.Complete`. Owed and not
stated: a coin of a sequence and of a tuple from the line, which the line refuses; and a format of
proofs other than chunks by length.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {width capacity : Nat}

/-- The table of the line: a library with the hash of the line as its one random function,
asked at the bytes of a line. Where the library has the unit, its registry of deployments holds
the reader of the line that the unit supplies. -/
def lineTable (library : Library v) (sampling : Sampling library.interpretation)
    (name charge : Key)
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity)) :
    OracleTable v ByteArray (Seed width capacity) :=
  ⟨library, sampling, name, charge, [port width capacity], linePort library.interpretation found⟩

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

/-- A valid library holds the vocabulary of the unit that it supplies, whatever deployments the
unit's record reads. -/
theorem holds_of_valid (library : Library v)
    (valid : Ownership.valid v library.declarations = true) (readers : List DeploymentReader)
    (supplied : { entry library.carrier width capacity with deploymentReaders := readers } ∈
      library.units) :
    v.holds (vocabulary width capacity) = true := by
  have owned := valid
  simp only [Ownership.valid, Bool.and_eq_true, List.all_eq_true] at owned
  have fits := owned.1.1.1.2 (entry library.carrier width capacity).declarations
    (List.mem_map.mpr ⟨_, supplied, rfl⟩)
  simp only [UnitData.fits, Bool.and_eq_true] at fits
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

/-- The functions of the unit in a valid library have their meanings, whatever deployments the
unit's record reads. -/
theorem lineFunctions_of_supplied (library : Library v)
    (valid : Ownership.valid v library.declarations = true) (readers : List DeploymentReader)
    (supplied : { entry library.carrier width capacity with deploymentReaders := readers } ∈
      library.units) :
    LineFunctions library.interpretation width capacity where
  chunked bytes := by
    exact (library.apply_of_valid valid supplied (key := chunked.key) (found := ⟨chunked,
      (entry library.carrier width capacity).functions.2.1⟩) rfl (by decide) _ _).trans rfl
  slot seed index := by
    refine (library.apply_of_valid valid supplied (key := slot.key) (found := ⟨slot,
      (entry library.carrier width capacity).functions.1⟩) rfl (by decide) _ _).trans ?_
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
      simp only [entry, functions, FunctionMeaning.total, inDomain, Except.map]
      split <;> rename_i found <;> erw [found] <;> rfl
    · rename_i apart
      exact absurd rfl apart

/-- **The installation at a library that supplies the unit with any readers of deployments**: a
valid library whose vocabulary declares the hash, with the unit's declarations and functions among
its units. -/
theorem LineInstallation.ofReaders (library : Library v)
    (valid : Ownership.valid v library.declarations = true)
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (readers : List DeploymentReader)
    (supplied : { entry library.carrier width capacity with deploymentReaders := readers } ∈
      library.units) :
    LineInstallation library.interpretation width capacity :=
  ⟨holds_of_valid library valid readers supplied, hash_admitted found,
    lineFunctions_of_supplied library valid readers supplied⟩

/-- **The installation at a library that supplies the unit**: a valid library whose vocabulary
declares the hash, with the unit among its units. -/
theorem LineInstallation.ofLibrary (library : Library v)
    (valid : Ownership.valid v library.declarations = true)
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (supplied : entry library.carrier width capacity ∈ library.units) :
    LineInstallation library.interpretation width capacity :=
  .ofReaders library valid found [lineReader width capacity] supplied

/-- The installation of the unit in the library's own table, whatever deployments the unit's
record reads. -/
theorem LineTable.ofReaders (a : OracleTable v ByteArray (Seed width capacity))
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true) (readers : List DeploymentReader)
    (supplied : { entry a.library.carrier width capacity with deploymentReaders := readers } ∈
      a.library.units) : LineTable a := by
  have valid := installed
  simp only [OracleTable.assembly, Assembly.valid, Bool.and_eq_true] at valid
  exact ⟨LineInstallation.ofReaders a.library valid.1.1 found readers supplied, installed,
    fun root input before cache =>
      lineTable_answers a found line installed (hash_admitted found) root input before cache,
    isChunked_eq⟩

/-- The installation of the unit in the library's own table. -/
theorem lineTable_installs (a : OracleTable v ByteArray (Seed width capacity))
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier width capacity ∈ a.library.units) : LineTable a :=
  .ofReaders a found line installed [lineReader width capacity] supplied

/-- **A scheme deployed over the line at a table and a registry of deployments**: what the
statement layer computes of the scheme there, each a fact of data. The line's unit is installed in
the table (`LineTable`). The scheme has no setup; its claim's stage has as many naturals as the
scheme; projection gives the stage's hearer and decision, and the registry makes of the scheme the
verifier of the line around the two, at a purpose and a profile. At the scheme's naturals the claim
has the type of the stage's claim, the stage gives the empty tuple, and the relation takes the claim
and the witness. The hearer's interface has the coin and the receipt of a message and nothing else,
and the decision's has nothing.

The registry is any that makes this verifier: the one of a table whose library has the reader of
the line (`generated_lineVerifier`), or the one of a catalogue that places the line's unit
(`QuodSchemes.OverLine.registry_verifier`).

One instance serves every goal of the scheme. What the programs mean is no part of it: the
premises about their meaning are stated at the programs, which are parameters. -/
structure LineDeployed (deployments : Deployments)
    (a : OracleTable v ByteArray (Seed width capacity))
    (scheme : CheckedScheme) (purpose : List UInt8) (profile : Nat) (stage : ResolvedDescription)
    (hearing decision : Resolved) (claim witness : GroundTy) : Prop where
  /-- The line's unit is installed in the table. -/
  table : LineTable a
  /-- The scheme has no setup stage. -/
  bare : scheme.setupStage = none
  /-- The claim's stage. -/
  last : scheme.claimStage = some stage
  /-- The stage has as many naturals as the scheme. -/
  counted : stage.source.signature.naturals = scheme.naturals.length
  /-- The registry makes of the scheme the verifier of the line around the hearer and the
  decision. -/
  generated : scheme.verifier v deployments =
    some (lineEntry purpose profile width capacity hearing decision scheme.naturals.length
      [stage.source.signature.claim, stage.source.signature.transcript,
        stage.source.signature.output] [])
  /-- The hearer that projection gives of the stage. -/
  heard : scheme.hearer v = some hearing
  /-- The decision that projection gives of the stage. -/
  decided : scheme.decision v = some decision
  /-- The type of the claim is the stage's at the scheme's naturals. -/
  typed : claim = stage.source.signature.claim.eval scheme.naturals [] []
  /-- The stage gives the empty tuple at the scheme's naturals. -/
  gives : stage.source.signature.output.eval scheme.naturals [] [] = .tuple []
  /-- The relation is one of the claim and the witness, as the games read it. -/
  relation : scheme.RelationTyped claim witness
  /-- The hearer's interface has the coin and the receipt of a message and nothing else. -/
  hears : hearing.signature.interface.keys ⊆ [Core.coin.key, Core.receive.key]
  /-- The decision's interface has nothing. -/
  quiet : decision.signature.interface.keys = []

namespace LineDeployed

variable {deployments : Deployments} {a : OracleTable v ByteArray (Seed width capacity)}
  {scheme : CheckedScheme} {purpose : List UInt8} {profile : Nat} {stage : ResolvedDescription}
  {hearing decision : Resolved} {claim witness : GroundTy}

/-- **The generated verifier of a scheme deployed over the line**, as the games read it. -/
theorem verifier (line :
    LineDeployed deployments a scheme purpose profile stage hearing decision claim witness) :
    scheme.GeneratedVerifier v deployments
      (lineEntry purpose profile width capacity hearing decision scheme.naturals.length
        [stage.source.signature.claim, stage.source.signature.transcript,
          stage.source.signature.output] []) ⟨claim, .bytes, witness⟩ :=
  have types := lineInstance_types (lineRoot purpose) profile width capacity hearing decision
    scheme.naturals.length stage.source.signature.claim stage.source.signature.transcript
    stage.source.signature.output [] scheme.naturals
  .of_types line.bare line.generated (line.typed ▸ types.1) (types.2.trans line.gives)
    line.relation rfl rfl

/-- **The calling convention of the games** at a scheme deployed over the line: the claim, a proof
of bytes and the witness. -/
theorem inputs (line :
    LineDeployed deployments a scheme purpose profile stage hearing decision claim witness) :
    scheme.inputs v deployments = some ⟨claim, .bytes, witness⟩ :=
  line.verifier.convention

/-- The hearer of a scheme deployed over the line only hears and draws, at every
interpretation, naturals and arguments. -/
theorem only
    (line : LineDeployed deployments a scheme purpose profile stage hearing decision claim witness)
    (I : Interpretation v) (naturals : List Nat) (arguments : List (Val I.carrier)) :
    Effects.Only [Core.coin.key, Core.receive.key] (meaning I hearing naturals arguments) :=
  (CheckedScheme.hearer_only I line.heard naturals arguments).mono line.hears

/-- The decision of a scheme deployed over the line is how it ends, at every interpretation,
naturals and arguments: it asks nothing. -/
theorem decides
    (line : LineDeployed deployments a scheme purpose profile stage hearing decision claim witness)
    (I : Interpretation v) (naturals : List Nat) (arguments : List (Val I.carrier)) :
    ∃ outcome : Except Ending (Val I.carrier),
      meaning I decision naturals arguments = orEnd outcome :=
  CheckedScheme.decision_ends I line.decided line.quiet naturals arguments

end LineDeployed

/-- An outcome is an acceptance exactly where the process that is the outcome is a value. -/
theorem accepts_iff {I : Interpretation v} {α : Type} (outcome : Except Ending α) :
    accepts outcome = true ↔ ∃ value, (orEnd outcome : Process I α) = pure value := by
  cases outcome with
  | ok value => exact ⟨fun _ => ⟨value, rfl⟩, fun _ => rfl⟩
  | error which =>
    refine ⟨fun accepted => ?_, fun ⟨value, same⟩ => ?_⟩
    · cases which <;> simp [accepts, verdict] at accepted
    · have stands := congrArg exitAt same
      have exits : exitAt (exit which : Process I α) = some which := rfl
      have returns : exitAt (pure value : Process I α) = none := rfl
      simp only [orEnd, exits, returns] at stands
      cases stands

/-- **The run of the line's process at acceptance, with what follows it.** In a world that
answers a cell of the line as another computation does, from a state that the other's state
projects to (`answers`), and at a hearing program that asks only `receive` and `coin`: the
line's process on the bytes of a proof, followed by any process of its result, accepts as often
as this computation does, from every state. Bytes that are not chunks are no acceptance; the
hearing is replayed over the chunks at the other computation's cells, with the coins of a block
drawn from the slots of its seed; no transcript is no acceptance; and at a transcript the
decision and what follows run in the world, from the state that the replay leaves projected.

Nothing is asked of how the hearing program, the decision or what follows end, and the decision
and what follows may perform operations: they are answered by the world, after the line's. A
stop of any of them is no acceptance, on both sides. -/
theorem lineProcess_accepts (model : Model v)
    (admitted : admits v (hash width capacity) [] [] = true) {Other α : Type}
    (project : Other → Execution.State model.services) (profile : Nat) (root input : List UInt8)
    (hearing : Process model.interpretation (Val model.interpretation.carrier))
    (decision : Val model.interpretation.carrier →
      Process model.interpretation (Val model.interpretation.carrier))
    (rest : Val model.interpretation.carrier → Process model.interpretation α)
    (other : List (List UInt8) → StateT Other ProbComp (Seed width capacity))
    (answers : ∀ before state,
      (Execution.run model.services
        (lineCell model.interpretation admitted root input before)).run (project state) =
      (fun answer => (Except.ok answer.1, project answer.2)) <$> (other before).run state)
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing)
    (proof : List UInt8) (state : Other) :
    (accepts <$> Execution.run model.services
        (lineProcess model.interpretation profile admitted root input hearing decision proof >>=
          rest)).run' (project state) =
      match chunkFrames.parse proof with
      | none => pure false
      | some heard =>
        (replay (lineDraw model.interpretation width capacity) other
          (hearingOfBy model.interpretation (chunkReader model.interpretation profile) hearing)
          [] heard).run state >>=
          fun answer =>
            match answer.1 with
            | none => pure false
            | some read =>
              (accepts <$> Execution.run model.services (decision read.2 >>= rest)).run'
                (project answer.2) := by
  classical
  refine (Execution.run'_rejecting model.services _ (project state)).symm.trans ?_
  rw [rejecting_bind, lineProcess_stream profile _ _ _ _ _ only, ← rejecting_bind]
  refine (Execution.run'_rejecting model.services _ (project state)).trans ?_
  rw [isChunked_eq]
  cases parsed : chunkFrames.parse proof with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, exit_bind, Execution.run_exit]
    rfl
  | some heard =>
    simp only [Option.isSome_some, ite_true, bind_assoc]
    rw [← chunkFrames.write_of_parse parsed,
      (stream_write chunkFrames (lineDraw model.interpretation width capacity)
        (lineCell model.interpretation admitted _ _) _).1 [] heard,
      Execution.run_bind]
    have replayed := run_replay project
      (lineCell model.interpretation admitted root input) other answers
      (lineDraw model.interpretation width capacity)
      (hearingOfBy model.interpretation (chunkReader model.interpretation profile) hearing)
      [] heard state
    erw [StateT.run'_eq, StateT.run_map, StateT.run_bind, replayed, bind_map_left]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr (m := ProbComp) fun answer => ?_
    rcases answer with ⟨_ | ⟨path, transcript⟩, after⟩
    · simp only [streamEnd, exit_bind, Execution.run_exit, Function.comp_apply]
      rfl
    · simp only [streamEnd, pure_bind, Function.comp_apply]
      erw [StateT.run'_eq, StateT.run_bind]
      simp only [StateT.run_pure, map_bind, map_pure, Function.comp_apply]

/-- **The run of the wrapper of the line at acceptance, with the decision as what follows**: on
a tag, a claim and the bytes of a proof, the wrapper accepts as the line's process does
(`lineProcess_accepts`, with nothing after it): the hearing replayed over the chunks at the
other computation's cells, and at a transcript the decision of the claim and the transcript run
in the world, from the state that the replay leaves projected. The decision may perform
operations, and nothing is asked of how the two programs end. -/
theorem lineInstance_accepts (model : Model v)
    (install : LineInstallation model.interpretation width capacity) {Other : Type}
    (project : Other → Execution.State model.services) (root : ByteArray) (profile : Nat)
    (hearing decision : Resolved) (naturals : List Nat)
    (claimType transcriptType outputType : Ty) (queries : List OperationKey) (claim : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (given : ElAll model.interpretation.carrier [.bytes, claim, .bytes])
    (other : List (List UInt8) → StateT Other ProbComp (Seed width capacity))
    (answers : ∀ before state,
      (Execution.run model.services (lineCell model.interpretation install.admitted
        root.data.toList (lineInput model.interpretation profile naturals claim given.1 given.2.1)
        before)).run (project state) =
      (fun answer => (Except.ok answer.1, project answer.2)) <$> (other before).run state)
    (only : Effects.Only [Core.coin.key, Core.receive.key]
      (meaning model.interpretation hearing naturals
        [encode model.interpretation.carrier claim given.2.1]))
    (state : Other) :
    (accepts <$> model.runs (lineInstance root profile width capacity hearing decision
        naturals.length [claimType, transcriptType, outputType] queries) naturals
        (encodeAll model.interpretation.carrier _ given)).run' (project state) =
      match chunkFrames.parse given.2.2.1.data.toList with
      | none => pure false
      | some heard =>
        (replay (lineDraw model.interpretation width capacity) other
          (hearingOfBy model.interpretation (chunkReader model.interpretation profile)
            (meaning model.interpretation hearing naturals
              [encode model.interpretation.carrier claim given.2.1])) [] heard).run state >>=
          fun answer =>
            match answer.1 with
            | none => pure false
            | some read =>
              (accepts <$> Execution.run model.services
                (meaning model.interpretation decision naturals
                  [encode model.interpretation.carrier claim given.2.1, read.2])).run'
                (project answer.2) := by
  rw [lineInstance_world model install root profile hearing decision naturals claimType
      transcriptType outputType queries claim typed given]
  have framed := lineProcess_accepts model install.admitted project profile root.data.toList
    (lineInput model.interpretation profile naturals claim given.1 given.2.1)
    (meaning model.interpretation hearing naturals
      [encode model.interpretation.carrier claim given.2.1])
    (fun transcript => meaning model.interpretation decision naturals
      [encode model.interpretation.carrier claim given.2.1, transcript])
    pure other answers only given.2.2.1.data.toList state
  simp only [bind_pure] at framed
  exact framed

/-- The run of the wrapper of the line is the acceptance of the line: on a tag, a claim and
the bytes of a proof, against the random function of the hash, the verifier in code accepts
exactly as the line of the two programs heard over chunks accepts the tag with the claim, with
the coins of a block drawn from the slots of the seed at the cell of the root, the input and the
chunks heard before the block. The two are equal as computations, from every state of the random
function.

It is the wrapper's run at acceptance (`lineInstance_accepts`) at the world's answer to a cell
(`LineTable.answers`) and a decision that asks nothing. The hearing program asks only `receive`
and `coin`; nothing is asked of how it ends. -/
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
    (decides : ∀ stated transcript,
      ∃ outcome : Except Ending (Val a.model.interpretation.carrier),
        meaning a.model.interpretation decision naturals
          [encode a.model.interpretation.carrier claim stated, transcript] = orEnd outcome)
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (cache : (ByteArray →ₒ Seed width capacity).QueryCache) :
    (accepts <$> a.model.runs
        (lineEntry purpose profile width capacity hearing decision naturals.length
          [claimType, transcriptType, outputType] []) naturals
        (encodeAll a.model.interpretation.carrier _ given)).run' (a.state cache) =
      lineAccepts
        ((chunkInteraction a.model.interpretation profile hearing decision naturals
          claim).comap Prod.snd)
        ⟨Seed width capacity, lineDraw a.model.interpretation width capacity, ratio, within⟩
        (taggedLine a.model.interpretation
          (lineRoot purpose)
          profile naturals claim)
        (taggedRead a.model.interpretation claim given) cache := by
  classical
  rw [show lineEntry purpose profile width capacity hearing decision naturals.length
      [claimType, transcriptType, outputType] [] = lineInstance (lineRoot purpose)
        profile width capacity hearing decision naturals.length
        [claimType, transcriptType, outputType] [] from rfl,
    lineInstance_accepts a.model table.installation a.state _ profile hearing decision naturals
      claimType transcriptType outputType [] claim typed given
      (fun before => (ByteArray →ₒ Seed width capacity).randomOracle
        ⟨(addressCell (lineRoot purpose).data.toList
          (lineInput a.model.interpretation profile naturals claim given.1 given.2.1)
          before).toArray⟩)
      (fun before state => table.answers _ _ before state) (only given.2.1) cache]
  simp only [lineAccepts, taggedRead]
  cases parsed : chunkFrames.parse given.2.2.1.data.toList with
  | none => rfl
  | some heard =>
    simp only
    rw [map_eq_bind_pure_comp]
    refine bind_congr (m := ProbComp) fun answer => ?_
    rcases answer with ⟨_ | ⟨path, transcript⟩, state⟩
    · rfl
    · obtain ⟨outcome, decided⟩ := decides given.2.1 transcript
      have runs : Execution.run a.model.services
          (orEnd outcome : Process a.model.interpretation _) = pure outcome := by
        cases outcome <;> simp [orEnd]
      simp only [decided, runs, Function.comp_apply, Interaction.comap, chunkInteraction]
      exact congrArg (pure : Bool → ProbComp Bool)
        (Bool.eq_iff_iff.mpr ((accepts_iff outcome).trans decide_eq_true_iff.symm))

/-- The goal of soundness of a scheme deployed over the line (`LineDeployed`, the facts of data
of the scheme at the table), from a round-by-round record of the two programs that projection
gives of its claim's stage, heard over universal values, where the claim is written
injectively.

The record is of the claim; the line's claim is the tag with the claim, and the record is
carried to it through the second projection. The error of the goal is at least the charge of
the hash and the blocks of the hearing, times the bias of a slot to the power of the capacity,
times the largest error of a block. -/
theorem goal_of_line (a : OracleTable v ByteArray (Seed width capacity))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {deployments : Deployments} {purpose : List UInt8} {profile : Nat}
    {stage : ResolvedDescription} {hearing decision : Resolved} {claim witness : GroundTy}
    (line : LineDeployed deployments a scheme purpose profile stage hearing decision claim witness)
    (written : Function.Injective (writeValue a.model.interpretation.formats profile claim))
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
        ((budget a.charge + blocks : Nat) : ENNReal) *
          (slotRatio width ^ capacity * largest) ≤ bound) :
    GoalStatement deployments a.model scheme position := by
  classical
  have reads := fun stated => hearingOfBy_reads a.model.interpretation
    (chunkReader a.model.interpretation profile)
    (meaning a.model.interpretation hearing scheme.naturals
      [encode a.model.interpretation.carrier claim stated])
  have record := RoundByRound.ofReads (first := valueInteraction a.model.interpretation hearing
      decision scheme.naturals claim)
    (second := chunkInteraction a.model.interpretation profile hearing decision
      scheme.naturals claim) reads (fun _ _ _ accepted => accepted) sound
  refine a.goal_of_reads (slotDrawing a.model.interpretation width capacity)
    line.table.valid scheme position property alone unconstructed line.verifier
    ((chunkInteraction a.model.interpretation profile hearing decision scheme.naturals
      claim).comap Prod.snd)
    (fun tagged => valid tagged.2) (record.comap Prod.snd)
    blocks (fun tagged => (reads tagged.2).blocksAtMost (atMost tagged.2))
    largest (fun tagged path => readingError_le reads below tagged.2 path)
    (taggedLine a.model.interpretation
      (lineRoot purpose) profile scheme.naturals claim)
    (taggedLine_injective a.model.interpretation _ profile scheme.naturals claim written)
    (taggedRead a.model.interpretation claim) (fun given => related given.2.1) ?_ stated
  intro given cache
  exact lineEntry_reads a line.table
    (slotRatio width ^ capacity) (slotDrawing a.model.interpretation width capacity).within
    purpose profile hearing decision scheme.naturals stage.source.signature.claim
    stage.source.signature.transcript stage.source.signature.output
    claim line.typed (fun stated => line.only _ _ _) (fun stated transcript =>
      line.decides _ _ _) given cache

end

end QuodLibrary.Transport
