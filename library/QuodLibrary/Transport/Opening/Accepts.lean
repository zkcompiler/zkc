module

public import QuodLibrary.Transport.Opening.Reads
public import QuodLibrary.Transport.Opening.Sides
public import QuodLibrary.Transport.Opening.Unsampled
public import Demonstrandum.Bridge.Opening.CommittingStage
public import Demonstrandum.Bridge.Program.Samples
public import Demonstrandum.Theory.Opening.Completeness

/-!
# The honest run of the wrappers in hand accepts

The sender in hand writes a proof and the verifier in hand reads it, both at one table of
services: the line's cells and the hashes of the kinds. `accepts_of_inHand` says that the verifier
accepts every proof that the sender writes of a claim and a witness, from every two caches, under
the premises of the two laws of the wrappers (`verifierInHand_process`, `senderInHand_process`),
but for the test, the two programs and their equations with the code, which the code of the uses and
what a prover runs of them (`runs`) give where the wrappers are checked (`checkShares_inHand`,
`commitShares_inHand`), and these.

- **The table** (`assembled`, `apart`, `paid`, `projected`): a valid assembly, none of whose served
  operations is one of the interaction, and whose line's port answers the line's hash.
- **The formats** (`reads`, `exact`, `canonical`, `said`): the rules read a payload as the
  interpretation does, an occurrence that is written is read back, the formats of the profile are
  canonical, and each payload sent is said in its format.

- **The prover of each kind** (`opens`, `commits`): a prover of the theory whose openings the rules
  accept at every answers of the hashes (`Demonstrandum.Opening.Opens`), and which the programs of
  the kinds are at every table (`Demonstrandum.Opening.Commits`). The programs are those that the
  prover runs of the uses (`Demonstrandum.Opening.programsOf`), and they declare no sample
  (`unsampled`).
- **The check of each kind** (`decides`): the premise of the comparison of the verifier
  (`reads_of_inHand`), that the test which the code of the uses gives
  (`Demonstrandum.Opening.testOf`) decides at every table what the rules check.
- **The author's premise** (`passes`): at every table, every choice of the coins and every tape of
  the speaker's samples (`Demonstrandum.resolved`), the speaker at names ends the hearing of the
  stage, with its oracle messages in the clear, at a transcript that the ideal decision gives a
  value at. It is a premise at one claim and witness, so a scheme gives it where its relation
  holds.
- **The slots** (`permits`): a slot of the line gives each coin that the hearing draws.

The speaker's own operations are answered by the table's functions, and its samples are read from
the tape. No service answers a sample: the model draws it. So the sender in hand performs only
samples and what the table serves (`provided`).

With `Demonstrandum.Opening.ServiceTable.complete_of_accepts` the conclusion is the goal of
completeness, with no error, of a scheme whose generated programs are the two wrappers.

**The proof.** The honest run is one run of the sender and then of the verifier on what it wrote
(`honest_of_sides`). An outcome of it is an outcome at one tape of the speaker's samples
(`Demonstrandum.Model.run_resolved`) and at one table that extends the two caches
(`settles_of_run`); the sender at that tape is the line's sender at the speaking group read from
the tape (`sender_resolved`), since the programs of the kinds ask no sample (`programs_only`) and
no service answers one (`sample_unserved`). At the table, under the author's premise, the sender
writes the frames of a path and the verifier returns a value on them (`sides_return`), so the run
does not end in an error, and an outcome that is a value is an acceptance.

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment (proversAsk)
open Demonstrandum.Opening.ServiceTable

/-- **The verifier in hand accepts what the sender in hand writes**, at a table of services and
from every two caches, of the line's cells and of the hashes: where the kinds have a prover whose
openings their rules accept and which their programs are, the test of each kind decides what its
rules check, the speaker at names ends the hearing at a transcript that the ideal decision gives a
value at, and a slot gives each coin of the hearing, every outcome of the honest run is an
acceptance.

The programs of the kinds declare no sample (`unsampled`). At a table's functions, which answer
none, `commits` makes them the theory's prover, which has no randomness of its own, so a commitment
that draws a salt is outside this statement with or without that premise. -/
theorem accepts_of_inHand {v : Vocabulary} {width capacity : Nat}
    (a : ServiceTable v ByteArray (QuodLibrary.Transport.Seed width capacity))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (assembled : a.assembly.valid = true)
    (apart : ∀ key ∈ a.served, Core.isInteraction key = false)
    (install : LineInstallation a.model.interpretation width capacity)
    (vocabulary : Vocabulary) (uses : List Use) (runs : Use → CommittingCode)
    (P : Opening.Rules a.prim (ComOf a.model.interpretation (groundsOf uses))
      (SentOf a.model.interpretation (groundsOf uses))
      (QueryPosition a.model.interpretation) (AnswerOf a.model.interpretation)
      (EvidenceOf a.model.interpretation (groundsOf uses)))
    (A : Opening.Prover a.prim (ComOf a.model.interpretation (groundsOf uses))
      (SentOf a.model.interpretation (groundsOf uses)) (QueryPosition a.model.interpretation)
      (EvidenceOf a.model.interpretation (groundsOf uses)))
    (keptAs : ∀ label, (groundsOf uses).serves label = true → A.Kept label →
      KeptOf a.model.interpretation (keptOf uses runs) label)
    (opens : Opening.Opens P A)
    (reads : ∀ label payload index,
      P.read label payload index = a.model.interpretation.read label payload.val index)
    (profile : Nat)
    (exact : ∀ label (value : El a.model.interpretation.carrier
        ((groundsOf uses).occurrence (v := v) label)),
      chunkReader a.model.interpretation profile _
        (writeValue a.model.interpretation.formats profile _ value) = some value)
    (canonical : a.model.interpretation.formats.canonical profile)
    (said : (groundsOf uses).Said a.model.interpretation profile)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (fits : ∀ use ∈ uses, (runs use).serves use.code vocabulary use.kind = true)
    (unsampled : Core.sample.key ∉ proversAsk (committingUses runs uses))
    (setups : SetupsOf a.model.interpretation uses)
    (root : ByteArray) (hearer decision speaker reader : Resolved) (naturals roles : List Nat)
    (verifying proving : List Ty) (claim witness : GroundTy)
    (typed : (verifying.map (Ty.family naturals [] [])).head? = some fun _ => claim)
    (taking : (proving.map (Ty.family naturals [] [])).take 2 =
      [fun _ => claim, fun _ => witness])
    (five : (proving.map (Ty.family naturals [] [])).length = 5)
    (own : List OperationKey) (local_ : own.all Apart = true)
    (hears : ∀ stated, Effects.Only ([Core.coin.key, Core.receive.key] ++
      uses.map (.ofKind ·.kind.key .receive))
      (meaning a.model.interpretation hearer naturals [stated]))
    (asks : ∀ stated view, Effects.Only (uses.map (.ofKind ·.kind.key .query))
      (meaning a.model.interpretation decision naturals [stated, view]))
    (speaks : ∀ stated known, Effects.Only ([Core.send.key, Core.getCoin.key] ++
      uses.map (.ofKind ·.kind.key .send) ++ own)
      (meaning a.model.interpretation speaker (naturals ++ roles) [stated, known]))
    (triple : ∀ (stated : El a.model.interpretation.carrier claim)
        (known : El a.model.interpretation.carrier witness),
      Safe a.model.interpretation (fun _ => True)
        (fun value => ∃ items, value = Val.tuple items ∧ items.length = 3)
        (meaning a.model.interpretation speaker (naturals ++ roles)
          [encode a.model.interpretation.carrier claim stated,
            encode a.model.interpretation.carrier witness known]))
    (carried : ∀ stated : El a.model.interpretation.carrier claim,
      meaning a.model.interpretation reader naturals
        [encode a.model.interpretation.carrier claim stated] =
      pure (setupsValue a.model.interpretation setups))
    (paid : ∀ line, within (a.linePorts.map (·.operation))
      (hashAt a.model.interpretation install.admitted line) = true)
    (projected : ∀ line, (a.linePort.project
      ⟨hashAt a.model.interpretation install.admitted line, paid line⟩).val = ⟨line.toArray⟩)
    (decides : ∀ table : (index : ByteArray ⊕ HashService.Asked a.hashes) → a.Cells.Range index,
      ∃ (valid : Occurrence a.model.interpretation (groundsOf uses) → Prop)
        (_ : DecidablePred valid),
        Tests a.model.interpretation (groundsOf uses) (testOf a.model.interpretation setups)
            (a.fixedAt table) valid ∧
          Opening.Separate P ⟨fun q => table (.inr q)⟩ valid)
    (commits : ∀ table : (index : ByteArray ⊕ HashService.Asked a.hashes) → a.Cells.Range index,
      Commits a.model.interpretation (groundsOf uses)
        (programsOf a.model.interpretation setups runs) A keptAs (a.fixedAt table)
          ⟨fun q => table (.inr q)⟩)
    (checked : (verifierInHand vocabulary uses root profile width capacity hearer decision reader
      naturals.length verifying).checked v false = true)
    (covered : (verifierInHand vocabulary uses root profile width capacity hearer decision reader
      naturals.length verifying).signature.interface.keys ⊆ a.served)
    (proved : (senderInHand vocabulary (committingUses runs uses) own root profile width capacity
      speaker decision reader naturals.length roles proving).checked v false = true)
    (provided : (senderInHand vocabulary (committingUses runs uses) own root profile width capacity
      speaker decision reader naturals.length roles proving).signature.interface.keys ⊆
        Core.sample.key :: a.served)
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, witness])
    (passes : ∀ (table : (index : ByteArray ⊕ HashService.Asked a.hashes) → a.Cells.Range index)
        (choose : Path (Heard (List UInt8) OracleLabel
            (ComOf a.model.interpretation (groundsOf uses)))
          (CoinTypeOf v) (CoinOf a.model.interpretation) →
          (type : CoinTypeOf v) → CoinOf a.model.interpretation type)
        (tape : Tape a.model.interpretation),
      ∃ output, Ends
        (((namesOf a.model.interpretation profile hearer decision naturals claim).over
          (Provider.Unsalted (SentOf a.model.interpretation (groundsOf uses)))).hearing given.2.1)
        (fun transcript view => view = transcript.1 ∧
          ((namesOf a.model.interpretation profile hearer decision naturals claim).ideal
            (fun _ => Unit) P.read).accepts given.2.1 transcript output)
        (Speaking.said (fixedAll a.model.interpretation (a.fixedAt table))
          (fun path type => some (choose (Path.mapHeard
            (Heard.mapHandle (A.root ⟨fun q => table (.inr q)⟩)) path) type))
          ((·.1) <$> (simulateQ (speakingNames a.model.interpretation (groundsOf uses) profile)
            (givenView a.model.interpretation <$>
              resolved a.model.interpretation tape
                (meaning a.model.interpretation speaker (naturals ++ roles)
                  [encode a.model.interpretation.carrier claim given.2.1,
                    encode a.model.interpretation.carrier witness given.2.2.1]))).run 0) []))
    (permits : ((namesOf a.model.interpretation profile hearer decision naturals claim).hearing
      given.2.1).permits
        (fun type => slotSupports a.model.interpretation width type = true) capacity)
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed width capacity).QueryCache)
    (hashCache : a.prim.QueryCache) :
    ∀ ended ∈ support ((a.model.honest
        (verifierInHand vocabulary uses root profile width capacity hearer decision reader
          naturals.length verifying)
        (senderInHand vocabulary (committingUses runs uses) own root profile width capacity speaker
          decision reader naturals.length roles proving)
        naturals .bytes [encode a.model.interpretation.carrier .bytes given.1,
          encode a.model.interpretation.carrier claim given.2.1]
        (encode a.model.interpretation.carrier witness given.2.2.1)).run
          (a.state lineCache hashCache)),
      ended.1 = true := by
  classical
  intro ended member
  let I := a.model.interpretation
  let g := groundsOf uses
  let test := testOf I setups
  let programs := programsOf I setups runs
  have checking := checking_checked vocabulary root profile width capacity hearer decision reader
    naturals.length verifying checked
  have committed := committing_checked vocabulary own root profile width capacity speaker decision
    reader naturals.length roles proving proved
  have holds := holds_of_checking vocabulary checking
  have checkShares := checkShares_inHand I vocabulary serves setups checking
  have commitShares := commitShares_inHand I vocabulary runs serves fits setups committed
  let lineOf := lineInput I profile naturals claim given.1 given.2.1
  let stated := encode I.carrier claim given.2.1
  let hear := meaning I hearer naturals [stated]
  let ask := fun view => meaning I decision naturals [stated, view]
  let cell := lineCell I install.admitted root.data.toList lineOf
  let reading := fun proof : List UInt8 =>
    verifierProcess I profile (lineDraw I width capacity) cell g test hear ask proof
  let speaking := meaning I speaker (naturals ++ roles)
    [stated, encode I.carrier witness given.2.2.1]
  let deciding := fun result => meaning I decision naturals [stated, givenView I result]
  have sender := senderInHand_process I install vocabulary holds uses runs programs serves
    setups commitShares root profile speaker decision naturals roles proving claim witness taking
    five own local_ speaks triple asks given reader (carried given.2.1)
  have verifier : ∀ proof : List UInt8, meaning I
      (verifierInHand vocabulary uses root profile width capacity hearer decision reader
        naturals.length verifying) naturals
      ([encode I.carrier .bytes given.1, stated] ++ [encode I.carrier .bytes ⟨proof.toArray⟩]) =
        reading proof := fun proof =>
    verifierInHand_process I install vocabulary holds uses test serves setups checkShares
      root profile hearer decision naturals verifying claim typed hears asks
      (given.1, given.2.1, ⟨proof.toArray⟩, ()) reader (carried given.2.1)
  rw [honest_of_sides a.model profile install.admitted root.data.toList lineOf _ _ naturals _ _ _
    reading sender verifier] at member
  erw [StateT.run_map, support_map] at member
  obtain ⟨run, inside, rfl⟩ := member
  obtain ⟨tape, inside⟩ := a.model.run_resolved (fun _ _ => Classical.ofNonempty) _ _ run inside
  have unserved : Core.sample.key ∉ a.served := sample_unserved a assembled
  have ⟨commitsOnly, presentsOnly⟩ := programs_only programs setups commitShares vocabulary
    committed
  have calm : ∀ result, Untaken (deciding result) := fun result =>
    Untaken.of_only (keys := uses.map (.ofKind ·.kind.key .query)) (by simp [Core.sample])
      (asks _ _)
  have verifierOnly : ∀ proof, Effects.Only a.served (reading proof) := fun proof => by
    have only := (Effects.of_checked I false _ checked naturals
      ([encode I.carrier .bytes given.1, stated] ++
        [encode I.carrier .bytes ⟨proof.toArray⟩])).mono covered
    rw [verifier proof] at only
    exact only
  have still : ∀ proof, Untaken (reading proof) := fun proof =>
    Untaken.of_only unserved (verifierOnly proof)
  have whole := (Effects.of_checked I false _ proved naturals
    ([encode I.carrier .bytes given.1, stated] ++
      [encode I.carrier witness given.2.2.1])).mono provided
  erw [sender] at whole
  have turned := sender_resolved (I := I) profile install.admitted root.data.toList lineOf g
    programs (proversAsk (committingUses runs uses)) unsampled commitsOnly presentsOnly speaking
    deciding calm tape
  have senderOnly := resolved_only whole.of_map (others := a.served)
    (fun key member => (List.mem_cons.mp member).imp id id) tape
  rw [turned] at senderOnly
  rw [resolved_then _ (rest := fun ended : Val I.carrier ×
    WriterState (QuodLibrary.Transport.Seed width capacity) => reading ended.2.proof)
    (fun ended => still ended.2.proof) tape, turned] at inside
  obtain ⟨table, settled⟩ := settles_of_run a assembled apart _
    (Effects.Only.bind senderOnly fun ended => verifierOnly ended.2.proof) lineCache hashCache
    run.1 (by
      erw [StateT.run'_eq, support_map]
      exact ⟨run, inside, rfl⟩)
  obtain ⟨valid, decidable, tests, separate⟩ := decides table
  have cells : ∀ before, simulateQ (settling I (a.fixedAt table)) (cell before) =
      pure (table (.inl ⟨(addressCell root.data.toList lineOf before).toArray⟩)) :=
    fun before => lineCell_settles a install.admitted paid projected table _ _ before
  obtain ⟨result, messages, block, out, wrote, read⟩ := sides_return P A keptAs opens reads
    profile exact canonical said test programs (a.fixedAt table) ⟨fun q => table (.inr q)⟩ valid
    tests separate (commits table) cell _ cells hearer decision naturals claim given.2.1
    (resolved I tape speaking) (uses.map (·.kind.key)) own local_
    (by simpa [List.map_map, Function.comp_def] using hears stated)
    (fun view => by simpa [List.map_map, Function.comp_def] using asks stated view)
    (by
      have kept := resolved_only (speaks stated (encode I.carrier witness given.2.2.1))
        (fun key member => Or.inr member) tape
      simpa [List.map_map, Function.comp_def] using kept)
    (fun choose => passes table choose tape) permits
  rw [simulateQ_bind] at settled
  erw [wrote, pure_bind] at settled
  change simulateQ _ (reading (chunkFrames.write messages)) = _ at settled
  rw [settled] at read
  cases outcome : run.1 with
  | ok value =>
    change accepts run.1 = true
    rw [outcome]
    rfl
  | error which =>
    rw [outcome] at read
    have ended : (Demonstrandum.exit .reject : Process I (Val I.carrier)) = pure out := by
      rw [← read]
      exact (rejecting_exit which).symm
    cases congrArg exitAt ended

end QuodLibrary.Transport

end
