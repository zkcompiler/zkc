module

public import QuodLibrary.Transport.Opening.Reads
public import Demonstrandum.Bridge.Opening.CommittingStage
public import Demonstrandum.Bridge.Program.Samples
public import Demonstrandum.Theory.Opening.Completeness

/-!
# The honest run of the wrappers in hand accepts

The sender in hand writes a proof and the verifier in hand reads it, both at one table of
services: the line's cells and the hashes of the kinds. `accepts_of_inHand` says that the verifier
accepts every proof that the sender writes of a claim and a witness, from every two caches, under
the premises of the two laws of the wrappers (`verifierInHand_process`, `senderInHand_process`) and
four more.

- **The prover of each kind** (`opens`, `commits`): a prover of the theory whose openings the rules
  accept at every answers of the hashes (`Demonstrandum.Opening.Opens`), and which the programs of
  the kinds are at every table (`Demonstrandum.Opening.Commits`). These programs declare no sample
  (`unsampled`).
- **The check of each kind** (`decides`): the premise of the comparison of the verifier
  (`reads_of_inHand`), that the test decides at every table what the rules check.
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

SKELETON: the statement is real; whether its proof is open is said in `docs/holes.md`.
-/

@[expose] public section

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment (proversAsk)
open Demonstrandum.Opening.ServiceTable

set_option warn.sorry false in
/-- **The verifier in hand accepts what the sender in hand writes**, at a table of services and
from every two caches, of the line's cells and of the hashes: where the kinds have a prover whose
openings their rules accept and which their programs are, the test of each kind decides what its
rules check, the speaker at names ends the hearing at a transcript that the ideal decision gives a
value at, and a slot gives each coin of the hearing, every outcome of the honest run is an
acceptance.

The programs of the kinds declare no sample (`unsampled`). At a table's functions, which answer
none, `commits` makes them the theory's prover, which has no randomness of its own, so a commitment
that draws a salt is outside this statement with or without that premise.

HOLE(wrapper.accepts): the proof. At a table that extends the two caches and a tape that gives the
samples (`Demonstrandum.Model.run_resolved`), the sender is the line's sender at the speaking group
at that tape, under the handler that commits (`senderInHand_process`). On the wire that group is the
prover of the theory speaking at names, by the equation of the speaker (`committing_speaker`) and
the equivalence of the decision (`committing_decision_table`), read from the theory to the code.
That speaking ends the compiled hearing at a transcript that the compiled decision gives a value at
(`speaking_ends`), so the sender ends with a proof. The verifier, the stage under the handler that
checks (`verifierInHand_process`), hears that wire from the proof (`checked_hearer`) and decides as
the compiled decision does (`checked_decision`). -/
theorem accepts_of_inHand {v : Vocabulary} {width capacity : Nat}
    (a : ServiceTable v ByteArray (QuodLibrary.Transport.Seed width capacity))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (assembled : a.assembly.valid = true)
    (apart : ∀ key ∈ a.served, Core.isInteraction key = false)
    (install : LineInstallation a.model.interpretation width capacity)
    (vocabulary : Vocabulary) (holds : v.holds vocabulary = true) (uses : List Use)
    (P : Opening.Rules a.prim (ComOf a.model.interpretation (groundsOf uses))
      (SentOf a.model.interpretation (groundsOf uses))
      (QueryPosition a.model.interpretation) (AnswerOf a.model.interpretation)
      (EvidenceOf a.model.interpretation (groundsOf uses)))
    (A : Opening.Prover a.prim (ComOf a.model.interpretation (groundsOf uses))
      (SentOf a.model.interpretation (groundsOf uses)) (QueryPosition a.model.interpretation)
      (EvidenceOf a.model.interpretation (groundsOf uses)))
    (keptAs : ∀ label, (groundsOf uses).serves label = true → A.Kept label →
      KeptOf a.model.interpretation (groundsOf uses) label)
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
    (test : Occurrence a.model.interpretation (groundsOf uses) →
      Process a.model.interpretation Bool)
    (programs : Programs a.model.interpretation (groundsOf uses))
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind)
    (unsampled : Core.sample.key ∉ proversAsk uses)
    (setups : SetupsOf a.model.interpretation uses)
    (checkShares : ∀ entry ∈ withSetups a.model.interpretation setups,
      CheckShare a.model.interpretation (groundsOf uses) test entry.1 entry.2)
    (commitShares : ∀ entry ∈ withSetups a.model.interpretation setups,
      CommitShare a.model.interpretation (groundsOf uses) programs entry.1 entry.2)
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
        Tests a.model.interpretation (groundsOf uses) test (a.fixedAt table) valid ∧
          Opening.Separate P ⟨fun q => table (.inr q)⟩ valid)
    (commits : ∀ table : (index : ByteArray ⊕ HashService.Asked a.hashes) → a.Cells.Range index,
      Commits a.model.interpretation (groundsOf uses) programs A keptAs (a.fixedAt table)
        ⟨fun q => table (.inr q)⟩)
    (checked : (verifierInHand vocabulary uses root profile width capacity hearer decision reader
      naturals.length verifying).checked v false = true)
    (covered : (verifierInHand vocabulary uses root profile width capacity hearer decision reader
      naturals.length verifying).signature.interface.keys ⊆ a.served)
    (proved : (senderInHand vocabulary uses own root profile width capacity speaker decision
      reader naturals.length roles proving).checked v false = true)
    (provided : (senderInHand vocabulary uses own root profile width capacity speaker decision
      reader naturals.length roles proving).signature.interface.keys ⊆ Core.sample.key :: a.served)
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
        (senderInHand vocabulary uses own root profile width capacity speaker decision reader
          naturals.length roles proving)
        naturals .bytes [encode a.model.interpretation.carrier .bytes given.1,
          encode a.model.interpretation.carrier claim given.2.1]
        (encode a.model.interpretation.carrier witness given.2.2.1)).run
          (a.state lineCache hashCache)),
      ended.1 = true := sorry

end QuodLibrary.Transport

end
