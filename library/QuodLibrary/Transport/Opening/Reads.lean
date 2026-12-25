module

public import QuodLibrary.Transport.Opening.Law
public import QuodLibrary.Commitment.Reader
public import QuodLibrary.Transport.Line
public import QuodLibrary.Transport.Opening.InHand
public import Demonstrandum.Bridge.Opening.Cells
public import Demonstrandum.Theory.Transport.Seeds
import Demonstrandum.Semantics.Checked.EffectBound

/-!
# A verifier in hand against the line of wire messages

The verifier's wrapper in hand, run under a table of services, accepts at most as often as its
proof is accepted on the line of wire messages. The theorems give the premise `reads` of the entry
of soundness (`Demonstrandum.Opening.ServiceTable.entry`) for the code that a scheme deploys.

**At a table** (`settles_fixed`, `lineCell_settles`, `verifier_at_table`): an operation with a
fixed answer settles to it, and the cell of a block settles to the table's seed at its address.
Where the wrapper's process, settled at a table's fixed functions, ends in an acceptance, the
program of the proof on the line gives `true` at that table, at the interaction of the hearer's and
the decision's names (`taggedNames`), given a condition that the test decides there and that the
rules check.

**The comparison** (`reads_of_wrapper`, `reads_of_verifier`): for the wrapper's process, then for
any checked code that means that process, with its interface served by the table. The conclusion
is the entry's premise word for word.

**The verifier in hand** (`reads_of_inHand`): the comparison at `verifierInHand`, from the law of
the wrapper in hand.

The premise `decides` is where a kind of commitment enters: at every table there is a condition on
occurrences that the test code decides at the table's fixed functions and that the rules check at
the table's primitive.

SKELETON: real. The premise `decides` is had by computation where the sizes are fixed; a law of
each kind of commitment that gives it at every table is owed.
-/

@[expose] public section

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment Demonstrandum.Opening.ServiceTable

variable {v : Vocabulary}


/-- An operation that is no interaction and has a fixed answer settles to that answer. -/
theorem settles_fixed {v : Vocabulary} {I : Interpretation v}
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (op : Operation I) (plain : Core.isInteraction op.declaration.key = false)
    (reply : El I.carrier op.reply) (answered : fixed op = some reply) :
    simulateQ (settling I fixed) (perform op) = pure reply := by
  refine Eq.trans (simulateQ_spec_query (settling I fixed) (.inl op)) ?_
  simp only [settling, plain, answered]
  rfl

/-- **The cell of a block settles to the table's seed at its address**, where the line's port pays
the hash of an address and projects it to the address. -/
theorem lineCell_settles {width capacity : Nat}
    (a : ServiceTable v ByteArray (QuodLibrary.Transport.Seed width capacity))
    (admitted : admits v (hash width capacity) [] [] = true)
    (paid : ∀ line, within (a.linePorts.map (·.operation))
      (hashAt a.model.interpretation admitted line) = true)
    (projected : ∀ line, (a.linePort.project
      ⟨hashAt a.model.interpretation admitted line, paid line⟩).val = ⟨line.toArray⟩)
    (table : (index : ByteArray ⊕ HashService.Asked a.hashes) → a.Cells.Range index)
    (root input : List UInt8) (before : List (List UInt8)) :
    simulateQ (settling a.model.interpretation (a.fixedAt table))
        (lineCell a.model.interpretation admitted root input before) =
      pure (table (.inl ⟨(addressCell root input before).toArray⟩)) := by
  have plain : Core.isInteraction (hashAt a.model.interpretation admitted
      (addressCell root input before)).declaration.key = false := rfl
  change simulateQ _ (perform (hashAt a.model.interpretation admitted
      (addressCell root input before)) >>= fun reply =>
        pure (cast (seed_values a.model.interpretation.carrier width capacity [] []).symm reply)) =
    _
  rw [simulateQ_bind, settles_fixed _ _ plain _ (by unfold fixedAt; exact dite_eq_left (paid _)),
    pure_bind, simulateQ_pure]
  congr 1
  have at_ := projected (addressCell root input before)
  generalize a.linePort.project ⟨hashAt a.model.interpretation admitted
    (addressCell root input before), paid _⟩ = cell at at_ ⊢
  obtain ⟨index, property⟩ := cell
  subst at_
  erw [cast_cast, cast_eq]

/-- The interaction at names of a hearer and a decision of code at tagged claims: the interaction at
the claim, whatever the tag. -/
noncomputable def taggedNames (I : Interpretation v) (profile : Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy) :
    NamedInteraction (List UInt8) OracleLabel (CoinTypeOf v) (CoinOf I) (QueryPosition I)
      (AnswerOf I) (List UInt8 × El I.carrier claim) (Val I.carrier) (Val I.carrier) where
  hearing x := (namesOf I profile hearer decision naturals claim).hearing x.2
  decision x := (namesOf I profile hearer decision naturals claim).decision x.2

/-- **The verifier's wrapper at a table accepts only where the proof is accepted on the line.** -/
theorem verifier_at_table {width capacity : Nat}
    (a : ServiceTable v ByteArray (QuodLibrary.Transport.Seed width capacity))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (install : LineInstallation a.model.interpretation width capacity)
    {Payload : OracleLabel → Type} (g : Grounds)
    (P : Opening.Rules a.prim (ComOf a.model.interpretation g) Payload
      (QueryPosition a.model.interpretation) (AnswerOf a.model.interpretation)
      (EvidenceOf a.model.interpretation g))
    (profile : Nat) (exact) (canonical : a.model.interpretation.formats.canonical profile)
    (said : g.Said a.model.interpretation profile)
    (test : Occurrence a.model.interpretation g → Process a.model.interpretation Bool)
    (root : ByteArray) (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (kindAt : El a.model.interpretation.carrier claim →
      List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option OracleLabel))
    (kinds : (namesOf a.model.interpretation profile hearer decision naturals claim).KindsByPlace
      kindAt)
    (keys : List Key)
    (hears : ∀ stated, Effects.Only ([Core.coin.key, Core.receive.key] ++
      keys.map (.ofKind · .receive))
      (meaning a.model.interpretation hearer naturals
        [encode a.model.interpretation.carrier claim stated]))
    (asks : ∀ stated view, Effects.Only (keys.map (.ofKind · .query))
      (meaning a.model.interpretation decision naturals
        [encode a.model.interpretation.carrier claim stated, view]))
    (injective : Function.Injective (taggedLine a.model.interpretation root profile naturals claim))
    (paid : ∀ line, within (a.linePorts.map (·.operation))
      (hashAt a.model.interpretation install.admitted line) = true)
    (projected : ∀ line, (a.linePort.project
      ⟨hashAt a.model.interpretation install.admitted line, paid line⟩).val = ⟨line.toArray⟩)
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (table : (index : ByteArray ⊕ HashService.Asked a.hashes) → a.Cells.Range index)
    (valid : Occurrence a.model.interpretation g → Prop) [DecidablePred valid]
    (tests : Tests a.model.interpretation g test (a.fixedAt table) valid)
    (separate : Opening.Separate P ⟨fun q => table (.inr q)⟩ valid)
    (outcome : Except Ending (Val a.model.interpretation.carrier))
    (settled : simulateQ (settling a.model.interpretation (a.fixedAt table))
      (verifierProcess a.model.interpretation profile
        (lineDraw a.model.interpretation width capacity)
        (lineCell a.model.interpretation install.admitted root.data.toList
          (lineInput a.model.interpretation profile naturals claim given.1 given.2.1)) g test
        (meaning a.model.interpretation hearer naturals
          [encode a.model.interpretation.carrier claim given.2.1])
        (fun view => meaning a.model.interpretation decision naturals
          [encode a.model.interpretation.carrier claim given.2.1, view])
        given.2.2.1.data.toList) = orEnd outcome)
    (accepted : accepts outcome = true) :
    Tables.atTable table (wireProgram P
      (fun x => Hearing.through (stageReader a.model.interpretation profile g (kindAt x.2)) []
        ((P.compile (occurrenceFormat a.model.interpretation profile g exact)
          (taggedNames a.model.interpretation profile hearer decision naturals claim)).hearing x))
      (Line.ofInjective (taggedLine a.model.interpretation root profile naturals claim) injective)
      (slotDrawing a.model.interpretation width capacity)
      (taggedRead a.model.interpretation claim given)) = true := by
  classical
  obtain ⟨out, rfl⟩ : ∃ out, outcome = .ok out := by
    cases outcome with
    | ok out => exact ⟨out, rfl⟩
    | error which => cases which <;> cases accepted
  have framed : isChunked given.2.2.1.data.toList = true := by
    by_contra unframed
    unfold verifierProcess at settled
    rw [ite_eq_right unframed, CheckedEffects.settles_end] at settled
    cases congrArg exitAt settled
  have cells : ∀ before, simulateQ (settling a.model.interpretation (a.fixedAt table))
      (lineCell a.model.interpretation install.admitted root.data.toList
        (lineInput a.model.interpretation profile naturals claim given.1 given.2.1) before) =
      pure (table (.inl ⟨(addressCell root.data.toList
        (lineInput a.model.interpretation profile naturals claim given.1 given.2.1)
          before).toArray⟩)) := by
    intro before
    exact lineCell_settles a install.admitted paid projected table _ _ before
  have program : Effects.Only (CheckedEffects.allowed keys)
      (meaning a.model.interpretation hearer naturals
        [encode a.model.interpretation.carrier claim given.2.1] >>= fun view =>
        meaning a.model.interpretation decision naturals
          [encode a.model.interpretation.carrier claim given.2.1, view]) :=
    Effects.Only.bind ((hears _).mono (List.subset_append_left ..)) fun view =>
      (asks _ view).mono (List.subset_append_right ..)
  have answered := CheckedEffects.remaining (a.fixedAt table) tests _ program []
  obtain ⟨path, held, streamed⟩ := (verifierProcess_stream a.model.interpretation profile
    (lineDraw a.model.interpretation width capacity) _ _ g test (a.fixedAt table) cells _ _ _
    framed answered out).mp (by rw [settled]; exact rejecting_pure _)
  have reached := stream_advance _ _ _ _ _ _ _ _ _ streamed
  obtain ⟨heard, transcript, written, ended, passes⟩ := (checked_stage a.model.interpretation P
    ⟨fun q => table (.inr q)⟩ profile exact test (a.fixedAt table) valid tests separate canonical
    said hearer decision naturals claim given.2.1 keys (hears _) (asks _) path out).mp
    ⟨held, reached⟩
  have onWire := ((stage_reads a.model.interpretation profile g exact said canonical P hearer
    decision naturals claim kindAt kinds).2 given.2.1 path transcript).mpr ⟨heard, written, ended⟩
  have along := stream_along _ _ _ _ _ _ _ _ _ _ _ streamed onWire
  obtain ⟨messages, parsed⟩ := Option.isSome_iff_exists.mp ((isChunked_eq _).symm.trans framed)
  have written := chunkFrames.write_of_parse parsed
  rw [← written, (stream_write chunkFrames _ _ _).1] at along
  have checks := ((Rules.accepts_iff _ _ _ _ _ _ _).mp passes).1
  have input : taggedRead a.model.interpretation claim given =
      ((given.1.data.toList, given.2.1), some messages) := Prod.ext rfl parsed
  rw [input]
  exact wireProgram_atTable P _
    (Line.ofInjective (taggedLine a.model.interpretation root profile naturals claim) injective)
    (slotDrawing a.model.interpretation width capacity) _ messages table path transcript along
    checks

/-- **The premise of the entry at the verifier's wrapper**, at every submission and two caches. -/
theorem reads_of_wrapper {width capacity : Nat}
    (a : ServiceTable v ByteArray (QuodLibrary.Transport.Seed width capacity))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (assembled : a.assembly.valid = true)
    (apart : ∀ key ∈ a.served, Core.isInteraction key = false)
    (install : LineInstallation a.model.interpretation width capacity)
    {Payload : OracleLabel → Type} (g : Grounds)
    (P : Opening.Rules a.prim (ComOf a.model.interpretation g) Payload
      (QueryPosition a.model.interpretation) (AnswerOf a.model.interpretation)
      (EvidenceOf a.model.interpretation g))
    (profile : Nat) (exact) (canonical : a.model.interpretation.formats.canonical profile)
    (said : g.Said a.model.interpretation profile)
    (test : Occurrence a.model.interpretation g → Process a.model.interpretation Bool)
    (root : ByteArray) (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (kindAt : El a.model.interpretation.carrier claim →
      List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option OracleLabel))
    (kinds : (namesOf a.model.interpretation profile hearer decision naturals claim).KindsByPlace
      kindAt)
    (keys : List Key)
    (hears : ∀ stated, Effects.Only ([Core.coin.key, Core.receive.key] ++
      keys.map (.ofKind · .receive))
      (meaning a.model.interpretation hearer naturals
        [encode a.model.interpretation.carrier claim stated]))
    (asks : ∀ stated view, Effects.Only (keys.map (.ofKind · .query))
      (meaning a.model.interpretation decision naturals
        [encode a.model.interpretation.carrier claim stated, view]))
    (injective : Function.Injective (taggedLine a.model.interpretation root profile naturals claim))
    (paid : ∀ line, within (a.linePorts.map (·.operation))
      (hashAt a.model.interpretation install.admitted line) = true)
    (projected : ∀ line, (a.linePort.project
      ⟨hashAt a.model.interpretation install.admitted line, paid line⟩).val = ⟨line.toArray⟩)
    (decides : ∀ table : (index : ByteArray ⊕ HashService.Asked a.hashes) → a.Cells.Range index,
      ∃ (valid : Occurrence a.model.interpretation g → Prop) (_ : DecidablePred valid),
        Tests a.model.interpretation g test (a.fixedAt table) valid ∧
          Opening.Separate P ⟨fun q => table (.inr q)⟩ valid)
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (only : Effects.Only a.served
      (verifierProcess a.model.interpretation profile
        (lineDraw a.model.interpretation width capacity)
        (lineCell a.model.interpretation install.admitted root.data.toList
          (lineInput a.model.interpretation profile naturals claim given.1 given.2.1)) g test
        (meaning a.model.interpretation hearer naturals
          [encode a.model.interpretation.carrier claim given.2.1])
        (fun view => meaning a.model.interpretation decision naturals
          [encode a.model.interpretation.carrier claim given.2.1, view])
        given.2.2.1.data.toList))
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed width capacity).QueryCache)
    (hashCache : a.prim.QueryCache) :
    Pr{let accepted ← ((accepts <$> Execution.run a.model.services
        (verifierProcess a.model.interpretation profile
          (lineDraw a.model.interpretation width capacity)
          (lineCell a.model.interpretation install.admitted root.data.toList
            (lineInput a.model.interpretation profile naturals claim given.1 given.2.1)) g test
          (meaning a.model.interpretation hearer naturals
            [encode a.model.interpretation.carrier claim given.2.1])
          (fun view => meaning a.model.interpretation decision naturals
            [encode a.model.interpretation.carrier claim given.2.1, view])
          given.2.2.1.data.toList)).run' (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (wireAccepts P
        (fun x => Hearing.through (stageReader a.model.interpretation profile g (kindAt x.2)) []
          ((P.compile (occurrenceFormat a.model.interpretation profile g exact)
            (taggedNames a.model.interpretation profile hearer decision naturals claim)).hearing x))
        (Line.ofInjective (taggedLine a.model.interpretation root profile naturals claim) injective)
        (slotDrawing a.model.interpretation width capacity) a.prim.randomOracle
        (taggedRead a.model.interpretation claim given) lineCache hashCache)}[accepted = true] :=
  reads_of_tables (slotDrawing a.model.interpretation width capacity) a assembled apart P _ _ _
    only (taggedRead a.model.interpretation claim given)
    (fun table outcome settled accepted => by
      obtain ⟨valid, decidable, tests, separate⟩ := decides table
      exact verifier_at_table a install g P profile exact canonical said test root hearer decision
        naturals claim kindAt kinds keys hears asks injective paid projected given table valid
        tests separate outcome settled accepted)
    lineCache hashCache

/-- **The entry's premise at a verifier in hand**: a checked verifier whose interface is served,
and whose meaning at a submission is the wrapper's process, accepts at most as often as its proof
is accepted on the line of wire messages. -/
theorem reads_of_verifier {width capacity : Nat}
    (a : ServiceTable v ByteArray (QuodLibrary.Transport.Seed width capacity))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (assembled : a.assembly.valid = true)
    (apart : ∀ key ∈ a.served, Core.isInteraction key = false)
    (install : LineInstallation a.model.interpretation width capacity)
    {Payload : OracleLabel → Type} (g : Grounds)
    (P : Opening.Rules a.prim (ComOf a.model.interpretation g) Payload
      (QueryPosition a.model.interpretation) (AnswerOf a.model.interpretation)
      (EvidenceOf a.model.interpretation g))
    (profile : Nat) (exact) (canonical : a.model.interpretation.formats.canonical profile)
    (said : g.Said a.model.interpretation profile)
    (test : Occurrence a.model.interpretation g → Process a.model.interpretation Bool)
    (root : ByteArray) (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (kindAt : El a.model.interpretation.carrier claim →
      List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option OracleLabel))
    (kinds : (namesOf a.model.interpretation profile hearer decision naturals claim).KindsByPlace
      kindAt)
    (keys : List Key)
    (hears : ∀ stated, Effects.Only ([Core.coin.key, Core.receive.key] ++
      keys.map (.ofKind · .receive))
      (meaning a.model.interpretation hearer naturals
        [encode a.model.interpretation.carrier claim stated]))
    (asks : ∀ stated view, Effects.Only (keys.map (.ofKind · .query))
      (meaning a.model.interpretation decision naturals
        [encode a.model.interpretation.carrier claim stated, view]))
    (injective : Function.Injective (taggedLine a.model.interpretation root profile naturals claim))
    (paid : ∀ line, within (a.linePorts.map (·.operation))
      (hashAt a.model.interpretation install.admitted line) = true)
    (projected : ∀ line, (a.linePort.project
      ⟨hashAt a.model.interpretation install.admitted line, paid line⟩).val = ⟨line.toArray⟩)
    (decides : ∀ table : (index : ByteArray ⊕ HashService.Asked a.hashes) → a.Cells.Range index,
      ∃ (valid : Occurrence a.model.interpretation g → Prop) (_ : DecidablePred valid),
        Tests a.model.interpretation g test (a.fixedAt table) valid ∧
          Opening.Separate P ⟨fun q => table (.inr q)⟩ valid)
    (verify : Resolved) (outer : List Nat)
    (checked : verify.checked v false = true)
    (covered : verify.signature.interface.keys ⊆ a.served)
    (same : ∀ given : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes],
      meaning a.model.interpretation verify outer
        (encodeAll a.model.interpretation.carrier _ given) =
      (verifierProcess a.model.interpretation profile
          (lineDraw a.model.interpretation width capacity)
          (lineCell a.model.interpretation install.admitted root.data.toList
            (lineInput a.model.interpretation profile naturals claim given.1 given.2.1)) g test
          (meaning a.model.interpretation hearer naturals
            [encode a.model.interpretation.carrier claim given.2.1])
          (fun view => meaning a.model.interpretation decision naturals
            [encode a.model.interpretation.carrier claim given.2.1, view])
          given.2.2.1.data.toList))
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed width capacity).QueryCache)
    (hashCache : a.prim.QueryCache) :
    Pr{let accepted ← ((accepts <$> a.model.runs verify outer
        (encodeAll a.model.interpretation.carrier _ given)).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (wireAccepts P
        (fun x => Hearing.through (stageReader a.model.interpretation profile g (kindAt x.2)) []
          ((P.compile (occurrenceFormat a.model.interpretation profile g exact)
            (taggedNames a.model.interpretation profile hearer decision naturals claim)).hearing x))
        (Line.ofInjective (taggedLine a.model.interpretation root profile naturals claim) injective)
        (slotDrawing a.model.interpretation width capacity) a.prim.randomOracle
        (taggedRead a.model.interpretation claim given) lineCache hashCache)}[accepted = true] := by
  have only := (Effects.of_checked a.model.interpretation false verify checked outer
    (encodeAll a.model.interpretation.carrier _ given)).mono covered
  unfold Model.runs
  rw [same given] at only ⊢
  exact reads_of_wrapper a assembled apart install g P profile exact canonical said test root
    hearer decision naturals claim kindAt kinds keys hears asks injective paid projected decides
    given only lineCache hashCache


/-- **The entry's premise at the verifier's wrapper in hand**: checked, with its interface
served, over uses whose checks the test code decides at every table. -/
theorem reads_of_inHand {v : Vocabulary} {width capacity : Nat}
    (a : ServiceTable v ByteArray (QuodLibrary.Transport.Seed width capacity))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (assembled : a.assembly.valid = true)
    (apart : ∀ key ∈ a.served, Core.isInteraction key = false)
    (install : LineInstallation a.model.interpretation width capacity)
    (vocabulary : Vocabulary) (holds : v.holds vocabulary = true) (uses : List Use)
    {Payload : OracleLabel → Type}
    (P : Opening.Rules a.prim (ComOf a.model.interpretation (groundsOf uses)) Payload
      (QueryPosition a.model.interpretation) (AnswerOf a.model.interpretation)
      (EvidenceOf a.model.interpretation (groundsOf uses)))
    (profile : Nat)
    (exact : ∀ label (value : El a.model.interpretation.carrier
        ((groundsOf uses).occurrence (v := v) label)),
      chunkReader a.model.interpretation profile _
        (writeValue a.model.interpretation.formats profile _ value) = some value)
    (canonical : a.model.interpretation.formats.canonical profile)
    (said : (groundsOf uses).Said a.model.interpretation profile)
    (test : Occurrence a.model.interpretation (groundsOf uses) →
      Process a.model.interpretation Bool)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind)
    (setups : SetupsOf a.model.interpretation uses)
    (shares : ∀ entry ∈ withSetups a.model.interpretation setups,
      CheckShare a.model.interpretation (groundsOf uses) test entry.1 entry.2)
    (root : ByteArray) (hearer decision reader : Resolved) (naturals : List Nat)
    (families : List Ty) (claim : GroundTy)
    (typed : (families.map (Ty.family naturals [] [])).head? = some fun _ => claim)
    (kindAt : El a.model.interpretation.carrier claim →
      List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option OracleLabel))
    (kinds : (namesOf a.model.interpretation profile hearer decision naturals claim).KindsByPlace
      kindAt)
    (hears : ∀ stated, Effects.Only ([Core.coin.key, Core.receive.key] ++
      uses.map (.ofKind ·.kind.key .receive))
      (meaning a.model.interpretation hearer naturals [stated]))
    (asks : ∀ stated view, Effects.Only (uses.map (.ofKind ·.kind.key .query))
      (meaning a.model.interpretation decision naturals [stated, view]))
    (carried : ∀ stated : El a.model.interpretation.carrier claim,
      meaning a.model.interpretation reader naturals
        [encode a.model.interpretation.carrier claim stated] =
      pure (setupsValue a.model.interpretation setups))
    (injective : Function.Injective (taggedLine a.model.interpretation root profile naturals claim))
    (paid : ∀ line, within (a.linePorts.map (·.operation))
      (hashAt a.model.interpretation install.admitted line) = true)
    (projected : ∀ line, (a.linePort.project
      ⟨hashAt a.model.interpretation install.admitted line, paid line⟩).val = ⟨line.toArray⟩)
    (decides : ∀ table : (index : ByteArray ⊕ HashService.Asked a.hashes) → a.Cells.Range index,
      ∃ (valid : Occurrence a.model.interpretation (groundsOf uses) → Prop)
        (_ : DecidablePred valid),
        Tests a.model.interpretation (groundsOf uses) test (a.fixedAt table) valid ∧
          Opening.Separate P ⟨fun q => table (.inr q)⟩ valid)
    (checked : (verifierInHand vocabulary uses root profile width capacity hearer decision reader
      naturals.length families).checked v false = true)
    (covered : (verifierInHand vocabulary uses root profile width capacity hearer decision reader
      naturals.length families).signature.interface.keys ⊆ a.served)
    (given : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed width capacity).QueryCache)
    (hashCache : a.prim.QueryCache) :
    Pr{let accepted ← ((accepts <$> a.model.runs (verifierInHand vocabulary uses root profile
        width capacity hearer decision reader naturals.length families) naturals
        (encodeAll a.model.interpretation.carrier _ given)).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (wireAccepts P
        (fun x => Hearing.through (stageReader a.model.interpretation profile (groundsOf uses)
            (kindAt x.2)) []
          ((P.compile (occurrenceFormat a.model.interpretation profile (groundsOf uses) exact)
            (taggedNames a.model.interpretation profile hearer decision naturals claim)).hearing x))
        (Line.ofInjective (taggedLine a.model.interpretation root profile naturals claim) injective)
        (slotDrawing a.model.interpretation width capacity) a.prim.randomOracle
        (taggedRead a.model.interpretation claim given) lineCache hashCache)}[accepted = true] :=
  reads_of_verifier a assembled apart install (groundsOf uses) P profile exact canonical said test
    root hearer decision naturals claim kindAt kinds (uses.map (·.kind.key))
    (fun stated => by simpa [List.map_map, Function.comp_def] using hears _)
    (fun stated view => by simpa [List.map_map, Function.comp_def] using asks _ view)
    injective paid projected decides _ naturals checked covered
    (fun given => verifierInHand_process a.model.interpretation install vocabulary holds uses test
      serves declared setups shares root profile hearer decision naturals families claim typed
      hears asks given reader (carried given.2.1))
    given lineCache hashCache

end QuodLibrary.Transport

end
