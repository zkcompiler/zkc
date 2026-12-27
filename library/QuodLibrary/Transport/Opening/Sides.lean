module

public import Demonstrandum.Bridge.Opening.CommittingReaches
public import Demonstrandum.Bridge.Opening.CommittingSamples
public import Demonstrandum.Bridge.Opening.WriterRecord
public import Demonstrandum.Bridge.World.Sampled
public import Demonstrandum.Theory.Opening.Completeness
public import QuodLibrary.Transport.Complete
public import QuodLibrary.Transport.Opening.Reads

/-!
# The two sides of the wrappers at one table

The sender's wrapper writes a proof and the verifier's wrapper reads it. This module follows an
honest proof from one side to the other at one table: every cell of the line and every answer of
the hashes fixed.

**The verifier** (`verifier_returns`). Where the compiled hearing ends along a path at a
transcript that the compiled decision accepts at a value, and every coin of the path, written as
the wire, is the line's draw at the seed of the chunks heard before it, the verifier's wrapper on
the frames of the path's chunks returns that value. It is the comparison of the verifier
(`verifier_at_table`) read from the theory to the code: the stream of a path's frames
(`Demonstrandum.stream_of_path`) and the equivalence of the checked stage (`checked_stage`).

**Both sides** (`sides_return`). Under the premise of an author, that against every chooser of
coins the speaker at names ends the ideal hearing at a transcript that the ideal decision gives
a value at, and where the slots permit the coins: the sender's wrapper writes chunks, and the
verifier's wrapper on their frames returns a value. The coins are chosen as the line draws them
along the wire; the theory's prover then speaks in two parts (`Opening.speaking_parts`), the code
that commits says the same wire (`committing_reaches`), the writer writes it
(`Saying.writer_said`), and the verifier reads it back.

**The model's run.** The honest run of a model at the two wrappers is one run: the sender's
theory and then the verifier on the proof written (`honest_of_sides`). The sender read at a tape
is the sender over the speaker read at the tape (`sender_resolved`), and a run at the services
of a table is the process settled at some table of its cells (`settles_of_run`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment

variable {v : Vocabulary} {I : Interpretation v}

/-! ## The verifier at a table -/

/-- **The verifier's wrapper returns what the compiled decision accepts**, on the frames of a
path whose coins are the line's draws. -/
theorem verifier_returns {width capacity : Nat} {ι : Type} {prim : OracleSpec.{0, 0} ι}
    {g : Grounds} {Payload : OracleLabel → Type}
    (P : Opening.Rules prim (ComOf I g) Payload (QueryPosition I) (AnswerOf I) (EvidenceOf I g))
    (answers : QueryImpl prim Id) (profile : Nat) (exact)
    (test : Occurrence I g → Process I Bool) (fixed) (valid : Occurrence I g → Prop)
    [DecidablePred valid] (tests : Tests I g test fixed valid)
    (separate : Opening.Separate P answers valid)
    (canonical : I.formats.canonical profile) (said : g.Said I profile)
    (cell : List (List UInt8) → Process I (Seed width capacity))
    (seeds : List (List UInt8) → Seed width capacity)
    (cells : ∀ before, simulateQ (settling I fixed) (cell before) = pure (seeds before))
    (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (stated : El I.carrier claim) (keys : List Key)
    (hears : Effects.Only ([Core.coin.key, Core.receive.key] ++ keys.map (.ofKind · .receive))
      (meaning I hearer naturals [encode I.carrier claim stated]))
    (asks : ∀ view, Effects.Only (keys.map (.ofKind · .query))
      (meaning I decision naturals [encode I.carrier claim stated, view]))
    (path) (transcript) (out : Val I.carrier)
    (reached : ((P.compile (occurrenceFormat I profile g exact)
      (namesOf I profile hearer decision naturals claim)).hearing stated).advance path =
        some (.done transcript))
    (accepted : ((P.compile (occurrenceFormat I profile g exact)
      (namesOf I profile hearer decision naturals claim)).answered answers).accepts stated
        transcript out)
    (hits : ∀ more type value rest,
      Path.mapHeard (wireOf I profile g) path = more ++ .coin type value :: rest →
        lineDraw I width capacity (Path.coinsSince more) type (seeds (Path.messages more)) =
          some value) :
    rejecting (simulateQ (settling I fixed)
      (verifierProcess I profile (lineDraw I width capacity) cell g test
        (meaning I hearer naturals [encode I.carrier claim stated])
        (fun view => meaning I decision naturals [encode I.carrier claim stated, view])
        (chunkFrames.write (Path.messages (Path.mapHeard (wireOf I profile g) path))))) =
      pure out := by
  classical
  have framed : QuodLibrary.Transport.isChunked (chunkFrames.write
      (Path.messages (Path.mapHeard (wireOf I profile g) path))) = true := by
    rw [QuodLibrary.Transport.isChunked_eq, chunkFrames.parse_write]
    rfl
  have program : Effects.Only (CheckedEffects.allowed keys)
      (meaning I hearer naturals [encode I.carrier claim stated] >>= fun view =>
        meaning I decision naturals [encode I.carrier claim stated, view]) :=
    Effects.Only.bind (hears.mono (List.subset_append_left ..)) fun view =>
      (asks view).mono (List.subset_append_right ..)
  have answered := CheckedEffects.remaining fixed tests _ program []
  obtain ⟨table, checked⟩ := (checked_stage I P answers profile exact test fixed valid tests
    separate canonical said hearer decision naturals claim stated keys hears asks
    (Path.mapHeard (wireOf I profile g) path) out).mpr ⟨path, transcript, rfl, reached, accepted⟩
  exact (verifierProcess_stream I profile (lineDraw I width capacity) cell seeds g test fixed
    cells _ _ _ framed answered out).mpr ⟨_, table,
      stream_of_path _ seeds chunkFrames _ _ _ checked hits⟩

/-! ## The two sides at a table -/

/-- **The verifier's wrapper returns a value on what the sender's wrapper writes**, at one
table, under the premise of the author and the slots. -/
theorem sides_return {width capacity : Nat} [∀ type, SampleableType (CoinOf I type)]
    {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds} {keeps : OracleLabel → GroundTy}
    (P : Opening.Rules prim (ComOf I g) (SentOf I g) (QueryPosition I) (AnswerOf I)
      (EvidenceOf I g))
    (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g))
    (keptAs : ∀ label, g.serves label = true → A.Kept label → KeptOf I keeps label)
    (opens : Opening.Opens P A)
    (reads : ∀ label payload index, P.read label payload index = I.read label payload.val index)
    (profile : Nat)
    (exact : ∀ label (value : El I.carrier (g.occurrence (v := v) label)),
      chunkReader I profile _ (writeValue I.formats profile _ value) = some value)
    (canonical : I.formats.canonical profile) (said : g.Said I profile)
    (test : Occurrence I g → Process I Bool) (programs : Programs I g keeps)
    (fixed : (op : Operation I) → Option (El I.carrier op.reply))
    (answers : QueryImpl prim Id) (valid : Occurrence I g → Prop) [DecidablePred valid]
    (tests : Tests I g test fixed valid) (separate : Opening.Separate P answers valid)
    (commits : Commits I g programs A keptAs fixed answers)
    (cell : List (List UInt8) → Process I (Seed width capacity))
    (seeds : List (List UInt8) → Seed width capacity)
    (cells : ∀ before, simulateQ (settling I fixed) (cell before) = pure (seeds before))
    (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (stated : El I.carrier claim) (speaking : Process I (Val I.carrier)) (keys : List Key)
    (own : List OperationKey) (local_ : own.all Apart = true)
    (hears : Effects.Only ([Core.coin.key, Core.receive.key] ++ keys.map (.ofKind · .receive))
      (meaning I hearer naturals [encode I.carrier claim stated]))
    (asks : ∀ view, Effects.Only (keys.map (.ofKind · .query))
      (meaning I decision naturals [encode I.carrier claim stated, view]))
    (speaks : Effects.Only ([Core.send.key, Core.getCoin.key] ++ keys.map (.ofKind · .send) ++ own)
      speaking)
    (passes : ∀ choose : Path (Heard (List UInt8) OracleLabel (ComOf I g)) (CoinTypeOf v)
        (CoinOf I) → (type : CoinTypeOf v) → CoinOf I type,
      ∃ output, Ends
        (((namesOf I profile hearer decision naturals claim).over
          (Provider.Unsalted (SentOf I g))).hearing stated)
        (fun transcript view => view = transcript.1 ∧
          ((namesOf I profile hearer decision naturals claim).ideal
            (fun _ => Unit) P.read).accepts stated transcript output)
        (Speaking.said (fixedAll I fixed)
          (fun path type => some (choose (Path.mapHeard
            (Heard.mapHandle (A.root answers)) path) type))
          ((·.1) <$> (simulateQ (speakingNames I g profile)
            (givenView I <$> speaking)).run 0) []))
    (permits : ((namesOf I profile hearer decision naturals claim).hearing stated).permits
      (fun type => slotSupports I width type = true) capacity) :
    ∃ result messages block out,
      simulateQ (settling I fixed)
        ((simulateQ (lineWriter I profile (lineDraw I width capacity) cell)
          ((·.1) <$> (simulateQ (committing I g programs) (speaking >>= fun result =>
            meaning I decision naturals [encode I.carrier claim stated,
              givenView I result])).run [])).run ⟨[], none⟩) =
          pure (result, ⟨messages, block⟩) ∧
      rejecting (simulateQ (settling I fixed)
        (verifierProcess I profile (lineDraw I width capacity) cell g test
          (meaning I hearer naturals [encode I.carrier claim stated])
          (fun view => meaning I decision naturals [encode I.carrier claim stated, view])
          (chunkFrames.write messages))) = pure out := by
  classical
  let way := wireOf I profile g
  let drawOn : Path (List UInt8) (CoinTypeOf v) (CoinOf I) → (type : CoinTypeOf v) →
      Option (CoinOf I type) := fun wire type =>
    lineDraw I width capacity (Path.coinsSince wire) type (seeds (Path.messages wire))
  let total : Path (List UInt8) (CoinTypeOf v) (CoinOf I) → (type : CoinTypeOf v) →
      Option (CoinOf I type) := fun wire type =>
    some ((drawOn wire type).getD Classical.ofNonempty)
  let choose : Path (Heard (List UInt8) OracleLabel (ComOf I g)) (CoinTypeOf v) (CoinOf I) →
      (type : CoinTypeOf v) → CoinOf I type := fun path type =>
    (drawOn (Path.mapHeard way path) type).getD Classical.ofNonempty
  obtain ⟨output, ended⟩ := passes choose
  obtain ⟨kept, before, path, transcript, first, second, reached, accepted⟩ :=
    speaking_parts P A (occurrenceFormat I profile g exact)
      (namesOf I profile hearer decision naturals claim) opens answers _ (fixedAll I fixed)
      stated output choose ended
  obtain ⟨table, code⟩ := committing_reaches P A keptAs profile exact said programs fixed answers
    reads commits total hearer decision naturals claim stated (givenView I <$> speaking) keys own
    local_ (speaks.map _) asks kept before path output first second
  have slots := compiled_permits (g := g) P profile exact hearer decision naturals claim stated _ _
    permits
  have hits : ∀ more type value rest, Path.mapHeard way path = more ++ .coin type value :: rest →
      drawOn more type = some value := by
    intro more type value rest split
    obtain ⟨after, extended, coins⟩ := Speaking.said_chosen_coins (fixedAll I fixed)
      (fun wire type => (drawOn wire type).getD Classical.ofNonempty) _ [] code
    have chosen := coins more type value rest (by rw [← split]; simpa using extended.symm)
    obtain ⟨front, back, whole, mapped, -⟩ :=
      Path.mapHeard_split way path more type value rest split
    have drew := Hearing.slotDraw_isSome I slots (after := .done transcript)
      (by rw [← whole]; exact reached) (seeds (Path.messages more))
    rw [← Path.coinsSince_mapHeard way front, mapped] at drew
    obtain ⟨drawn, found⟩ := Option.isSome_iff_exists.mp drew
    have same : drawOn more type = some drawn := found
    rw [List.nil_append] at chosen
    rw [chosen, same]
    rfl
  have drawn : Speaking.said (fixedAll I fixed) drawOn (simulateQ (speakingChunks I profile)
      ((simulateQ (committing I g programs) ((givenView I <$> speaking) >>= fun view =>
        meaning I decision naturals [encode I.carrier claim stated, view])).run [])) [] =
      some ((output, table), Path.mapHeard way path) := by
    refine Speaking.said_congr (fixedAll I fixed) drawOn total _ [] code
      fun more type value rest split => ?_
    rw [List.nil_append] at split ⊢
    simp only [total, hits more type value rest split, Option.getD_some]
  have joined : (speaking >>= fun result => meaning I decision naturals
      [encode I.carrier claim stated, givenView I result]) =
      ((givenView I <$> speaking) >>= fun view =>
        meaning I decision naturals [encode I.carrier claim stated, view]) := by
    rw [bind_map_left]
  obtain ⟨block, wrote⟩ := Saying.writer_said profile (lineDraw I width capacity) cell seeds fixed
    cells
    commits.quiet ((·.1) <$> (simulateQ (committing I g programs)
      ((givenView I <$> speaking) >>= fun view =>
        meaning I decision naturals [encode I.carrier claim stated, view])).run [])
    output (Path.mapHeard way path) (by
      rw [simulateQ_map, Speaking.said_map]
      erw [drawn]
      rfl)
  refine ⟨output, Path.messages (Path.mapHeard way path), block, output, ?_, ?_⟩
  · rw [joined]
    exact wrote
  · exact verifier_returns P answers profile exact test fixed valid tests separate canonical said
      cell seeds cells hearer decision naturals claim stated keys hears asks path transcript
      output reached accepted hits

/-! ## The model's run -/

section Model

variable {width capacity : Nat}

/-- **The honest run is the sender's theory and then the verifier on its proof**, where the
prover's program is the line's sender over a body and the verifier's program reads the proof. -/
theorem honest_of_sides (model : Model v) (profile : Nat)
    (admitted : admits v (hash width capacity) [] [] = true) (root input : List UInt8)
    (verify prove : Resolved) (naturals : List Nat)
    (leading : List (Val model.interpretation.carrier)) (known : Val model.interpretation.carrier)
    (body : Process model.interpretation (Val model.interpretation.carrier))
    (reading : List UInt8 → Process model.interpretation (Val model.interpretation.carrier))
    (sender : meaning model.interpretation prove naturals (leading ++ [known]) =
      senderProcess model.interpretation profile admitted root input body)
    (verifier : ∀ proof : List UInt8, meaning model.interpretation verify naturals
      (leading ++ [encode model.interpretation.carrier .bytes ⟨proof.toArray⟩]) = reading proof) :
    model.honest verify prove naturals .bytes leading known =
      accepts <$> Execution.run model.services
        ((simulateQ (senderTheory model.interpretation profile admitted root input) body).run
          ⟨[], none⟩ >>= fun ended => reading ended.2.proof) := by
  unfold Model.honest Model.runsAt Model.runs
  erw [sender]
  unfold senderProcess
  rw [map_eq_bind_pure_comp, Execution.run_bind, Execution.run_bind]
  erw [map_bind]
  simp only [map_bind]
  erw [bind_assoc]
  refine bind_congr fun result => ?_
  rcases result with which | ended
  · erw [pure_bind, map_pure]
    cases which <;> rfl
  · dsimp only
    erw [Function.comp_apply, Execution.run_pure, pure_bind]
    exact congrArg (fun process => accepts <$> Execution.run model.services process)
      (verifier ended.2.proof)

/-- **The sender at a tape.** The line's sender over a speaker and then a decision under the
handler that commits, read at a tape, is the sender over the speaker read at the tape, where the
programs of the commitments ask no sample and the decision takes none. -/
theorem sender_resolved (profile : Nat) (admitted : admits v (hash width capacity) [] [] = true)
    (root input : List UInt8) (g : Grounds) {keeps : OracleLabel → GroundTy}
    (programs : Programs I g keeps)
    (keys : List OperationKey) (apart : Core.sample.key ∉ keys)
    (commits : ∀ label payload, Effects.Only keys (programs.commit label payload))
    (presents : ∀ label payload kept index,
      Effects.Only keys (programs.present label payload kept index))
    (speaking : Process I (Val I.carrier)) (deciding : Val I.carrier → Process I (Val I.carrier))
    (calm : ∀ result, Untaken (deciding result)) (tape : Tape I) :
    resolved I tape ((simulateQ (senderTheory I profile admitted root input)
        ((·.1) <$> (simulateQ (committing I g programs) (speaking >>= deciding)).run [])).run
          ⟨[], none⟩) =
      (simulateQ (senderTheory I profile admitted root input)
        ((·.1) <$> (simulateQ (committing I g programs)
          (resolved I tape speaking >>= deciding)).run [])).run ⟨[], none⟩ := by
  rw [lineWriter_resolved profile _ _ QuodLibrary.Transport.sample_apart
    (fun said => (only_perform _).map _) _ ⟨[], none⟩ tape]
  congr 2
  have lifted : ∀ value : Val I.carrier × Handles OracleLabel (SavedOf I g keeps),
      Untaken ((pure ∘ fun x : Val I.carrier × Handles OracleLabel (SavedOf I g keeps) => x.1)
        value : Process I (Val I.carrier)) :=
    fun _ => Untaken.of_only (keys := []) (by simp) .done
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, resolved_then _ lifted tape,
    committing_resolved g programs apart commits presents _ [] tape,
    resolved_then speaking calm tape]

/-- **A run at the table's services is the process settled at some table of its cells.** -/
theorem settles_of_run (a : ServiceTable v ByteArray (QuodLibrary.Transport.Seed width capacity))
    (valid : a.assembly.valid = true)
    (apart : ∀ key ∈ a.served, Core.isInteraction key = false) {α : Type}
    (p : Process a.model.interpretation α) (only : Effects.Only a.served p)
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed width capacity).QueryCache)
    (hashCache : a.prim.QueryCache) :
    ∀ outcome ∈ support ((Execution.run a.model.services p).run' (a.state lineCache hashCache)),
      ∃ table, simulateQ (settling a.model.interpretation (a.fixedAt table)) p =
        orEnd outcome := by
  intro outcome member
  rw [a.run_overCells valid p only] at member
  obtain ⟨table, -, same⟩ := Tables.outcome_table _ _ outcome member
  exact ⟨table, by rw [a.settled_overCells apart p only table, same]⟩

end Model

end QuodLibrary.Transport

end
