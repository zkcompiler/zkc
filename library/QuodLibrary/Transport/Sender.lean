module

public import QuodLibrary.Transport.Law
import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Semantics.Format

/-!
# The law of the sender of the line

The sender (`QuodLibrary.Transport.lineSender`) is the prover that the line's reader gives: of a
tag, a claim and a witness, it starts the line as the verifier's wrapper does (the statements
`lineStart` are the wrapper's), runs the speaking group's program under the package of the
sender, and gives the bytes said. The package's `getCoin` is the line package's `coin`
(`coinBody`): a block opens with one hash of the line of what was said, and the coin is read
from the next slot by the same decoder; its `send` appends to the line the frame of the chunk
of the value in the format of its type, the frame that `receive` appends where it hears that
chunk. So one writer of the line and one decoder serve the two sides.

Its law is the form of the wrapper's (`lineInstance_process`), with the writer of a proof of the
bridge (`Demonstrandum.lineWriter`) as its theory in place of the reader: the run of the sender
in hand is the speaking group's program run under the writer at the cell of the root and the
input, from nothing said, and the proof is the frames of what was said (`senderProcess`). The
law of the package (`senderSimulates`) is that the writer simulates it, through the projection
of the writer's state to the package's (`senderState`: the frames of what was said, the cell of
the root, the input and what was said, the block), from the steps of `send` (`send_step`) and
`getCoin` (`getCoin_step`, whose body is the line package's `coin`, `coinBody_eval`). With the
wrapper's equation and the law of the theory that the reader at a cell hears back, chunk by
chunk and coin by coin, what the writer at that cell said (`Demonstrandum.writer_of_chooser`,
`Demonstrandum.reader_of_path`), it gives the law of the two sides: the wrapper's run on the
sender's proof is the decision at the transcript of the honest run whose coins are drawn from
the hash of the line (`QuodLibrary.Transport.lineSides`, `QuodLibrary.Transport.sidesAt_returns`).

SKELETON: real.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v)

/-- The writer of a proof at the cell of a root and an input: the theory of the package of the
sender, as `lineTheory` is of the line package. -/
abbrev senderTheory {width capacity : Nat} (profile : Nat)
    (admitted : admits v (hash width capacity) [] [] = true) (root input : List UInt8) :=
  lineWriter I profile (lineDraw I width capacity) (lineCell I admitted root input)

/-- The theory's side of the sender's run: the speaking group's program run under the writer at
the root and the input, from nothing said and a closed block; the bytes of the proof are the
frames of what was said. -/
def senderProcess {width capacity : Nat} (profile : Nat)
    (admitted : admits v (hash width capacity) [] [] = true) (root input : List UInt8)
    (speaking : Process I (Val I.carrier)) : Process I (Val I.carrier) :=
  (fun ended => Val.bytes ⟨ended.2.proof.toArray⟩) <$>
    (simulateQ (senderTheory I profile admitted root input) speaking).run ⟨[], none⟩

/-- The package of the sender installed at a profile. -/
def senderHandler (width capacity profile : Nat) :
    Except Ending (QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)) :=
  evalPackage I ⟨[], [], []⟩ (senderPackage width capacity) [profile] []

/-- The package's state that a writer's state stands for: the frames of what was said, the cell
of the root, the input and what was said, and the block. -/
def senderState (width capacity : Nat) (root input : List UInt8)
    (state : WriterState (Seed width capacity)) : Val I.carrier :=
  .tuple [.bytes ⟨state.proof.toArray⟩, .bytes ⟨(addressCell root input state.said).toArray⟩,
    blockValue I width capacity state.block]

end

public section

variable {v : Vocabulary} {I : Interpretation v} {width capacity : Nat}

/-- The frames of what was said, with one chunk more, are the frames before and its frame. -/
private theorem write_append (said : List (List UInt8)) (chunk : List UInt8) :
    chunkFrames.write (said ++ [chunk]) = chunkFrames.write said ++ chunkFrames.frame chunk := by
  induction said with
  | nil => simp [Frames.write]
  | cons message rest ih => simp [Frames.write, ih]

/-- An installation installs the package of the sender at every profile. -/
theorem LineInstallation.installsSender (install : LineInstallation I width capacity)
    (profile : Nat) : ∃ handler, senderHandler I width capacity profile = .ok handler := by
  have cond : (v.holds (senderPackage width capacity).vocabulary &&
      [profile].length == (senderPackage width capacity).naturals &&
      ([] : List (Val I.carrier)).length == (senderPackage width capacity).parameters.length) =
        true := by
    simp [install.holds, senderPackage]
  unfold senderHandler evalPackage
  simp only [cond, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- The writer's step at `send`, at any type and from any state, is the package's. -/
theorem send_step (install : LineInstallation I width capacity) {profile : Nat}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (installed : senderHandler I width capacity profile = .ok handler) (root input : List UInt8)
    (operation : Operation I) (sends : operation.declaration.key = Core.send.key)
    (state : WriterState (Seed width capacity)) :
    Prod.map id (senderState I width capacity root input) <$>
        (senderTheory I profile install.admitted root input (.inl operation)).run state =
      (underPackage I handler (.inl operation)).run
        (senderState I width capacity root input state) := by
  rw [lineWriter_send profile _ _ operation sends state]
  unfold senderHandler evalPackage at installed
  split at installed
  · cases installed
    obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
    have same := declaration_of_key Core.send declaration naturals types admitted rfl
      (by simp only at sends; simp [sends])
    subst same
    have counts := admitted
    simp only [admits, Bool.and_eq_true, beq_iff_eq] at counts
    have noNaturals : naturals = [] := List.eq_nil_of_length_eq_zero counts.1.1.2
    have one := length_of_admitsTypes _ _ counts.1.2
    obtain ⟨type, rfl⟩ : ∃ type, types = [type] := by
      match types, one with
      | [type], _ => exact ⟨type, rfl⟩
    subst noNaturals
    have found : (senderPackage width capacity).body? Core.send.key =
        some (sendBody width capacity) := by
      simp [Package.body?, senderPackage]
    simp only [underPackage, QueryImpl.add_apply_inl, StateT.run_mk, found]
    obtain ⟨value, ⟨⟩⟩ := arguments
    have chunkIs : sentChunk I profile
        (⟨Core.send, [], [type], admitted, (value, PUnit.unit)⟩ : Operation I) =
          some (writeValue I.formats profile type value) := by
      unfold sentChunk
      exact congrArg (Option.map _) (decode_encode _ _ _)
    show _ = (evalBody I ⟨[fun _ => type], [], []⟩ [profile] (sendBody width capacity) []
        [encode I.carrier type value, senderState I width capacity root input state] >>=
          fun result => match result with
          | .tuple [next, reply] =>
            (fun value => (value, next)) <$> orEnd (inScope (decode I.carrier
              (⟨Core.send, [], [type], admitted, (value, PUnit.unit)⟩ : Operation I).reply reply))
          | _ => exit .fault)
    rw [chunkIs]
    obtain ⟨said, block⟩ := state
    have nilMapM : List.mapM (sized [profile] []) [] =
        (Except.ok [] : Except Ending (List Nat)) := rfl
    simp only [sendBody, evalBody_mk, evalStatements_cons, evalStatements_nil,
      evalStatement_compute, evalExpression, senderState, orEnd, inScope,
      List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind, valuesAt, List.map,
      sized_profile, Bytes.ok_bind, noStatics, nilMapM]
    rw [show I.apply Core.formatWrite.key ⟨[profile], [Ty.family [profile] [fun _ => type] []
        Core.T]⟩ [encode I.carrier type value] = _ from
      I.apply_formatWrite profile (Ty.family [profile] [fun _ => type] [] Core.T) value]
    simp only [pure_bind, apply_formatWrite_bytes, I.apply_bytesConcat, Functor.map,
      Except.map, WriterState.proof]
    cases decode I.carrier
        (⟨Core.send, [], [type], admitted, (value, PUnit.unit)⟩ : Operation I).reply
        (Val.tuple []) with
    | none =>
      exact (map_exit I _ _).trans (map_exit I _ _).symm
    | some reply =>
      have written : senderState I width capacity root input
          ⟨said ++ [writeValue I.formats profile type value], none⟩ =
            .tuple [.bytes ⟨(chunkFrames.write said ++ chunkFrames.frame
              (writeValue I.formats profile type value)).toArray⟩,
              .bytes ⟨(addressCell root input said ++ chunkFrames.frame
                (writeValue I.formats profile type value)).toArray⟩, .inject 0 (.tuple [])] := by
        simp only [senderState, WriterState.proof, write_append, addressCell_append, blockValue]
      show (pure (Prod.map id (senderState I width capacity root input)
        (reply, ⟨said ++ [writeValue I.formats profile type value], none⟩)) : Process I _) = _
      rw [Prod.map, id, written]
      rfl
  · cases installed

/-- The writer's step at `getCoin`, at any coin type and from any state, is the package's: the
body of `getCoin` is the line package's `coin` (`coinBody_eval`), with the bytes said in place of
the bytes left, and the writer opens a block with the cell at what was said as the reader does
with the chunks heard. -/
theorem getCoin_step (install : LineInstallation I width capacity) {profile : Nat}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (installed : senderHandler I width capacity profile = .ok handler) (root input : List UInt8)
    (operation : Operation I) (hears : operation.declaration.key = Core.getCoin.key)
    (state : WriterState (Seed width capacity)) :
    Prod.map id (senderState I width capacity root input) <$>
        (senderTheory I profile install.admitted root input (.inl operation)).run state =
      (underPackage I handler (.inl operation)).run
        (senderState I width capacity root input state) := by
  rw [lineWriter_getCoin profile _ _ operation hears state]
  unfold senderHandler evalPackage at installed
  split at installed
  · cases installed
    obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
    have same := declaration_of_key Core.getCoin declaration naturals types admitted rfl
      (by simp only at hears; simp [hears])
    subst same
    have counts := admitted
    simp only [admits, Bool.and_eq_true, beq_iff_eq] at counts
    have noNaturals : naturals = [] := List.eq_nil_of_length_eq_zero counts.1.1.2
    have one := length_of_admitsTypes _ _ counts.1.2
    obtain ⟨type, rfl⟩ : ∃ type, types = [type] := by
      match types, one with
      | [type], _ => exact ⟨type, rfl⟩
    subst noNaturals
    have found : (senderPackage width capacity).body? Core.getCoin.key =
        some (coinBody width capacity) := by
      have apart : (Core.send.key = Core.getCoin.key) = False := eq_false (by decide)
      simp [Package.body?, senderPackage, apart]
    simp only [underPackage, QueryImpl.add_apply_inl, StateT.run_mk, found]
    show _ = (evalBody I ⟨[fun _ => type], [], []⟩ [profile] (coinBody width capacity) []
        [senderState I width capacity root input state] >>= fun result => match result with
          | .tuple [next, reply] =>
            (fun value => (value, next)) <$> orEnd (inScope (decode I.carrier type reply))
          | _ => exit .fault)
    have coin : GroundTy.isCoin v.coinType type = true :=
      isCoin_coinOf Core.getCoin [] [type] rfl admitted
    obtain ⟨said, block⟩ := state
    rw [senderState, coinBody_eval install profile root input type coin]
    rw [map_bind, bind_assoc]
    refine bind_congr fun opened => ?_
    have decoded : ∀ value, decode I.carrier type (encode I.carrier type value) = some value :=
      fun value => decode_encode _ _ _
    split
    · rename_i drawn
      have drawn' : drawAt I (lineDraw I width capacity) opened.2 type opened.1 = none := drawn
      simp only [drawn', exit_bind]
      exact map_exit I _ _
    · rename_i value drawn
      have drawn' : drawAt I (lineDraw I width capacity) opened.2 type opened.1 = some value :=
        drawn
      simp only [drawn', pure_bind]
      erw [decoded]
      rfl
  · cases installed

/-- The law of the package of the sender: the writer at a root and an input simulates it. -/
theorem senderSimulates (install : LineInstallation I width capacity) {profile : Nat}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (installed : senderHandler I width capacity profile = .ok handler) (root input : List UInt8) :
    Simulates (underPackage I handler) (senderTheory I profile install.admitted root input)
      (senderState I width capacity root input) where
  step query state := by
    rcases query with operation | which
    · by_cases sends : operation.declaration.key = Core.send.key
      · exact send_step install installed root input operation sends state
      by_cases hears : operation.declaration.key = Core.getCoin.key
      · exact getCoin_step install installed root input operation hears state
      have body : (senderPackage width capacity).body? operation.declaration.key = none := by
        simp only [Package.body?, senderPackage]
        simp [Ne.symm sends, Ne.symm hears]
      unfold senderHandler evalPackage at installed
      split at installed
      · cases installed
        change Prod.map id (senderState I width capacity root input) <$>
            ((lineWriter I profile (lineDraw I width capacity)
              (lineCell I install.admitted root input) (.inl operation)).run state) =
            (match (senderPackage width capacity).body? operation.declaration.key with
              | none => (·, senderState I width capacity root input state) <$>
                perform operation
              | some _ => _)
        rw [body]
        simp only [lineWriter, StateT.run_mk, sends, hears, ite_false]
        rfl
      · cases installed
    · simp only [lineWriter, underPackage, StateT.run_monadLift, map_bind, map_pure]
      rfl

/-- The sizes of the speaker's slot at the instance's naturals: the naturals, and then the
addresses of the roles. -/
private theorem sized_speaker (naturals : List Nat) (roles : Nat) :
    ((List.range naturals.length).map Size.parameter ++
        (List.range roles).map Size.literal).mapM (sized naturals []) =
      .ok (naturals ++ List.range roles) := by
  have literals : ∀ values : List Nat,
      (values.map Size.literal).mapM (sized naturals []) = .ok values := by
    intro values
    induction values with
    | nil => rfl
    | cons value rest ih =>
      simp only [List.map_cons, List.mapM_cons, sized_literal, ih]
      rfl
  rw [List.mapM_append, sized_parameters, literals]
  rfl

/-- **The law of the sender**: the run of the sender in hand at a root, on a tag, a claim and a
witness, is the speaking group's program on the claim and the witness, at the instance's
naturals and the addresses of the roles, run under the writer of a proof at the cell of the root
and the input of the tag and the claim; the proof is the frames of what was said. The body of
the sender is unfolded by the steps of the interpreter up to the run of its package, as in the
wrapper's equation (`lineInstance_process`), and the law of the package of the sender
(`senderSimulates`, by `Simulates.run`) turns that run into the run under the writer. -/
theorem senderInstance_process (install : LineInstallation I width capacity) (root : ByteArray)
    (profile : Nat) (speaker : Resolved) (naturals : List Nat) (roles : Nat)
    (claimType witnessType spokenType : Ty) (local_ : List OperationKey) (claim witness : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (given : ElAll I.carrier [.bytes, claim, witness]) :
    meaning I (senderInstance root profile width capacity speaker naturals.length roles
        [claimType, witnessType, spokenType] local_) naturals (encodeAll I.carrier _ given) =
      senderProcess I profile install.admitted root.data.toList
        (lineInput I profile naturals claim given.1 given.2.1)
        (meaning I speaker (naturals ++ List.range roles)
          [encode I.carrier claim given.2.1, encode I.carrier witness given.2.2.1]) := by
  obtain ⟨handler, installed⟩ := install.installsSender profile
  obtain ⟨tag, stated, witnessValue, ⟨⟩⟩ := given
  change ByteArray at tag
  subst typed
  unfold senderInstance
  rw [meaning_mk]
  simp only [le_refl, ↓reduceIte, List.take_length, List.drop_length]
  unfold eval
  have cond : (v.holds (lineSender root profile width capacity).vocabulary &&
      ([] : List Nat).length == (lineSender root profile width capacity).signature.naturals &&
      (encodeAll I.carrier [.bytes, claimType.eval naturals [] [], witness]
        (tag, stated, witnessValue, ())).length ==
        (lineSender root profile width capacity).signature.parameters.length) = true := by
    simp [lineSender, install.holds, encodeAll]
  simp only [cond, ↓reduceIte]
  have encodeBytes : ∀ bytes : ByteArray,
      encode I.carrier GroundTy.bytes bytes = .bytes bytes := fun _ => rfl
  have params : ((List.range naturals.length).map Size.parameter).mapM (sized naturals []) =
      .ok naturals := sized_parameters naturals
  simp only [meanings_cons, meanings_nil, packageMeanings_cons, packageMeanings_nil, params,
    sized_speaker, List.mapM_nil]
  simp only [lineSender, lineStart, evalBody_mk, evalStatements_cons, evalStatement_compute,
    evalExpression, encodeAll, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, noStatics, valuesAt, inScope, List.mapM_nil,
    List.getElem?_cons_zero, List.map, Bytes.ok_bind, encodeBytes, pure_bind]
  simp only [orEnd]
  have writeClaim := I.apply_formatWrite profile
    (Ty.family [] [Ty.family naturals [] [] claimType, Ty.family naturals [] [] witnessType,
      Ty.family naturals [] [] spokenType] [] claim) stated
  have sizedLiteral : List.mapM (sized [] []) [Size.literal profile] =
      (Except.ok [profile] : Except Ending (List Nat)) := by
    simp [sized_literal]
  have exceptPure : ∀ {α : Type} (value : α),
      (pure value : Except Ending α) = .ok value := fun _ => rfl
  simp only [inScope, valuesAt, sizedLiteral, Bytes.ok_bind, List.getElem?_cons_zero,
    List.getElem?_cons_succ, pure_bind, apply_formatWrite_bytes, List.mapM_nil, Functor.map, Except.map,
    evalStatement_call, callMeaning, exceptPure, List.append_nil,
    naturalsCode_meaning I install profile naturals]
  rw [show I.apply Core.formatWrite.key ⟨[profile], [Ty.family [] [Ty.family naturals [] []
      claimType, Ty.family naturals [] [] witnessType, Ty.family naturals [] [] spokenType]
      [] claim]⟩ [encode I.carrier (Ty.eval naturals [] [] claimType) stated] = _ from writeClaim]
  simp only [pure_bind, apply_formatWrite_bytes, I.apply_bytesConcat]
  have handlerIs : packageMeaning I
      (ResolvedPackage.mk (senderPackage width capacity) 0 [] [] [] []) ([] ++ [profile]) [] =
        .ok handler := by
    rw [packageMeaning_mk]
    simp only [Nat.zero_le, ↓reduceIte, List.map_nil, List.take_zero, meanings_nil,
      packageMeanings_nil, List.drop_zero, List.nil_append]
    exact installed
  simp only [evalStatement_run, runMeaning, inScope, List.getElem?_cons_zero, sizedLiteral,
    Bytes.ok_bind, valuesAt, Except.bind, exceptPure, handlerIs]
  simp only [Bytes.ok_bind, evalBody_mk, evalStatements_cons, evalStatement_call,
    callMeaning, List.getElem?_cons_zero, List.getElem?_cons_succ, List.mapM_nil, exceptPure,
    evalStatements_nil, orEnd, List.append_nil, inScope, valuesAt, Bytes.ok_bind]
  have startIs : Val.tuple [Val.bytes ByteArray.empty, Val.bytes ⟨(chunkFrames.frame
      root.data.toList ++ chunkFrames.frame (chunkFrames.frame tag.data.toList ++
        chunkFrames.frame (naturalFrames naturals) ++ chunkFrames.frame
        (writeValue I.formats profile (Ty.family [] [Ty.family naturals [] [] claimType,
          Ty.family naturals [] [] witnessType, Ty.family naturals [] [] spokenType] []
          claim []) stated))).toArray⟩, Val.inject 0 (Val.tuple [])] =
      senderState I width capacity root.data.toList
        (lineInput I profile naturals (Ty.eval naturals [] [] claimType) tag stated)
        ⟨[], none⟩ := by
    simp only [senderState, WriterState.proof, addressCell, framedLine, lineInput, taggedInput,
      Frames.write, blockValue, List.append_nil, List.append_assoc]
    rfl
  simp only [bind_pure]
  rw [startIs, ← (senderSimulates install installed root.data.toList
    (lineInput I profile naturals (Ty.eval naturals [] [] claimType) tag stated)).run]
  unfold senderProcess
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  refine bind_congr (m := OracleComp (signature I)) fun result => ?_
  obtain ⟨spokenValue, state⟩ := result
  simp only [Prod.map, id, senderState, List.getElem?_cons_zero, List.getElem?_cons_succ,
    pure_bind, Function.comp_apply]

end

end QuodLibrary.Transport
