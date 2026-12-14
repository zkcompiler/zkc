module

public import QuodLibrary.Transport.Entry
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Bridge.LineReader
public import Demonstrandum.Bridge.Simulates
public import Demonstrandum.Bridge.Units
public import Demonstrandum.Statement.Games
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size

/-!
# The law of the line package, and the equation of the wrapper

The package of the line and the reader of the line (`Demonstrandum.lineReader`) are both
handlers of the hearing program's operations. The law of the package is that the reader
simulates it (`lineSimulates`): from every state of the reader, `receive` at any type and
`coin` at any coin type, answered by the reader and projected to the package's state
(`packageState`: the bytes left, the line of the chunks heard, the block), are the package's
answers from the projected state, and every other operation and every end passes through both
alike. The line in the package's state is the cell of the root, the input and the chunks heard
(`Demonstrandum.addressCell`), and the cell of the reader asks the hash there (`lineCell`).

What the law rests on is what an installation of the unit gives (`LineInstallation`): the
vocabulary of the unit holds in the interpretation's, the hash is admitted, and the unit's
functions have their meanings (`LineFunctions`, from the law of a unit's functions in a valid
library). It is proved once for the library's own table in `QuodLibrary.Transport.Line`, where
the world's answer to a cell is added.

The wrapper's equation (`lineInstance_process`) is an equation of processes with no hypothesis
on the hearing program or the decision: the run of the wrapper is the guard, the line of the
root and the input, the hearing program under the reader, the check of bytes left, and the
decision (`lineProcess`). The result, the reason of an end, the input left and every hash asked,
in order, are on both sides, so under any world the two runs are equal with the world's whole
state (`lineInstance_world`). Its projections are the verdict, the verdict with the path parsed
(`lineProcess_stream`, where the hearing program ends with a verdict), and the state.

SKELETON: the law of the package is real but for the step of `coin`; the wrapper's equation
is proved from the law, and so rests on that step. Owed and not stated: the law of the package
of the sender, with the writer of `Demonstrandum.Bridge.LineReader` as its theory.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v)

/-- The functions of the unit as an interpretation applies them. -/
structure LineFunctions (width capacity : Nat) : Prop where
  same : ∀ left right : ByteArray, I.apply same.key ⟨[], []⟩ [.bytes left, .bytes right] =
    .ok (.bool (decide (left.data.toList = right.data.toList)))
  concat : ∀ left right : ByteArray, I.apply concat.key ⟨[], []⟩ [.bytes left, .bytes right] =
    .ok (.bytes ⟨(left.data.toList ++ right.data.toList).toArray⟩)
  chunked : ∀ bytes : ByteArray, I.apply chunked.key ⟨[], []⟩ [.bytes bytes] =
    .ok (.bool (isChunked bytes.data.toList))
  slot : ∀ (seed : El I.carrier ((seedOf (.parameter 0) (.parameter 1)).eval
      [width, capacity] [] [])) (index : Nat),
    I.apply slot.key ⟨[width, capacity], []⟩ [encode I.carrier _ seed, .nat index] =
      .ok (match slotAt seed index with
        | some bytes => .inject 1 (.tuple [.bytes ⟨bytes.toArray⟩, .nat (index + 1)])
        | none => .inject 0 (.tuple []))

/-- What an installation of the unit gives the package: the unit's vocabulary holds in the
interpretation's, the hash is admitted at no static value, and the unit's functions have their
meanings. -/
structure LineInstallation (width capacity : Nat) : Prop where
  holds : v.holds (vocabulary width capacity) = true
  admitted : admits v (hash width capacity) [] [] = true
  functions : LineFunctions I width capacity

/-- The package of the line installed at a profile. -/
def lineHandler (width capacity profile : Nat) :
    Except Ending (QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)) :=
  evalPackage I ⟨[], [], []⟩ (linePackage width capacity) [profile] []

/-- The hash asked at the bytes of a line. -/
def hashAt {width capacity : Nat} (admitted : admits v (hash width capacity) [] [] = true)
    (line : List UInt8) : Operation I :=
  ⟨hash width capacity, [], [], admitted, (⟨line.toArray⟩, ())⟩

/-- The cell of a block, for the reader: the hash performed at the cell of the root, the input
and the chunks heard, its reply read as a seed. -/
def lineCell {width capacity : Nat} (admitted : admits v (hash width capacity) [] [] = true)
    (root input : List UInt8) (before : List (List UInt8)) : Process I (Seed width capacity) :=
  (fun reply => cast (seed_values I.carrier width capacity [] []).symm reply) <$>
    perform (hashAt I admitted (addressCell root input before))

/-- The coins of a block from the slots of a seed. -/
abbrev lineDraw (width capacity : Nat) :
    Nat → (type : CoinTypeOf v) → Seed width capacity → Option (CoinOf I type) :=
  slotDraw (Fin width → Fin 256) capacity (slotCoin I width)

/-- The reader of the line at a root and an input. -/
abbrev lineTheory {width capacity : Nat} (profile : Nat)
    (admitted : admits v (hash width capacity) [] [] = true) (root input : List UInt8) :
    QueryImpl (signature I) (StateT (ReaderState (Seed width capacity)) (Process I)) :=
  lineReader I profile (lineDraw I width capacity) (lineCell I admitted root input)

/-- The block of the package's state that a block of the reader stands for. -/
def blockValue (width capacity : Nat) : Option (Seed width capacity × Nat) → Val I.carrier
  | none => .inject 0 (.tuple [])
  | some (seed, index) => .inject 1 (.tuple [encode I.carrier
      ((QuodLibrary.Transport.seed width capacity).eval [] [] [])
      (cast (seed_values I.carrier width capacity [] []) seed), .nat index])

/-- The package's state that a reader's state stands for: the bytes left, the cell of the root,
the input and the chunks heard, and the block. -/
def packageState (width capacity : Nat) (root input : List UInt8)
    (state : ReaderState (Seed width capacity)) : Val I.carrier :=
  .tuple [.bytes ⟨state.rest.toArray⟩, .bytes ⟨(addressCell root input state.before).toArray⟩,
    blockValue I width capacity state.block]

/-- The input of a run: the frames of the tag, of the naturals of the instance and of the
claim's bytes. -/
def lineInput (profile : Nat) (naturals : List Nat) (claim : GroundTy) (tag : ByteArray)
    (stated : El I.carrier claim) : List UInt8 :=
  taggedInput tag.data.toList naturals (writeValue I.formats profile claim stated)

/-- The theory's side of the wrapper's run: the guard on the proof; the hearing program run
under the reader at the root and the input, from the proof's bytes and no chunk heard; bytes
left are a rejection; then the decision on the claim and the transcript. -/
def lineProcess {width capacity : Nat} (profile : Nat)
    (admitted : admits v (hash width capacity) [] [] = true) (root input : List UInt8)
    (hearing : Process I (Val I.carrier)) (decision : Val I.carrier → Process I (Val I.carrier))
    (proof : List UInt8) : Process I (Val I.carrier) :=
  if isChunked proof then
    (simulateQ (lineTheory I profile admitted root input) hearing).run ⟨[], none, proof⟩ >>=
      fun result => readerEnd I result >>= decision
  else exit .reject

end

public section

variable {v : Vocabulary} {I : Interpretation v} {width capacity : Nat}

/-- An installation installs the package at every profile. -/
theorem LineInstallation.installed (install : LineInstallation I width capacity)
    (profile : Nat) : ∃ handler, lineHandler I width capacity profile = .ok handler := by
  have cond : (v.holds (linePackage width capacity).vocabulary &&
      [profile].length == (linePackage width capacity).naturals &&
      ([] : List (Val I.carrier)).length == (linePackage width capacity).parameters.length) =
        true := by
    simp [install.holds, linePackage]
  unfold lineHandler evalPackage
  simp only [cond, ↓reduceIte]
  exact ⟨_, rfl⟩

variable (I) in
/-- The core read of a format through the interpretation, at a type given as a constant
family. -/
private theorem apply_formatRead (profile : Nat) (family : List Nat → GroundTy)
    (bytes : ByteArray) :
    I.apply Core.formatRead.key ⟨[profile], [family]⟩ [.bytes bytes] =
      .ok (match readValue I.formats profile (family []) bytes.data.toList with
        | some (value, after) =>
          .inject 1 (.tuple [encode I.carrier (family []) value, .bytes ⟨after.toArray⟩])
        | none => .inject 0 (.tuple [])) := by
  have h1 : (Core.coinDecode.key = Core.formatRead.key) = False := eq_false (by decide +kernel)
  have h2 : (1 = Core.formatRead.statics.naturals ∧
      1 = Core.formatRead.statics.families.length) = True := eq_true (by decide +kernel)
  simp [Interpretation.apply, Interpretation.typed?, FunctionMeanings.find, typedCoreMeanings,
    FunctionMeaning.call, Statics.fits]
  simp only [h1, ↓reduceIte, Option.some_or]
  rw [dite_eq_left_of_eq_true h2]
  change (inScope (some (bytes, ()))).bind _ = _
  simp only [inScope, Except.bind, FunctionMeaning.finish, FunctionMeaning.total, inDomain,
    Except.map]
  change Except.ok (encode I.carrier (.variant [.tuple [], .tuple [Ty.eval [profile]
    [fun _ => family []] [] Core.T, .bytes]]) (formatRead I.carrier I.formats
      ⟨[profile], [fun _ => family []]⟩ (bytes, ()))) = _
  unfold formatRead
  simp only [Statics.profile, List.getD_cons_zero]
  cases read : readValue I.formats profile (family []) bytes.data.toList with
  | none =>
    have read' : readValue I.formats profile (Ty.eval [profile] [fun _ => family []] [] Core.T)
        bytes.data.toList = none := read
    rw [read']
    rfl
  | some found =>
    have read' : readValue I.formats profile (Ty.eval [profile] [fun _ => family []] [] Core.T)
        bytes.data.toList = some found := read
    rw [read']
    rfl

private theorem sized_profile (profile : Nat) :
    List.mapM (sized [profile] []) [packageProfile] = .ok [profile] := by
  simp [sized_eq, packageProfile, Size.eval_parameter]
  rfl

private theorem readValue_bytes {carrier : Carriers} (formats : Formats carrier) (profile : Nat)
    (bytes : List UInt8) :
    readValue formats profile .bytes bytes =
      (chunkFrames.next bytes).map fun read => (⟨read.1.toArray⟩, read.2) := by
  simp only [readValue, chunkFrames]
  cases Quod.Datum.Bytes.readNatural bytes with
  | none => rfl
  | some read =>
    obtain ⟨length, rest⟩ := read
    by_cases fits : length ≤ rest.length <;> simp [fits]

variable (I) in
/-- The core read at `bytes` is the read of a chunk. -/
private theorem apply_formatRead_bytes (profile : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) (bytes : ByteArray) :
    I.apply Core.formatRead.key ⟨[profile], [Ty.family naturals families indices .bytes]⟩
        [.bytes bytes] =
      .ok (match chunkFrames.next bytes.data.toList with
        | some (chunk, after) =>
          .inject 1 (.tuple [.bytes ⟨chunk.toArray⟩, .bytes ⟨after.toArray⟩])
        | none => .inject 0 (.tuple [])) := by
  rw [apply_formatRead]
  have read : readValue I.formats profile (Ty.family naturals families indices .bytes [])
      bytes.data.toList =
        (chunkFrames.next bytes.data.toList).map fun read => (⟨read.1.toArray⟩, read.2) :=
    readValue_bytes I.formats profile bytes.data.toList
  rw [read]
  cases chunkFrames.next bytes.data.toList with
  | none => rfl
  | some found => rfl

variable (I) in
private theorem map_exit {α β : Type} (f : α → β) (which : Ending) :
    f <$> (exit which : Process I α) = exit which := by
  rw [map_eq_bind_pure_comp, exit_bind]

variable (I) in
/-- The core write at `bytes` is the frame of a chunk. -/
private theorem apply_formatWrite_bytes (profile : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) (chunk : ByteArray) :
    I.apply Core.formatWrite.key ⟨[profile], [Ty.family naturals families indices .bytes]⟩
        [.bytes chunk] = .ok (.bytes ⟨(chunkFrames.frame chunk.data.toList).toArray⟩) := by
  have h1 : (Core.coinDecode.key = Core.formatWrite.key) = False := eq_false (by decide +kernel)
  have h1' : (Core.formatRead.key = Core.formatWrite.key) = False := eq_false (by decide +kernel)
  have h2 : (1 = Core.formatWrite.statics.naturals ∧
      1 = Core.formatWrite.statics.families.length) = True := eq_true (by decide +kernel)
  simp [Interpretation.apply, Interpretation.typed?, FunctionMeanings.find, typedCoreMeanings,
    FunctionMeaning.call, Statics.fits]
  simp only [h1, h1', ↓reduceIte, Option.some_or]
  rw [dite_eq_left_of_eq_true h2]
  rfl

private theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

/-- The reader's step at `receive`, at any type and from any state, is the package's. -/
theorem receive_step (install : LineInstallation I width capacity) {profile : Nat}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (installed : lineHandler I width capacity profile = .ok handler) (root input : List UInt8)
    (operation : Operation I) (receives : operation.declaration.key = Core.receive.key)
    (state : ReaderState (Seed width capacity)) :
    Prod.map id (packageState I width capacity root input) <$>
        (lineTheory I profile install.admitted root input (.inl operation)).run state =
      (underPackage I handler (.inl operation)).run
        (packageState I width capacity root input state) := by
  rw [lineReader_receive profile _ _ operation receives state]
  unfold lineHandler evalPackage at installed
  split at installed
  · cases installed
    obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
    have same := declaration_of_key Core.receive declaration naturals types admitted rfl
      (by simp only at receives; simp [receives])
    subst same
    have counts := admitted
    simp only [admits, Bool.and_eq_true, beq_iff_eq] at counts
    have noNaturals : naturals = [] := List.eq_nil_of_length_eq_zero counts.1.1.2
    have one := length_of_admitsTypes _ _ counts.1.2
    obtain ⟨type, rfl⟩ : ∃ type, types = [type] := by
      match types, one with
      | [type], _ => exact ⟨type, rfl⟩
    subst noNaturals
    have found : (linePackage width capacity).body? Core.receive.key =
        some (receiveBody width capacity) := by
      simp [Package.body?, linePackage]
    simp only [underPackage, QueryImpl.add_apply_inl, StateT.run_mk, found]
    show _ = (evalBody I ⟨[fun _ => type], [], []⟩ [profile] (receiveBody width capacity) []
        [packageState I width capacity root input state] >>= fun result => match result with
          | .tuple [next, reply] =>
            (fun value => (value, next)) <$> orEnd (inScope (decode I.carrier type reply))
          | _ => exit .fault)
    obtain ⟨before, block, rest⟩ := state
    simp only [receiveBody, evalBody_mk, evalStatements_cons, evalStatement_compute,
      evalStatement_branch, evalExpression, packageState, orEnd, inScope,
      List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind, sized_profile, valuesAt,
      List.map]
    simp only [except_ok_bind, apply_formatRead_bytes]
    cases next : chunkFrames.next rest with
    | none =>
      simp only [branchMeaning, evalArm_zero, evalArm_succ, ending, evalBody_mk,
        evalStatements_cons, evalStatement_exit, exit_bind, pure_bind]
      exact map_exit I _ _
    | some read =>
      obtain ⟨chunk, after⟩ := read
      simp only [branchMeaning, evalArm_zero, evalArm_succ, evalBody_mk, evalStatements_cons,
        evalStatement_compute, evalStatement_branch, evalExpression, orEnd, inScope, valuesAt,
        sized_profile, except_ok_bind, apply_formatRead, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.map, pure_bind]
      cases read : readValue I.formats profile type chunk with
      | none =>
        have read' : readValue I.formats profile
            (Ty.family [profile] [fun _ => type] [] Core.T []) chunk = none := read
        have readReply : readValue I.formats profile
            (⟨Core.receive, [], [type], admitted, arguments⟩ : Operation I).reply chunk = none :=
          read
        simp only [read', chunkReader, readReply, evalArm_zero, ending, evalBody_mk,
          evalStatements_cons, evalStatement_exit, exit_bind]
        exact map_exit I _ _
      | some found =>
        obtain ⟨value, left⟩ := found
        have read' : readValue I.formats profile
            (Ty.family [profile] [fun _ => type] [] Core.T []) chunk = some (value, left) := read
        have readReply : readValue I.formats profile
            (⟨Core.receive, [], [type], admitted, arguments⟩ : Operation I).reply chunk =
              some (value, left) := read
        have decoded : decode I.carrier type (encode I.carrier
            (Ty.family [profile] [fun _ => type] [] Core.T []) value) = some value :=
          decode_encode _ _ _
        have nilMapM : List.mapM (sized [profile] []) [] =
            (Except.ok [] : Except Ending (List Nat)) := rfl
        simp only [read', chunkReader, readReply, branchMeaning, evalArm_zero, evalArm_succ,
          evalBody_mk, evalStatements_cons, evalStatement_compute, evalStatement_branch,
          evalExpression, orEnd, inScope, valuesAt, sized_profile, except_ok_bind,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, pure_bind, noStatics,
          install.functions.same, nilMapM, apply_formatWrite_bytes, install.functions.concat,
          Except.map, Functor.map]
        cases left with
        | nil =>
          simp [evalStatements_nil]
          simp only [inScope, orEnd, pure_bind, decoded, map_pure]
          simp only [Prod.map, packageState, blockValue, addressCell_append, id]
          rfl
        | cons byte bytes =>
          simp [ending, evalBody_mk, evalStatements_cons, evalStatement_exit]
          exact map_exit I _ _
  · cases installed

set_option warn.sorry false in
/-- The reader's step at `coin`, at any coin type and from any state, is the package's: where
the block is closed, the package asks the hash at its line and the reader its cell at the chunks
heard, which is one operation at the same bytes; then both take the slot of the seed at the
block's next index and read the coin of the node's type from it.

HOLE(line.coin): the body of `coin` unfolded by the steps of the interpreter, with the seed
read at the type of the slot's function as the seed that the hash gives. -/
theorem coin_step (install : LineInstallation I width capacity) {profile : Nat}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (installed : lineHandler I width capacity profile = .ok handler) (root input : List UInt8)
    (operation : Operation I) (draws : operation.declaration.key = Core.coin.key)
    (state : ReaderState (Seed width capacity)) :
    Prod.map id (packageState I width capacity root input) <$>
        (lineTheory I profile install.admitted root input (.inl operation)).run state =
      (underPackage I handler (.inl operation)).run
        (packageState I width capacity root input state) := sorry

/-- The law of the line package: the reader at a root and an input simulates the package. -/
theorem lineSimulates (install : LineInstallation I width capacity) {profile : Nat}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (installed : lineHandler I width capacity profile = .ok handler) (root input : List UInt8) :
    Simulates (underPackage I handler) (lineTheory I profile install.admitted root input)
      (packageState I width capacity root input) where
  step query state := by
    rcases query with operation | which
    · by_cases receives : operation.declaration.key = Core.receive.key
      · exact receive_step install installed root input operation receives state
      by_cases draws : operation.declaration.key = Core.coin.key
      · exact coin_step install installed root input operation draws state
      have body : (linePackage width capacity).body? operation.declaration.key = none := by
        simp only [Package.body?, linePackage]
        simp [Ne.symm receives, Ne.symm draws]
      unfold lineHandler evalPackage at installed
      split at installed
      · cases installed
        change Prod.map id (packageState I width capacity root input) <$>
            ((lineReader I profile (lineDraw I width capacity)
              (lineCell I install.admitted root input) (.inl operation)).run state) =
            (match (linePackage width capacity).body? operation.declaration.key with
              | none => (·, packageState I width capacity root input state) <$>
                perform operation
              | some _ => _)
        rw [body]
        simp only [lineReader, StateT.run_mk, receives, draws, ite_false]
        rfl
      · cases installed
    · simp only [lineReader, underPackage, StateT.run_monadLift, map_bind, map_pure]
      rfl

variable (I) in
/-- The core write at a type given as a family is the format of the value at the type. -/
private theorem apply_formatWrite (profile : Nat) (family : List Nat → GroundTy)
    (value : El I.carrier (family [])) :
    I.apply Core.formatWrite.key ⟨[profile], [family]⟩ [encode I.carrier (family []) value] =
      .ok (.bytes ⟨(writeValue I.formats profile (family []) value).toArray⟩) := by
  have h1 : (Core.coinDecode.key = Core.formatWrite.key) = False := eq_false (by decide +kernel)
  have h1' : (Core.formatRead.key = Core.formatWrite.key) = False := eq_false (by decide +kernel)
  have h2 : (1 = Core.formatWrite.statics.naturals ∧
      1 = Core.formatWrite.statics.families.length) = True := eq_true (by decide +kernel)
  simp [Interpretation.apply, Interpretation.typed?, FunctionMeanings.find, typedCoreMeanings,
    FunctionMeaning.call, Statics.fits]
  simp only [h1, h1', ↓reduceIte, Option.some_or]
  rw [dite_eq_left_of_eq_true h2]
  have decoded : decodeAll I.carrier [family []] [encode I.carrier (family []) value] =
      some (value, ()) := decodeAll_encodeAll I.carrier [family []] (value, ())
  change (inScope (decodeAll I.carrier [family []] [encode I.carrier (family []) value])).bind
    _ = _
  rw [decoded]
  rfl

variable (I) in
/-- The statements of the frames of the naturals at the positions from `start` on append the
frames of those naturals' bytes to the bytes before them. -/
private theorem frameStatements_append (install : LineInstallation I width capacity)
    (environment : Environment I) (profile : Nat) (naturals : List Nat) :
    ∀ (count start : Nat), start + count ≤ naturals.length →
      ∀ (before : List UInt8) (values : List (Val I.carrier)),
        evalStatements I environment naturals
            ((List.range' start count).flatMap (frameStatements profile)) 0 []
            (.bytes ⟨before.toArray⟩ :: values) =
          pure (.bytes ⟨(before ++ chunkFrames.write
            (((naturals.drop start).take count).map Bytes.writeNatural)).toArray⟩) := by
  intro count
  induction count with
  | zero =>
    intro start _ before values
    simp [evalStatements_nil, Frames.write, orEnd, inScope]
  | succ count ih =>
    intro start within before values
    have present : start < naturals.length := by omega
    have exceptPure : ∀ {α : Type} (value : α),
        (pure value : Except Ending α) = .ok value := fun _ => rfl
    have written := apply_formatWrite I profile (Ty.family naturals environment.families [] .nat)
      (naturals[start] : Nat)
    have sizedLiteral : List.mapM (sized naturals []) [Size.literal profile] =
        (Except.ok [profile] : Except Ending (List Nat)) := by
      simp [sized_literal]
    rw [List.range'_succ, List.flatMap_cons]
    simp only [frameStatements, List.cons_append, List.nil_append, evalStatements_cons,
      evalStatement_compute, evalExpression, strict, NatExpr.eval?,
      List.getElem?_eq_getElem present, orEnd, inScope, valuesAt, sizedLiteral, except_ok_bind,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.mapM_nil, List.map_cons,
      List.map_nil, Functor.map, Except.map, pure_bind, exceptPure, noStatics]
    rw [show I.apply Core.formatWrite.key ⟨[profile], [Ty.family naturals environment.families []
        .nat]⟩ [Val.nat naturals[start]] = _ from written]
    simp only [pure_bind, apply_formatWrite_bytes, install.functions.concat]
    rw [ih (start + 1) (by omega)]
    have natural : writeValue I.formats profile (Ty.family naturals environment.families [] .nat [])
        naturals[start] = Bytes.writeNatural naturals[start] := rfl
    congr 3
    rw [List.drop_eq_getElem_cons present, List.take_succ_cons, List.map_cons]
    simp [Frames.write, natural]

variable (I) in
/-- The code of the frames of the naturals, at naturals, gives the frames of their bytes. -/
private theorem naturalsCode_meaning (install : LineInstallation I width capacity)
    (profile : Nat) (naturals : List Nat) :
    meaning I (.mk (naturalsCode profile width capacity naturals.length) 0 [] [] [] [])
        naturals [] =
      pure (.bytes ⟨(naturalFrames naturals).toArray⟩) := by
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero]
  unfold eval
  simp only [naturalsCode, install.holds, evalBody_mk, evalStatements_cons,
    evalStatement_compute, evalExpression, orEnd, pure_bind, List.reverse_nil]
  have empty : ByteArray.empty = ⟨([] : List UInt8).toArray⟩ := rfl
  rw [empty, List.range_eq_range', frameStatements_append I install _ profile naturals
    naturals.length 0 (by omega)]
  simp [naturalFrames]

/-- The equation of the wrapper at a root: an equation of processes with no hypothesis on the
hearing program or the decision. The run of the wrapper on a tag, a claim and the bytes of a
proof is the guard on the proof; the hearing program on the claim, under the reader at the root
and the input of the tag and the claim, from the proof's bytes; a rejection where bytes are
left; and the decision on the claim and the transcript. The body of the wrapper is unfolded by
the steps of the interpreter up to the run of the package, which the law of the package
(`lineSimulates`, by `Simulates.run`) turns into the run under the reader. -/
theorem lineInstance_process (install : LineInstallation I width capacity) (root : ByteArray)
    (profile : Nat) (hearing decision : Resolved) (naturals : List Nat)
    (claimType transcriptType outputType : Ty) (queries : List OperationKey) (claim : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (given : ElAll I.carrier [.bytes, claim, .bytes]) :
    meaning I (lineInstance root profile width capacity hearing decision naturals.length
        [claimType, transcriptType, outputType] queries) naturals
        (encodeAll I.carrier _ given) =
      lineProcess I profile install.admitted root.data.toList
        (lineInput I profile naturals claim given.1 given.2.1)
        (meaning I hearing naturals [encode I.carrier claim given.2.1])
        (fun transcript => meaning I decision naturals
          [encode I.carrier claim given.2.1, transcript])
        given.2.2.1.data.toList := by
  obtain ⟨handler, installed⟩ := install.installed profile
  obtain ⟨tag, stated, proof, ⟨⟩⟩ := given
  change ByteArray at tag proof
  subst typed
  unfold lineInstance
  rw [meaning_mk]
  simp only [le_refl, ↓reduceIte, List.take_length, List.drop_length]
  unfold eval
  have cond : (v.holds (lineVerifier root profile width capacity).vocabulary &&
      ([] : List Nat).length == (lineVerifier root profile width capacity).signature.naturals &&
      (encodeAll I.carrier [.bytes, claimType.eval naturals [] [], .bytes]
        (tag, stated, proof, ())).length ==
        (lineVerifier root profile width capacity).signature.parameters.length) = true := by
    simp [lineVerifier, install.holds, encodeAll]
  simp only [cond, ↓reduceIte]
  have encodeBytes : ∀ bytes : ByteArray,
      encode I.carrier GroundTy.bytes bytes = .bytes bytes := fun _ => rfl
  have params : ((List.range naturals.length).map Size.parameter).mapM (sized naturals []) =
      .ok naturals := sized_parameters naturals
  simp only [meanings_cons, meanings_nil, packageMeanings_cons, packageMeanings_nil, params,
    List.mapM_nil]
  simp only [lineVerifier, evalBody_mk, evalStatements_cons, evalStatement_compute,
    evalStatement_branch, evalExpression, encodeAll, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, noStatics, valuesAt, inScope, List.mapM_nil,
    List.getElem?_cons_zero, List.map, except_ok_bind, encodeBytes, pure_bind]
  simp only [orEnd]
  rw [show I.apply chunked.key ⟨[], []⟩ [Val.bytes proof] = _ from
    install.functions.chunked proof]
  simp only [pure_bind]
  unfold lineProcess
  cases chunkedProof : isChunked proof.data.toList
  · simp only [branchMeaning, evalArm_zero, ending, evalBody_mk,
      evalStatements_cons, evalStatement_exit, exit_bind, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [branchMeaning, evalArm_zero, evalArm_succ, ↓reduceIte, evalBody_mk]
    have writeClaim := apply_formatWrite I profile
      (Ty.family [] [Ty.family naturals [] [] claimType, Ty.family naturals [] [] transcriptType,
        Ty.family naturals [] [] outputType] [] claim) stated
    have sizedLiteral : List.mapM (sized [] []) [Size.literal profile] =
        (Except.ok [profile] : Except Ending (List Nat)) := by
      simp [sized_literal]
    have exceptPure : ∀ {α : Type} (value : α),
        (pure value : Except Ending α) = .ok value := fun _ => rfl
    simp only [evalStatements_cons, evalStatement_compute, evalExpression, orEnd, inScope,
      valuesAt, sizedLiteral, except_ok_bind, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.map, pure_bind, apply_formatWrite_bytes, List.mapM_nil, Functor.map, Except.map,
      evalStatement_call, callMeaning, exceptPure, List.append_nil,
      naturalsCode_meaning I install profile naturals]
    rw [show I.apply Core.formatWrite.key ⟨[profile], [Ty.family [] [Ty.family naturals [] []
        claimType, Ty.family naturals [] [] transcriptType, Ty.family naturals [] [] outputType]
        [] claim]⟩ [encode I.carrier (Ty.eval naturals [] [] claimType) stated] = _ from writeClaim]
    simp only [pure_bind, apply_formatWrite_bytes, install.functions.concat]
    have handlerIs : packageMeaning I
        (ResolvedPackage.mk (linePackage width capacity) 0 [] [] [] []) ([] ++ [profile]) [] =
          .ok handler := by
      rw [packageMeaning_mk]
      simp only [Nat.zero_le, ↓reduceIte, List.map_nil, List.take_zero, meanings_nil,
        packageMeanings_nil, List.drop_zero, List.nil_append]
      exact installed
    simp only [evalStatement_run, runMeaning, inScope, List.getElem?_cons_zero, sizedLiteral,
      except_ok_bind, valuesAt, Except.bind, exceptPure, handlerIs]
    simp only [except_ok_bind, evalBody_mk, evalStatements_cons, evalStatement_call,
      callMeaning, List.getElem?_cons_zero, List.getElem?_cons_succ, List.mapM_nil, exceptPure,
      evalStatements_nil, orEnd, List.append_nil, inScope, valuesAt, except_ok_bind]
    have startIs : Val.tuple [Val.bytes proof, Val.bytes ⟨(chunkFrames.frame root.data.toList ++
        chunkFrames.frame (chunkFrames.frame tag.data.toList ++
          chunkFrames.frame (naturalFrames naturals) ++ chunkFrames.frame
          (writeValue I.formats profile (Ty.family [] [Ty.family naturals [] [] claimType,
            Ty.family naturals [] [] transcriptType, Ty.family naturals [] [] outputType] []
            claim []) stated))).toArray⟩, Val.inject 0 (Val.tuple [])] =
        packageState I width capacity root.data.toList
          (lineInput I profile naturals (Ty.eval naturals [] [] claimType) tag stated)
          ⟨[], none, proof.data.toList⟩ := by
      simp only [packageState, addressCell, framedLine, lineInput, taggedInput, Frames.write,
        blockValue, List.append_nil, Array.toArray_toList, List.append_assoc]
      rfl
    simp only [bind_pure]
    rw [startIs, ← (lineSimulates install installed root.data.toList
      (lineInput I profile naturals (Ty.eval naturals [] [] claimType) tag stated)).run]
    simp only [bind_map_left]
    refine bind_congr (m := OracleComp (signature I)) fun result => ?_
    obtain ⟨transcript, state⟩ := result
    simp only [Prod.map, id, packageState, List.getElem?_cons_zero, List.getElem?_cons_succ,
      pure_bind, install.functions.same, evalStatement_branch, branchMeaning, readerEnd]
    have emptyData : ByteArray.empty.data.toList = [] := rfl
    by_cases left : state.rest = []
    · simp only [left, emptyData, decide_true, ↓reduceIte, evalArm_succ, evalArm_zero, evalBody_mk,
        evalStatements_cons, evalStatement_call, callMeaning, inScope, valuesAt,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.mapM_nil, exceptPure,
        except_ok_bind, evalStatements_nil, orEnd, List.append_nil, bind_pure, pure_bind]
    · simp only [left, emptyData, decide_false, ↓reduceIte, evalArm_zero, ending, evalBody_mk,
        evalStatements_cons, evalStatement_exit, exit_bind]
      rfl

/-- The wrapper's equation under a world: the model's run of the wrapper is the model's run of
the theory's side, with the world's whole state. -/
theorem lineInstance_world (model : Model v) (install : LineInstallation model.interpretation
      width capacity) (root : ByteArray) (profile : Nat) (hearing decision : Resolved)
    (naturals : List Nat) (claimType transcriptType outputType : Ty)
    (queries : List OperationKey) (claim : GroundTy) (typed : claim = claimType.eval naturals [] [])
    (given : ElAll model.interpretation.carrier [.bytes, claim, .bytes]) :
    model.runs (lineInstance root profile width capacity hearing decision naturals.length
        [claimType, transcriptType, outputType] queries) naturals
        (encodeAll model.interpretation.carrier _ given) =
      Execution.run model.services
        (lineProcess model.interpretation profile install.admitted root.data.toList
          (lineInput model.interpretation profile naturals claim given.1 given.2.1)
          (meaning model.interpretation hearing naturals
            [encode model.interpretation.carrier claim given.2.1])
          (fun transcript => meaning model.interpretation decision naturals
            [encode model.interpretation.carrier claim given.2.1, transcript])
          given.2.2.1.data.toList) := by
  unfold Model.runs
  rw [lineInstance_process install root profile hearing decision naturals claimType
    transcriptType outputType queries claim typed given]

/-- The theory's side with the path: where the hearing program asks only `receive` and `coin`
and ends with a verdict on every path, it is the guard, the stream of the program's hearing over
the proof, which gives the path heard and the transcript, and the decision. -/
theorem lineProcess_stream (profile : Nat)
    (admitted : admits v (hash width capacity) [] [] = true) (root input : List UInt8)
    (hearing : Process I (Val I.carrier)) (decision : Val I.carrier → Process I (Val I.carrier))
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing)
    (total : EndsByVerdict hearing) (proof : List UInt8) :
    lineProcess I profile admitted root input hearing decision proof =
      if isChunked proof then
        stream (lineDraw I width capacity) (lineCell I admitted root input) chunkFrames.next
            (hearingOfBy I (chunkReader I profile) hearing) [] none proof >>= fun outcome =>
          streamEnd I outcome >>= decision
      else exit .reject := by
  unfold lineProcess
  split
  · rw [← bind_assoc, reader_stream profile _ _ hearing only total, bind_assoc]
  · rfl

end

end QuodLibrary.Transport
