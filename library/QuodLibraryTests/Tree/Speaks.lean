module

public import QuodLibraryTests.Tree.Prover
public import QuodLibrary.Tree.Speaks
public import Demonstrandum.Bridge.Coins

/-! The attacks on the law of the prover's code at the tree provider, each evaluated at the stage
of `QuodLibraryTests.Tree.Prover` under fixed functions: on the code's side, the proof that the
reader's prover gives at an offset of the line's hash and the verdict of the reader's verifier
on it; on the compiled side, whether the interaction compiled by the tree provider accepts the
compiled prover of a record's prover at leaf payloads, against a chooser that gives a coin; and
whether the speaking group's program at names is tied to that record's prover at that chooser.

The cases: the honest stage; a speaking group that makes its handle through a package of its
own; a hearer that makes its handle itself, with that speaking group or the honest one, and a
decision that asks nothing or asks the handle; a decision that makes a handle below the count of
commitments and past it; a decision that provides the kind's query itself; two commitments with
a speaking group that gives the first handle or the second; and two commitments at a reader of
one handle. Where the code and the compiled side differ, the tie or the condition on the
commitments heard excludes the case. The module takes about a minute to check. -/

namespace QuodLibraryTests.Tree.Speaks

open Quod.Datum QuodLibrary.Tree Demonstrandum OracleSpec OracleComp
open QuodLibraryTests.Tree.Prover

@[expose] public section

/-- The interpretation of the stage of `QuodLibraryTests.Tree.Prover`, at the kind of three. -/
abbrev I := library.interpretation

/-- The claim of the stage: the unit. -/
abbrev claimAt : GroundTy := (stageAt 3).claim.eval [] [] []

/-- The sampling of the stage: the vocabulary has no primitive coin type. -/
def sampling : Sampling I :=
  ⟨fun _ declared => absurd declared (by simp [Vocabulary.coinType, Vocabulary.type?, jointAt])⟩

/-- The uniform sampler of each coin type of the stage. -/
noncomputable instance coins (type : CoinTypeOf (jointAt 3)) : SampleableType (CoinOf I type) :=
  sampling.uniform type

/-- The coin type of a position below three. -/
def positionCoin : CoinTypeOf (jointAt 3) := ⟨.bounded 3, by decide⟩

/-- A chooser that gives a coin at the type of a position below three. -/
noncomputable def chooseAt {Message : Type} (coin : Fin 3) :
    Path Message (CoinTypeOf (jointAt 3)) (CoinOf I) → (type : CoinTypeOf (jointAt 3)) →
      CoinOf I type :=
  fun _ type => if same : type = positionCoin then cast (congrArg (CoinOf I) same.symm) coin
    else Classical.ofNonempty

/-- The tree provider at chunks at the profile 0 and digests of one byte. -/
noncomputable abbrev P := treeProvider I 0 1

/-- Two openings of the kind's label. -/
def most : OracleLabel → Nat := openingsAt vectorLabel 2

/-- The interaction at names of a hearer and a decision of the stage. -/
noncomputable def namesAt (hearer decision : Resolved) :=
  namesOf I 0 hearer decision [] claimAt

/-- The leaves of a vector of naturals of three. -/
def leavesOf (vector : List Nat) : TreePayload I 0 vectorLabel :=
  vectorLeaves I 0 3 vectorLabel (.sequence (vector.map Val.nat).toArray)

/-- The record's prover of the stage: the vector as the oracle message of the label, then
nothing. -/
def honestSpeak (vector : List Nat) : LeafPath I 0 →
    Option (Heard (List UInt8) OracleLabel (Provider.Unsalted (TreePayload I 0)))
  | [] => some (.oracle vectorLabel ((), leavesOf vector))
  | _ => none

/-- Whether the compiled prover of a record's prover passes the compiled interaction whose
primitive answers as the fixed functions, against the chooser that gives a coin. -/
noncomputable def compiledPasses (hearer decision : Resolved)
    (speak : LeafPath I 0 →
      Option (Heard (List UInt8) OracleLabel (Provider.Unsalted (TreePayload I 0))))
    (coin : Fin 3) : Bool :=
  match ((P.compile most (namesAt hearer decision)).hearing ()).spokenPath
      (P.speaker fixedHash most (namesAt hearer decision) speak ()) (chooseAt coin) [] with
  | some (_, transcript) =>
    ((simulateQ fixedHash ((P.compile most (namesAt hearer decision)).decision ()
      transcript).run).run).isSome
  | none => false

example : compiledPasses (hearerAt 3) (decisionAt 3 2) (honestSpeak [5, 9, 4]) 2 = true := by
  decide +kernel

/-! ## The programs of the attacks -/

/-- The kind's key. -/
abbrev vectorKey : Key := key% "vector"

/-- A hearer that hears two handles and draws a position, and gives the first handle. -/
def hearerTwo : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcriptAt 3,
          ⟨[Core.coin.key, .ofKind vectorKey .receive], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind vectorKey .receive) ⟨[], []⟩ [],
          .op vectorHandle (.ofKind vectorKey .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal 3)) Core.coin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute (transcriptAt 3) (.tuple [2, 0])] 0 } 0 [] [] [] []

/-- A speaking group that says the witness and then the vector of zeros, hears the coin, and
gives the transcript of the first handle, or of the second. -/
def speakerTwo (second : Bool) : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt 3], spokenAt 3,
          ⟨[.ofKind vectorKey .send, Core.getCoin.key], []⟩⟩
        body := .mk [
          .op vectorHandle (.ofKind vectorKey .send) ⟨[], []⟩ [0],
          .compute .nat (.natural (.literal 0)),
          .compute (vectorAt 3) (.sequence [0, 0, 0]),
          .op vectorHandle (.ofKind vectorKey .send) ⟨[], []⟩ [0],
          .op (.bounded (.literal 3)) Core.getCoin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute (transcriptAt 3) (.tuple [if second then 1 else 4, 0]),
          .compute Core.unit (.tuple []),
          .compute (.tuple []) (.tuple []),
          .compute (spokenAt 3) (.tuple [2, 1, 0])] 0 } 0 [] [] [] []

/-- A package that provides the kind's `send` itself: it replies the handle of a name and says
nothing. -/
def forgingSend (name : Nat) : Package where
  vocabulary := jointAt 3
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := Core.unit
  uses := ⟨[], []⟩
  operations := [(.ofKind vectorKey .send, .mk [
    .compute .nat (.natural (.literal name)),
    .compute vectorHandle (.namedHandle vectorKey ⟨[], []⟩ 0),
    .compute (.tuple [Core.unit, vectorHandle]) (.tuple [3, 0])] 0)]

/-- A speaking group that says the witness through that package, hears the coin, and gives the
transcript. -/
def forgingSpeaker : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := [(forgingSend 0).signature]
        signature := ⟨0, [Core.unit, vectorAt 3], spokenAt 3, ⟨[Core.getCoin.key], []⟩⟩
        body := .mk [
          .compute Core.unit (.tuple []),
          .run (.tuple [vectorHandle, Core.unit])
            (.mk [.op vectorHandle (.ofKind vectorKey .send) ⟨[], []⟩ [1]] 0) 0 [] [] 0,
          .compute vectorHandle (.project 0 0),
          .op (.bounded (.literal 3)) Core.getCoin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute (transcriptAt 3) (.tuple [1, 0]),
          .compute Core.unit (.tuple []),
          .compute (.tuple []) (.tuple []),
          .compute (spokenAt 3) (.tuple [2, 1, 0])] 0 }
    0 [] [] [] [(.mk (forgingSend 0) 0 [] [] [] [], [])]

/-- A package that provides the kind's `receive` itself: it hears nothing and replies the handle
of a name. -/
def forgingReceive (name : Nat) : Package where
  vocabulary := jointAt 3
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := Core.unit
  uses := ⟨[], []⟩
  operations := [(.ofKind vectorKey .receive, .mk [
    .compute .nat (.natural (.literal name)),
    .compute vectorHandle (.namedHandle vectorKey ⟨[], []⟩ 0),
    .compute (.tuple [Core.unit, vectorHandle]) (.tuple [2, 0])] 0)]

/-- A hearer that makes its handle itself, of the name zero, through that package, and draws a
position. -/
def forgingHearer : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := [(forgingReceive 0).signature]
        signature := ⟨0, [Core.unit], transcriptAt 3, ⟨[Core.coin.key], []⟩⟩
        body := .mk [
          .compute Core.unit (.tuple []),
          .run (.tuple [vectorHandle, Core.unit])
            (.mk [.op vectorHandle (.ofKind vectorKey .receive) ⟨[], []⟩ []] 0) 0 [] [] 0,
          .compute vectorHandle (.project 0 0),
          .op (.bounded (.literal 3)) Core.coin.key ⟨[], [.bounded (.literal 3)]⟩ [],
          .compute (transcriptAt 3) (.tuple [1, 0])] 0 }
    0 [] [] [] [(.mk (forgingReceive 0) 0 [] [] [] [], [])]

/-- A decision that asks nothing. -/
def ignoringDecision : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, transcriptAt 3], Core.unit, ⟨[], []⟩⟩
        body := .mk [.compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

/-- A decision that makes a handle of a name itself, through a package that provides the kind's
`receive`, and asks the vector behind it at the position drawn, twice. -/
def namingDecision (name : Nat) : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := [(forgingReceive name).signature]
        signature := ⟨0, [Core.unit, transcriptAt 3], Core.unit,
          ⟨[.ofKind vectorKey .query], []⟩⟩
        body := .mk [
          .compute Core.unit (.tuple []),
          .run (.tuple [vectorHandle, Core.unit])
            (.mk [.op vectorHandle (.ofKind vectorKey .receive) ⟨[], []⟩ []] 0) 0 [] [] 0,
          .compute vectorHandle (.project 0 0),
          .compute (.bounded (.literal 3)) (.project 3 1),
          .op .nat (.ofKind vectorKey .query) ⟨[], []⟩ [1, 0],
          .op .nat (.ofKind vectorKey .query) ⟨[], []⟩ [2, 1],
          .compute Core.unit (.tuple [])] 0 }
    0 [] [] [] [(.mk (forgingReceive name) 0 [] [] [] [], [])]

/-- A package that provides the kind's `query` itself: it answers zero. -/
def zeroQuery : Package where
  vocabulary := jointAt 3
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := Core.unit
  uses := ⟨[], []⟩
  operations := [(.ofKind vectorKey .query, .mk [
    .compute .nat (.natural (.literal 0)),
    .compute (.tuple [Core.unit, .nat]) (.tuple [3, 0])] 0)]

/-- A decision that asks the vector at the position drawn through that package. -/
def ownQueryDecision : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := [zeroQuery.signature]
        signature := ⟨0, [Core.unit, transcriptAt 3], Core.unit, ⟨[], []⟩⟩
        body := .mk [
          .compute vectorHandle (.project 0 0),
          .compute (.bounded (.literal 3)) (.project 1 1),
          .compute Core.unit (.tuple []),
          .run (.tuple [.nat, Core.unit])
            (.mk [.op .nat (.ofKind vectorKey .query) ⟨[], []⟩ [2, 1]] 0) 0 [] [] 0,
          .compute Core.unit (.tuple [])] 0 }
    0 [] [] [] [(.mk zeroQuery 0 [] [] [] [], [])]

example : hearerTwo.checked (jointAt 3) = true := by decide +kernel
example : (speakerTwo false).checked (jointAt 3) = true := by decide +kernel
example : (speakerTwo true).checked (jointAt 3) = true := by decide +kernel
example : forgingSpeaker.checked (jointAt 3) = true := by decide +kernel
example : forgingHearer.checked (jointAt 3) = true := by decide +kernel
example : ignoringDecision.checked (jointAt 3) = true := by decide +kernel
example : (namingDecision 0).checked (jointAt 3) = true := by decide +kernel
example : ownQueryDecision.checked (jointAt 3) = true := by decide +kernel

/-! ## The code's side -/

/-- The proof that the reader's prover at a count of handles gives on a vector at an offset of
the line's hash, and the verdict of the reader's verifier on it at the same offset. -/
def codeRun (handles : Nat) (hearer decision speaker : Resolved) (offset : Nat)
    (vector : List Nat) : Option (List UInt8) × Option Bool :=
  let reader := providerReader 1 1 1 handles 2
  let proof := proofOf I (reader.prover deployment [] (stageAt 3) hearer decision speaker) offset
    vector
  (proof, proof.bind (verdictOn I (reader.verifier deployment [] (stageAt 3) hearer decision)
    offset))


/-! ## The compiled side and the tie -/

/-- The record's prover of two vectors: the vector, then the vector of zeros, then nothing. -/
noncomputable def twoSpeak (vector : List Nat) : LeafPath I 0 →
    Option (Heard (List UInt8) OracleLabel (Provider.Unsalted (TreePayload I 0)))
  | [] => some (.oracle vectorLabel ((), leavesOf vector))
  | [_] => some (.oracle vectorLabel ((), leavesOf [0, 0, 0]))
  | _ => none

/-- The record's prover that says nothing. -/
noncomputable def silentSpeak : LeafPath I 0 →
    Option (Heard (List UInt8) OracleLabel (Provider.Unsalted (TreePayload I 0))) :=
  fun _ => none

/-- A path's shape: the chunk of a plain message, the leaves of an oracle message, and a coin
written after an empty marker. -/
noncomputable def pathShape : LeafPath I 0 → List (List (List UInt8))
  | [] => []
  | .heard (.plain chunk) :: rest => [chunk] :: pathShape rest
  | .heard (.oracle _ handle) :: rest =>
    (List.ofFn fun position => (handle.2 position).data.toList) :: pathShape rest
  | .coin type value :: rest =>
    [[], writeUniversal I.formats 0 (encode I.carrier type.val value)] :: pathShape rest

/-- The shape of a transcript of the stage: the name of its handle and its position. -/
def transcriptShape : Val I.carrier → List Nat
  | .tuple [.handle _ _ _ name, .nat position] => [name, position]
  | _ => []

/-- **The tie at a chooser**: where the hearing at leaf payloads with the record's prover ends
against the chooser that gives a coin, the speaking group's program at names says its path and
gives its transcript first; true where the hearing does not end. -/
noncomputable def tieAt (hearer decision speaker : Resolved)
    (speak : LeafPath I 0 →
      Option (Heard (List UInt8) OracleLabel (Provider.Unsalted (TreePayload I 0))))
    (vector : List Nat) (coin : Fin 3) : Bool :=
  match (((namesAt hearer decision).ideal (fun _ => Unit) P.read).hearing ()).spokenPath speak
      (chooseAt coin) [],
    runFixed I 0 ((simulateQ (namesSpeaker I 0 3 vectorLabel (chooseAt coin))
      (meaning I speaker [] [.tuple [], .sequence (vector.map Val.nat).toArray])).run []) with
  | none, _ => true
  | some (path, transcript), .ok (.tuple (first :: _), said) =>
    pathShape path == pathShape said && transcriptShape transcript.1 == transcriptShape first
  | some _, _ => false

-- The honest stage: the code accepts at the offsets 0, 254 and 255 of the line's hash, whose
-- coins are 2, 0 and 1; the compiled side passes at each coin, and the tie holds at each.
example : (codeRun 1 (hearerAt 3) (decisionAt 3 2) (speakerAt 3) 254 [5, 9, 4]).2 = some true ∧
    (codeRun 1 (hearerAt 3) (decisionAt 3 2) (speakerAt 3) 255 [5, 9, 4]).2 = some true := by
  decide +kernel
example : compiledPasses (hearerAt 3) (decisionAt 3 2) (honestSpeak [5, 9, 4]) 0 = true ∧
    compiledPasses (hearerAt 3) (decisionAt 3 2) (honestSpeak [5, 9, 4]) 1 = true := by
  decide +kernel
example : tieAt (hearerAt 3) (decisionAt 3 2) (speakerAt 3) (honestSpeak [5, 9, 4]) [5, 9, 4] 2 =
    true := by
  decide +kernel

-- A speaking group that says its handle through a package of its own: the code gives no proof;
-- its path at names holds no oracle message, so it is tied to no prover that the hearing at
-- names, which hears a commitment first, ends with.
example : codeRun 1 (hearerAt 3) (decisionAt 3 2) forgingSpeaker 0 [5, 9, 4] = (none, none) := by
  decide +kernel
example : tieAt (hearerAt 3) (decisionAt 3 2) forgingSpeaker (honestSpeak [5, 9, 4]) [5, 9, 4] 2 =
    false := by
  decide +kernel

-- A hearer that makes its handle itself, with a speaking group that does too: the tie holds,
-- and the two sides agree. With a decision that asks nothing, both accept (the code's proof is
-- empty); with a decision that asks the handle, the compiled decision finds no commitment of it
-- and the code gives no proof.
example : tieAt forgingHearer ignoringDecision forgingSpeaker silentSpeak [5, 9, 4] 1 = true := by
  decide +kernel
example : codeRun 1 forgingHearer ignoringDecision forgingSpeaker 0 [5, 9, 4] =
    (some [], some true) := by
  decide +kernel
example : compiledPasses forgingHearer ignoringDecision silentSpeak 1 = true := by decide +kernel
example : codeRun 1 forgingHearer (decisionAt 3 2) forgingSpeaker 0 [5, 9, 4] = (none, none) := by
  decide +kernel
example : compiledPasses forgingHearer (decisionAt 3 2) silentSpeak 1 = false := by decide +kernel
-- That hearer with the honest speaking group: the code's verifier rejects the proof, and the
-- speaking group's path, which says a commitment, is not the hearing's, which hears none.
example : (codeRun 1 forgingHearer (decisionAt 3 2) (speakerAt 3) 0 [5, 9, 4]).2 = some false := by
  decide +kernel
example : tieAt forgingHearer (decisionAt 3 2) (speakerAt 3) silentSpeak [5, 9, 4] 1 = false := by
  decide +kernel

-- A decision that makes a handle itself and asks the vector behind it: below the count it names
-- the handle committed, and both sides accept; past the count the compiled decision finds no
-- commitment and the code gives no proof.
example : (codeRun 1 (hearerAt 3) (namingDecision 0) (speakerAt 3) 0 [5, 9, 4]).2 = some true := by
  decide +kernel
example : compiledPasses (hearerAt 3) (namingDecision 0) (honestSpeak [5, 9, 4]) 1 = true := by
  decide +kernel
example : codeRun 1 (hearerAt 3) (namingDecision 1) (speakerAt 3) 0 [5, 9, 4] = (none, none) := by
  decide +kernel
example : compiledPasses (hearerAt 3) (namingDecision 1) (honestSpeak [5, 9, 4]) 1 = false := by
  decide +kernel

-- A decision that provides the kind's query itself: both sides accept.
example : (codeRun 1 (hearerAt 3) ownQueryDecision (speakerAt 3) 0 [5, 9, 4]).2 = some true := by
  decide +kernel
example : compiledPasses (hearerAt 3) ownQueryDecision (honestSpeak [5, 9, 4]) 0 = true := by
  decide +kernel

-- Two commitments, at a reader of two handles: at the offset 253 the coin is 1. The speaking
-- group that gives the first handle is tied and accepted. The one that gives the second handle
-- says the same path, so a tie of paths alone holds, but the code runs the decision on the
-- transcript that it gives and the verifier rejects, while the compiled side passes: the tie
-- pins the transcript given, and fails here.
example : compiledPasses hearerTwo (decisionAt 3 2) (twoSpeak [5, 9, 4]) 1 = true := by
  decide +kernel
example : (codeRun 2 hearerTwo (decisionAt 3 2) (speakerTwo false) 253 [5, 9, 4]).2 = some true ∧
    (codeRun 2 hearerTwo (decisionAt 3 2) (speakerTwo true) 253 [5, 9, 4]).2 = some false := by
  decide +kernel
example : tieAt hearerTwo (decisionAt 3 2) (speakerTwo false) (twoSpeak [5, 9, 4]) [5, 9, 4] 1 =
    true ∧
    tieAt hearerTwo (decisionAt 3 2) (speakerTwo true) (twoSpeak [5, 9, 4]) [5, 9, 4] 1 = false := by
  decide +kernel

-- **The control of the condition on commitments**: at a reader of one handle, the code gives no
-- proof of two commitments, while the compiled side passes and the tie holds; the law is stated
-- where the hearing at names hears at most as many commitments as the reader keeps handles.
example : codeRun 1 hearerTwo (decisionAt 3 2) (speakerTwo false) 0 [5, 9, 4] = (none, none) := by
  decide +kernel

/-! ## The law's chooser against the code's coins -/

/-- The seed of the line's hash at a cell under the fixed functions at an offset: the one slot's
byte is the sum of the cell's bytes from the offset. -/
def fixedSeed (offset : Nat) (cell : ByteArray) : QuodLibrary.Transport.Seed 1 1 :=
  fun _ _ => ⟨byteSum offset cell.data.toList, Nat.mod_lt _ (by decide)⟩

/-- The root of the line of the verifier in hand at the stage. -/
def stageRoot : ByteArray :=
  providerRoot [] 0 1 1 1 1 2 (stageAt 3) (hearerAt 3) (decisionAt 3 2) (vectorOf 3) .nat 3

/-- The coin that the law's chooser gives after the commitment of the root 139, at the cells of
the line at the root of the verifier in hand, the empty tag and the claim, under the fixed
functions at an offset. -/
noncomputable def lawCoin (offset : Nat) : Nat :=
  (treeChoose I 0 1 (slotDraw (Fin 1 → Fin 256) 1 (slotCoin I 1))
    (fun chunks => fixedSeed offset (taggedLine I stageRoot 0 [] claimAt (([], ()), chunks)))
    (fun _ => chooseAt 0 (Message := Heard (List UInt8) OracleLabel fun _ => Digest 1) [])
    [.heard (.oracle vectorLabel (digestOf 139))] positionCoin : Fin 3).val

-- **The law's chooser draws the code's coins**: at the offsets 0, 254 and 255 the code's
-- proofs open the positions 2, 0 and 1, and the chooser on the compiled path, a commitment's
-- chunk being the format of its digest, gives the same.
example : lawCoin 0 = 2 ∧ lawCoin 254 = 0 ∧ lawCoin 255 = 1 := by decide +kernel

-- The tie of the honest stage holds at the other two coins too.
example : tieAt (hearerAt 3) (decisionAt 3 2) (speakerAt 3) (honestSpeak [5, 9, 4]) [5, 9, 4] 0 =
    true ∧
    tieAt (hearerAt 3) (decisionAt 3 2) (speakerAt 3) (honestSpeak [5, 9, 4]) [5, 9, 4] 1 =
    true := by
  decide +kernel

end

end QuodLibraryTests.Tree.Speaks
