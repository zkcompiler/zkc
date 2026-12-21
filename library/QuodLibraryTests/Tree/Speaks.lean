module

public import QuodLibraryTests.Tree.Prover
public import QuodLibrary.Tree.Speaks
public import Demonstrandum.Bridge.World.Coins

/-! The attacks on the law of the prover's code at the tree provider, each evaluated at the stage
of `QuodLibraryTests.Tree.Prover` under fixed functions: on the code's side, the proof that the
reader's prover gives at an offset of the line's hash and the verdict of the reader's verifier
on it (`codeRun`); on the compiled side, whether the compiled prover of the speaking group's
program at the wire, against a chooser that gives a coin, returns with a path along which the
interaction compiled by the tree provider ends at a transcript that it accepts
(`compiledPasses`); and the law's condition on what the program gives at that chooser
(`givesAt`).

This module holds the programs of the attacks, checked, the two sides, the honest stage's
compiled side and condition, and the law's chooser against the code's coins. The cases, each
evaluated on both sides in a module of its own: the honest stage, a speaking group that makes
its handle through a package of its own, and a decision that provides the kind's query itself
(`QuodLibraryTests.Tree.SpeaksHonestHearer`); a hearer that makes its handle itself, with that
speaking group or the honest one, and a decision that asks nothing or asks the handle
(`QuodLibraryTests.Tree.SpeaksOwnHandle`); a decision that makes a handle below the count of
commitments and past it (`QuodLibraryTests.Tree.SpeaksNamedHandle`); two commitments with a
speaking group that gives the first handle or the second, and two commitments at a reader of one
handle (`QuodLibraryTests.Tree.SpeaksTwoCommitments`); two commitments of one root, of two
payloads and of one said twice (`QuodLibraryTests.Tree.SpeaksOneRoot`); a transcript with a
plain value that the decision reads and no query does, with a speaking group that gives another
value in its place (`QuodLibraryTests.Tree.SpeaksPlainValue`). Where the code does not accept,
the compiled side does not either, or the condition on what the program gives or the condition
on the commitments heard excludes the case. -/

namespace QuodLibraryTests.Tree.Speaks

open Quod.Datum QuodLibrary.Tree Demonstrandum OracleSpec OracleComp
open QuodLibrary.Provider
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

/-- No operation of the vocabulary is answered: a program at the wire has none left. -/
def unanswered : QueryImpl (signature I) Option := ⟨fun _ => none⟩

/-- The program of a speaking group at the wire at names, at a vector for its witness. -/
noncomputable def programOf (speaker : Resolved) (vector : List Nat) :
    PayloadSpeaking I (TreePayload I 0) (Val I.carrier) :=
  namesSpeaking I 0 vectorLabel (vectorLeaves I 0 3 vectorLabel)
    (meaning I speaker [] [.tuple [], .sequence (vector.map Val.nat).toArray])

/-- Whether the compiled prover of a speaking group's program, with the primitive answering as
the fixed functions and against the chooser that gives a coin, returns with a path along which
the compiled interaction ends at a transcript that its decision accepts. -/
noncomputable def compiledPasses (hearer decision speaker : Resolved) (vector : List Nat)
    (coin : Fin 3) : Bool :=
  match Speaking.said (unanswered + answering fixedHash)
      (fun before type => some (chooseAt coin before type))
      (P.speaking most (namesAt hearer decision) (givenView I <$> programOf speaker vector) ())
      [] with
  | some (_, path) =>
    match ((P.compile most (namesAt hearer decision)).hearing ()).advance path with
    | some (.done transcript) =>
      ((simulateQ fixedHash ((P.compile most (namesAt hearer decision)).decision ()
        transcript).run).run).isSome
    | _ => false
  | none => false

example : compiledPasses (hearerAt 3) (decisionAt 3 2) (speakerAt 3) [5, 9, 4] 2 = true := by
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


/-! ## The condition on what the program gives -/

/-- The shape of a transcript of the stage: the name of its handle and its position. -/
def transcriptShape : Val I.carrier → List Nat
  | .tuple [.handle _ _ _ name, .nat position] => [name, position]
  | _ => []

/-- **The condition on what the program gives, at a chooser**: where the speaking group's
program at the wire returns against the chooser that gives a coin, with a path along which the
hearing at leaf payloads ends, its result gives first the transcript at which that hearing ends;
true where the program does not return or the hearing does not end. The two transcripts are
compared by a shape, the stage's unless another is given. -/
noncomputable def givesAt (hearer decision speaker : Resolved) (vector : List Nat)
    (coin : Fin 3) (shape : Val I.carrier → List Nat := transcriptShape) : Bool :=
  match Speaking.said unanswered (fun before type => some (chooseAt coin before type))
      (programOf speaker vector) [] with
  | some (.tuple (first :: _), path) =>
    match (((namesAt hearer decision).ideal (fun _ => Unit) P.read).hearing ()).advance path with
    | some (.done transcript) => shape transcript.1 == shape first
    | _ => true
  | some (_, path) =>
    match (((namesAt hearer decision).ideal (fun _ => Unit) P.read).hearing ()).advance path with
    | some (.done _) => false
    | _ => true
  | none => true

/-- Whether the hearing at leaf payloads ends along the path with which the program returns. -/
noncomputable def endsAt (hearer decision speaker : Resolved) (vector : List Nat)
    (coin : Fin 3) : Bool :=
  match Speaking.said unanswered (fun before type => some (chooseAt coin before type))
      (programOf speaker vector) [] with
  | some (_, path) =>
    match (((namesAt hearer decision).ideal (fun _ => Unit) P.read).hearing ()).advance path with
    | some (.done _) => true
    | _ => false
  | none => false

-- The honest stage: the compiled side passes at each coin, and the program gives the
-- transcript of the hearing at each (at the coins 0 and 1 below). The code's runs of the honest
-- stage and of each attack are in the modules that the module's documentation names.
example : compiledPasses (hearerAt 3) (decisionAt 3 2) (speakerAt 3) [5, 9, 4] 0 = true ∧
    compiledPasses (hearerAt 3) (decisionAt 3 2) (speakerAt 3) [5, 9, 4] 1 = true := by
  decide +kernel
example : endsAt (hearerAt 3) (decisionAt 3 2) (speakerAt 3) [5, 9, 4] 2 = true ∧
    givesAt (hearerAt 3) (decisionAt 3 2) (speakerAt 3) [5, 9, 4] 2 = true := by
  decide +kernel

/-! ## The law's chooser against the code's coins -/

/-- The seed of the line's hash at a cell under the fixed functions at an offset: the one slot's
byte is the byte of the cell at the offset (`cellByte`), which tells apart two cells whose bytes
have the same sum in another order. -/
def fixedSeed (offset : Nat) (cell : ByteArray) : QuodLibrary.Transport.Seed 1 1 :=
  fun _ _ => ⟨cellByte offset cell.data.toList, Nat.mod_lt _ (by decide)⟩

/-- The root of the line of the verifier in hand at the stage. -/
def stageRoot : ByteArray :=
  providerRoot (treeCode 0 1 .nat 3) [] 0 1 1 1 2 (stageAt 3) (hearerAt 3) (decisionAt 3 2)
      (vectorOf 3) .nat 3

/-- The coin that the law's chooser gives after the commitment of the root 139, at the cells of
the line at the root of the verifier in hand, the empty tag and the claim, under the fixed
functions at an offset. -/
noncomputable def lawCoin (offset : Nat) : Nat :=
  (lineChoose I (digestChunk I 0 1) (slotDraw (Fin 1 → Fin 256) 1 (slotCoin I 1))
    (fun chunks => fixedSeed offset (taggedLine I stageRoot 0 [] claimAt (([], ()), chunks)))
    (fun _ => chooseAt 0 (Message := Heard (List UInt8) OracleLabel fun _ => Digest 1) [])
    [.heard (.oracle vectorLabel (digestOf 139))] positionCoin : Fin 3).val

-- **The law's chooser draws the code's coins**: at the offsets 0, 1 and 2 the code's
-- proofs open the positions 0, 1 and 2, and the chooser on the compiled path, a commitment's
-- chunk being the format of its digest, gives the same.
example : lawCoin 0 = 0 ∧ lawCoin 1 = 1 ∧ lawCoin 2 = 2 := by decide +kernel

-- The honest stage's program gives the transcript of the hearing at the other two coins too.
example : givesAt (hearerAt 3) (decisionAt 3 2) (speakerAt 3) [5, 9, 4] 0 = true ∧
    givesAt (hearerAt 3) (decisionAt 3 2) (speakerAt 3) [5, 9, 4] 1 = true := by
  decide +kernel

end

end QuodLibraryTests.Tree.Speaks
