module

public import QuodLibraryTests.Transport.Opening.Run
public import QuodLibrary.Transport.Opening.Sender
public import Demonstrandum.Bridge.Opening.Shares

/-! A setup that arrives in the claim, and both sides of the laws of the wrappers, run.

A commitment that takes a key (`keyed`): the key stands in the commitment, and a check against
another key fails. The key is the second part of the claim. It reaches the prover's programs and
the verifier's check by the parameter of the packages, which the wrapper reads from the claim, so
the bytes and the verdict follow it. The slot of the setups has code exactly where each path leads
to the type that the use takes.

Then both sides of the two laws of the wrappers (`verifierDef_process`, `senderDef_process`) are
run at fixed functions, at this commitment and at the two of the stage: the outcome, and the cells
and the hashes asked, in order (`verifierAgrees`, `proverAgrees`). At a setup that is not the one of
the claim, the sides differ. -/

namespace QuodLibraryTests.Commitment.Setups

open Quod.Datum QuodLibrary QuodLibrary.Transport QuodLibrary.Commitment Demonstrandum
  Demonstrandum.Opening OracleSpec OracleComp
open QuodLibraryTests.Transport.Opening.Run
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorAt runNoted)
open QuodLibraryTests.FixedRun (Asked)

@[expose] public section

/-- The commitment to a payload with a key before it: the two, in the clear. -/
def keyedType (key : Ty) (kind : KindDecl) : Ty := .tuple [key, kind.payload]

/-- The payload in the clear with a key before it, as a verifier has it. -/
def keyed (key : Ty) (kind : KindDecl) : CommitmentCode :=
  let clear := Clear.code [] [] kind
  let naturals := kind.statics.naturals
  let com := keyedType key kind
  { clear with
    setup := key
    com
    check := Resolved.closed clear.vocabulary naturals
      [key, com, kind.index, kind.answer, Core.unit] .bool
      ⟨[], []⟩ ((Binders.Code.compute (V := Nat) key (.project 1 0) fun said =>
        .compute .bool (.function Core.dataEq.key ⟨[], [key]⟩ [said, 0]) fun same =>
        .branch .bool same (.ret same)
          (.compute kind.payload (.project 1 1) fun payload => Clear.checkCode kind payload 2 3)
          .ret).body 5) }

/-- What a prover runs of the payload in the clear with a key before it. -/
def keyedCommitting (key : Ty) (kind : KindDecl) : CommittingCode :=
  let clear := Clear.code [] [] kind
  let naturals := kind.statics.naturals
  let com := keyedType key kind
  { Clear.committing [] [] kind with
    commit := Resolved.closed clear.vocabulary naturals [key, kind.payload]
      (.tuple [com, Core.unit])
      ⟨[], []⟩ ((Binders.Code.compute (V := Nat) Core.unit (.tuple []) fun nothing =>
        .compute com (.tuple [0, 1]) fun made =>
        .compute (.tuple [com, Core.unit]) (.tuple [made, nothing]) .ret).body 2)
    present := Resolved.closed clear.vocabulary naturals [key, kind.payload, Core.unit, kind.index]
      Core.unit ⟨[], []⟩ ((Binders.Code.ret (V := Nat) 2).body 4) }

/-- The use of the kind by the payload in the clear with a key of naturals. -/
def keyedUses : List Use := [⟨kind, keyed .nat kind⟩]

/-- What a prover runs of it. -/
def keyedRuns (_ : Use) : CommittingCode := keyedCommitting .nat kind

/-- The use of the kind by the payload in the clear with a key, with what a prover runs of it. -/
abbrev keyedCommitted : List CommittingUse := committingUses keyedRuns keyedUses

/-- The unit and then the key. -/
def keyClaim : Ty := .tuple [Core.unit, .nat]

/-- The claim with a key, and where the key is. -/
def at_ (key : Nat) : Stated := ⟨keyClaim, .tuple [.tuple [], .nat key], fun _ => [some [1]]⟩

example : keyedCommitted.all (fun use => use.code.serves (jointAt 3) use.kind &&
    use.committing.serves use.code (jointAt 3) use.kind) = true := by
  decide +kernel
example : [(checkingPackage (jointAt 3) keyedUses).check,
    (committingPackage (jointAt 3) keyedCommitted).check].map
    passed = [true, true] := by decide +kernel
-- Control: the programs of the payload in the clear without a key do not serve beside that code.
example : (Clear.committing [] [] kind).serves (keyed .nat kind) (jointAt 3) kind = false := by
  decide +kernel

/-- The proofs of the vector 5, 9, 4 at two keys, and the verdicts on them. -/
def proofAt (key : Nat) : Option (List UInt8) := proof 2 [5, 9, 4] keyedCommitted (at_ key)

-- The key is in the bytes: the commitment is made at the setup of the claim.
example : [proofAt 7, proofAt 8] =
    [some [4, 7, 5, 9, 4, 1, 4, 1, 4], some [4, 8, 5, 9, 4, 1, 5, 1, 5]] := by decide +kernel
-- Each is accepted at its own claim.
example : [7, 8].map (fun key => (proofAt key).bind (verdict 2 · keyedUses (at_ key))) =
    [some true, some true] := by decide +kernel
-- And it is the setup that refuses another key, and not the coin, which the claim moves too: at
-- the claim of 7, a commitment to the same vector with 7 before it is opened at one of the three
-- answers, and one with 8 before it at none.
example : [7, 8].map (fun key => [5, 9, 4].map fun entry =>
    verdict 2 [4, key, 5, 9, 4, 1, entry, 1, entry] keyedUses (at_ 7)) =
      [[some false, some false, some true], [some false, some false, some false]] := by
  decide +kernel

-- The slot of the setups has code exactly where each path leads to the type that the use takes:
-- here at the key; not at the unit, past the end, at no path, or at a number of paths that is not
-- that of the uses.
example : [[some [1]], [some [0]], [some [2]], [none], [], [some [1], none]].map (fun paths =>
    (setupsDef? (jointAt 3) 0 keyClaim keyedUses paths).isSome) =
      [true, false, false, false, false, false] := by decide +kernel
-- And that code checks.
example : (setupsDef? (jointAt 3) 0 keyClaim keyedUses [some [1]]).any (passed ·.check) = true := by
  decide +kernel

/-! ## Both sides of the laws of the wrappers

`verifierDef_process` and `senderDef_process` are statements. Here each side is run at fixed
functions: the outcome, and the cells and the hashes asked, in order. The theory's side takes the
test and the programs that the code of the uses gives (`testOf`, `programsOf`), at the setups. -/

/-- What a run from nothing noted shows: an outcome as numbers, and the cells and the hashes asked,
in order. -/
def shown (ran : StateM (List Asked) (Except Ending (Val J.carrier))) :
    List Nat × List Asked :=
  let (outcome, asked) := ran.run []
  (match outcome with
    | .ok (.bytes said) => 0 :: said.data.toList.map UInt8.toNat
    | .ok _ => [0]
    | .error .reject => [1]
    | .error .stop => [2]
    | .error .fault => [3],
    asked)

/-- The line's hash is admitted at no sizes and no types. -/
theorem admitted : admits (jointAt 3) (QuodLibrary.Transport.hash 1 1) [] [] = true := by
  decide +kernel

/-- The line of a claim. -/
def lineOf (stated : Stated) : List UInt8 :=
  match decode J.carrier (stated.family []) stated.value with
  | some value => QuodLibrary.Transport.lineInput J 0 [] (stated.family []) ⟨#[]⟩ value
  | none => []

/-- The two sides agree on the proofs at three offsets of the line's hash. -/
def verifierAgrees (uses : List Use) (stated : Stated) (setups : SetupsOf J uses)
    (proofs : List (List UInt8)) : Bool :=
  [0, 1, 2].all fun offset => proofs.all fun proof =>
    let code := verifier uses stated [] [.bytes ⟨#[]⟩, stated.value, .bytes ⟨proof.toArray⟩]
    let theory := verifierProcess J 0 (QuodLibrary.Transport.lineDraw J 1 1)
      (QuodLibrary.Transport.lineCell J admitted root.data.toList (lineOf stated)) (groundsOf uses)
      (Opening.testOf J setups) (meaning J (hearerAt 3) [] [stated.value])
      (fun view => meaning J (decisionAt 3 2) [] [stated.value, view]) proof
    shown (runNoted J offset code) == shown (runNoted J offset theory)

/-- The two sides of the prover's wrapper agree at three offsets of the line's hash. -/
def proverAgrees (uses : List Use) (runs : Use → CommittingCode) (stated : Stated)
    (setups : SetupsOf J uses) : Bool :=
  let witness := Val.sequence #[.nat 5, .nat 9, .nat 4]
  [0, 1, 2].all fun offset =>
    let code := prover (committingUses runs uses) stated [] [.bytes ⟨#[]⟩, stated.value, witness]
    let theory := QuodLibrary.Transport.senderProcess J 0 admitted root.data.toList (lineOf stated)
      ((·.1) <$> (simulateQ (committing J (groundsOf uses) (Opening.programsOf J setups runs))
        (meaning J (speakerAt 3) [] [stated.value, witness] >>= fun result =>
          meaning J (decisionAt 3 2) [] [stated.value, givenView J result])).run [])
    shown (runNoted J offset code) == shown (runNoted J offset theory)

/-- Proofs for the tree: the prover's, and controls. -/
def treeProofs : List (List UInt8) := [[1, 135, 3, 4, 1, 35, 3, 4, 1, 35],
  [1, 135, 3, 5, 10, 23, 3, 5, 10, 23], [1, 135, 3, 4, 1, 35, 3, 4, 2, 35],
  [1, 135, 3, 4, 1, 35], [1, 135, 3, 4, 1, 35, 3, 4, 1, 35, 0], [], [7], [1, 135]]

/-- Proofs for the keyed commitment: the prover's at the keys 7 and 8, and controls. -/
def keyedProofs : List (List UInt8) := [[4, 7, 5, 9, 4, 1, 4, 1, 4], [4, 8, 5, 9, 4, 1, 5, 1, 5],
  [4, 7, 5, 9, 4, 1, 5, 1, 5], [4, 7, 5, 9, 4, 1, 4], [4, 7, 5, 9, 4]]

example : verifierAgrees uses {} ((), ()) treeProofs = true := by decide +kernel
example : verifierAgrees keyedUses (at_ 7) ((7 : Nat), ()) keyedProofs = true := by decide +kernel
example : proverAgrees uses runs {} ((), ()) = true := by decide +kernel
example : proverAgrees clear clearRuns {} ((), ()) = true := by decide +kernel
example : proverAgrees keyedUses keyedRuns (at_ 7) ((7 : Nat), ()) = true := by decide +kernel
-- Control: at a setup that is not the one of the claim, the sides differ. This is the premise
-- `carried`.
example : [verifierAgrees keyedUses (at_ 7) ((8 : Nat), ()) keyedProofs,
    proverAgrees keyedUses keyedRuns (at_ 7) ((8 : Nat), ())] =
    [false, false] := by decide +kernel

-- Control: the law that the setup of a use is the empty tuple (`Opening.setup_unit`) asks a code
-- with the empty tuple for its setup. The keyed code has a natural, and its setup is the key.
example : (keyed .nat kind).setup ≠ Core.unit := by decide +kernel

end

end QuodLibraryTests.Commitment.Setups
