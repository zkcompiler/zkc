module

public import QuodSchemes.OpenedEntry.Committed.Prover
public import QuodSchemesTests.OpenedEntry.Committed.Prover
import DemonstrandumTests.Support.KernelRfl

/-! The controls of the goal of completeness of the opened entry over the wrappers of commitments
(`QuodSchemes.OpenedEntry.Committed.Prover.complete_holds`): the honest run computed by the kernel,
without that theorem, and the scheme's sender in hand around two other speaking groups (`around`).

**The scheme's prover.** At the true claim and the vector of zeros, which are related, the honest
run from caches that hold an answer to every query is an acceptance with certainty
(`honest_accepted`), and at the fixed functions of the test library the verifier accepts the
prover's proof at four offsets of the line's hash. At a vector of ones, which is not related, the
prover gives no proof.

**A speaking group that commits another vector** (`speakerFives`): it sends the vector of fives
whatever its witness is. The sender in hand around it is checked code and performs what the table
serves, and the conclusion of acceptance is false of it: from the same caches the honest run is a
refusal with certainty (`fives_refused`, `fives_unaccepted`).

**A speaking group whose transcript gives another position** (`speakerSwapped`): the second in place
of the first. The premise of the speaking group fails there (`swapped_fails`): at the chooser that
gives the length of the path so far as a position, the hearing ends with the positions one and two,
and the program gives two and two. The sender in hand around it opens the vector at twice the second
position: at the vector five, zero, zero, zero and the offset one, the verifier refuses its proof,
where it accepts the scheme's. At the vector of zeros the two give the same proof: a proof writes no
position, and every leaf of that tree is the same.

A slot of one byte reduces to a position below four and to a natural below the size, both sizes that
divide the number of values of a byte, and to a position below three, a size up to sixteen; it
reduces to no natural below 255, so a stage that draws one is not admitted over the line. -/

namespace QuodSchemesTests.OpenedEntry.Committed.Speakers

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodLibrary.Transport (Seed lineRoot senderInHand)
open QuodLibrary.HashTree (Digest)
open QuodLibraryTests (cellByte)
open QuodLibraryTests.VectorStage (byteSum digestOf)
open QuodSchemes.OpenedEntry.Committed
open QuodSchemes.OpenedEntry.Committed.Protocol QuodSchemes.OpenedEntry.Committed.Generated
open QuodSchemes.OpenedEntry.Committed.Evidence QuodSchemes.OpenedEntry.Committed.Relation
open QuodSchemes.OpenedEntry.Committed.Tree (grounds)
open QuodSchemes.OpenedEntry.Committed.Stage (L Answers side)
open QuodSchemes.OpenedEntry.Committed.Speaker (Named spokenType)
open QuodSchemesTests.OpenedEntry.Committed.Prover (proofOn verdictOn)

attribute [local instance] Stage.coins

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer decisionCode speakerCode

@[expose] public section

/-! ## The sender in hand around a speaking group -/

/-- The sender in hand at the scheme's sizes, around a program of a speaking group. -/
def around (speaker : Resolved) : Resolved :=
  senderInHand vocabulary uses [] (lineRoot purpose) 0 1 3 speaker decision setupsReader 0 [0, 1]
    [.bool, vector, transcript, unit, .tuple [unit]]

/-- A program of the type of the scheme's speaking group, with a body. -/
def speaking (body : List Statement) : Resolved :=
  .mk { vocabulary := vocabulary
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨2, [.bool, vector], spokenType,
          ⟨[.ofKind entries.key .send, Core.getCoin.key], []⟩⟩
        body := .mk body 0 } 0 [] [] [] []

/-- The honest run at the true claim and the vector of zeros, with a prover. -/
noncomputable abbrev honest (prover : Resolved) :=
  table.model.honest verifierCode prover [] .bytes [.bytes ⟨#[]⟩, .bool true]
    (.sequence #[.nat 0, .nat 0, .nat 0, .nat 0])

/-- The cache of the line's hash that holds a seed at every line: at each place, the byte that the
test library's line gives at that place. -/
def fullLine : (ByteArray →ₒ Seed 1 3).QueryCache :=
  ⟨fun line => some fun place _ =>
    ⟨cellByte place.val line.data.toList, Nat.mod_lt _ (by decide)⟩⟩

/-- The cache of the tree's hash that holds the test library's answer at every query: at a leaf,
one more than the sum of its bytes; at a node, three times the left byte, the right byte and
seven. -/
def fullHash : table.prim.QueryCache := ⟨fun
  | .inl (.inl bytes) => some (show Digest 1 from digestOf (byteSum 1 bytes))
  | .inl (.inr (left, right)) =>
    some (show Digest 1 from digestOf (3 * (left 0).val + (right 0).val + 7))
  | .inr asked => nomatch asked⟩

/-! ## The scheme's prover -/

-- The statement of the goal at the scheme's assembly.
example : statement request ⟨1, by decide⟩ := Prover.complete_holds
-- The scheme's prover is the sender in hand around the scheme's speaking group.
example : around speaker = proverCode := rfl

/-- **From the full caches, the honest run of the scheme's prover is an acceptance with
certainty.** -/
theorem honest_accepted : (honest proverCode).run (table.state fullLine fullHash) =
    pure (true, table.state fullLine fullHash) := by
  kernel_rfl

-- At four offsets of the line's hash, the proof of the vector of zeros is accepted; of a vector of
-- ones, which is not related to the true claim, the prover gives none.
example : (List.range 4).map (fun offset => (proofOn proverCode offset true [0, 0, 0, 0]).bind
    (verdictOn verifierCode offset true)) = List.replicate 4 (some true) := by decide +kernel
example : (List.range 4).map (proofOn proverCode · true [1, 1, 1, 1]) =
    List.replicate 4 none := by decide +kernel

/-! ## A speaking group that commits another vector -/

/-- A speaking group that sends the vector of fives as the kind's oracle message, whatever its
witness is. -/
def speakerFives : Resolved := speaking [
  .compute .nat (.natural (.literal 5)),
  .compute vector (.sequence [0, 0, 0, 0]),
  .op handle (.ofKind entries.key .send) ⟨[], []⟩ [0],
  .op position Core.getCoin.key ⟨[], [position]⟩ [],
  .op position Core.getCoin.key ⟨[], [position]⟩ [],
  .op target Core.getCoin.key ⟨[], [target]⟩ [],
  .compute unit (.tuple []),
  .compute transcript (.tuple [4, 3, 2, 1]),
  .compute (.tuple [unit]) (.tuple [1]),
  .compute spokenType (.tuple [1, 2, 0])]

-- The sender in hand around it is checked code and performs what the table serves.
example : (around speakerFives).checked vocabulary false = true ∧
    (around speakerFives).signature.interface.keys ⊆ table.served := by decide +kernel

/-- From the full caches, the honest run with it is a refusal with certainty. -/
theorem fives_refused : (honest (around speakerFives)).run (table.state fullLine fullHash) =
    pure (false, table.state fullLine fullHash) := by
  kernel_rfl

/-- **The conclusion of acceptance is false of the sender in hand around it**, at a claim and a
witness that are related. -/
theorem fives_unaccepted : ¬ ∀ ended ∈ support ((honest (around speakerFives)).run
    (table.state fullLine fullHash)), ended.1 = true := by
  rw [fives_refused]
  intro all
  cases all _ (mem_support_pure_iff _ _ |>.mpr rfl)

/-! ## A speaking group whose transcript gives another position -/

/-- A speaking group that gives the second position in place of the first in its transcript. -/
def speakerSwapped : Resolved := speaking [
  .op handle (.ofKind entries.key .send) ⟨[], []⟩ [0],
  .op position Core.getCoin.key ⟨[], [position]⟩ [],
  .op position Core.getCoin.key ⟨[], [position]⟩ [],
  .op target Core.getCoin.key ⟨[], [target]⟩ [],
  .compute unit (.tuple []),
  .compute transcript (.tuple [4, 2, 2, 1]),
  .compute (.tuple [unit]) (.tuple [1]),
  .compute spokenType (.tuple [1, 2, 0])]

-- The sender in hand around it is checked code and performs what the table serves.
example : (around speakerSwapped).checked vocabulary false = true ∧
    (around speakerSwapped).signature.interface.keys ⊆ table.served := by decide +kernel

-- At the vector five, zero, zero, zero and the offset one, the proof of the scheme's prover, which
-- the verifier accepts, and the proof of the sender around the swapped group, which it refuses.
example : proofOn proverCode 1 true [5, 0, 0, 0] = some [1, 96, 3, 0, 6, 11] ∧
    verdictOn verifierCode 1 true [1, 96, 3, 0, 6, 11] = some true ∧
    proofOn (around speakerSwapped) 1 true [5, 0, 0, 0] = some [1, 96, 3, 0, 1, 26] ∧
    verdictOn verifierCode 1 true [1, 96, 3, 0, 1, 26] = some false := by decide +kernel

-- At the vector of zeros the two give the same proof, at each of four offsets.
example : (List.range 4).map (proofOn (around speakerSwapped) · true [0, 0, 0, 0]) =
    (List.range 4).map (proofOn proverCode · true [0, 0, 0, 0]) := by decide +kernel

/-- A message on the wire: a chunk, or at a label a commitment. -/
abbrev Wire := Heard (List UInt8) OracleLabel (ComOf L grounds)

/-- A chooser that gives, as a position, the length of the path so far below the vector's
length. -/
noncomputable def chooseByLength (path : Path Wire (CoinTypeOf vocabulary) (CoinOf L))
    (type : CoinTypeOf vocabulary) : CoinOf L type :=
  if same : type = positionCoin then
    cast (congrArg (CoinOf L) same.symm)
      (⟨path.length % length, Nat.mod_lt _ (by decide)⟩ : Fin length)
  else Classical.ofNonempty

/-- The position that the chooser by length gives. -/
theorem position_chosen (path : Path Wire (CoinTypeOf vocabulary) (CoinOf L)) :
    (chooseByLength path positionCoin : Fin length).val = path.length % length :=
  rfl

/-- The payload of the vector of zeros, as it is read back from its value. -/
noncomputable def zeros : SentOf L grounds entriesLabel :=
  (sent? L grounds entriesLabel (encode L.carrier witnessType zeroVector)).get (by decide +kernel)

/-- The path of the speaking group at names after the oracle message of the vector of zeros. -/
noncomputable abbrev sentPath : Path (Named L) (CoinTypeOf vocabulary) (CoinOf L) :=
  [.heard (.oracle entriesLabel ((), zeros))]

/-- What the swapped speaking group says at names against a chooser of coins and at a tape, at the
true claim and the vector of zeros: along the path of the three coins chosen, the view of the second
position twice. -/
theorem swapped_said (fixed : (operation : Operation L) → Option (El L.carrier operation.reply))
    (choose : Path (Named L) (CoinTypeOf vocabulary) (CoinOf L) →
      (type : CoinTypeOf vocabulary) → CoinOf L type) (tape : Tape L) :
    Speaking.said (fixedAll L fixed) (fun path type => some (choose path type))
      ((·.1) <$> (simulateQ (speakingNames L grounds 0)
        (givenView L <$> resolved L tape (meaning L speakerSwapped [0, 1]
          [encode L.carrier .bool true, encode L.carrier witnessType zeroVector]))).run 0) [] =
    let first : Fin length := choose sentPath positionCoin
    let second : Fin length := choose (sentPath ++ [.coin positionCoin first]) positionCoin
    let drawn : Fin size := choose (sentPath ++ [.coin positionCoin first,
      .coin positionCoin second]) targetCoin
    some (openedView second second drawn, fullPath ((), zeros) first second drawn) := by
  kernel_rfl

/-- **The premise of the speaking group fails at the swapped program**: at every table and every
tape, at the true claim and the vector of zeros, which are related, and at the chooser by length,
the hearing ends with the positions one and two, and the program gives two and two. -/
theorem swapped_fails (answers : Answers) (tape : Tape L) :
    ¬ ∀ (choose : Path Wire (CoinTypeOf vocabulary) (CoinOf L) →
      (type : CoinTypeOf vocabulary) → CoinOf L type), ∃ output,
    Ends (((namesOf L 0 Generated.hearer decision [] .bool).over
        (Provider.Unsalted (SentOf L grounds))).hearing true)
      (fun transcript view => view = transcript.1 ∧
        ((namesOf L 0 Generated.hearer decision [] .bool).ideal
          (fun _ => Unit) (Tree.sent L).read).accepts true transcript output)
      (Speaking.said (fixedAll L (table.fixedAt answers))
        (fun path type => some (choose (Path.mapHeard
          (Heard.mapHandle ((Tree.prover L).root (side answers))) path) type))
        ((·.1) <$> (simulateQ (speakingNames L grounds 0)
          (givenView L <$> resolved L tape (meaning L speakerSwapped [0, 1]
            [encode L.carrier .bool true,
              encode L.carrier witnessType zeroVector]))).run 0) []) := by
  intro passes
  obtain ⟨output, result, path, transcript, said, reached, given, -⟩ := passes chooseByLength
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((swapped_said _ _ _).symm.trans said))
  have closed := idealNames_hearing (I := L) (Tree.sent L).read (fun _ => Unit) 0 ([], true)
  obtain ⟨held, first, second, drawn, along, rfl⟩ := idealHearing_done
    ((congrArg (fun hearing => Hearing.advance hearing _) closed).symm.trans reached)
  simp only [fullPath, List.cons.injEq] at along
  simp only [openedView, Val.tuple.injEq, List.cons.injEq] at given
  have heard := eq_of_heq (Path.Step.coin.inj along.2.1).2
  have gave := Val.nat.inj given.2.1
  rw [position_chosen, ← heard, position_chosen] at gave
  exact absurd (show (2 : Nat) = 1 from gave) (by decide)

/-! ## The coins that a slot gives -/

-- A slot of one byte reduces to a position below four, a natural below the size and a position
-- below three, and not to a natural below 255.
example : slotSupports L 1 positionCoin = true ∧ slotSupports L 1 targetCoin = true ∧
    slotSupports L 1 (⟨.bounded 3, by decide⟩ : CoinTypeOf vocabulary) = true ∧
    slotSupports L 1 (⟨.bounded 255, by decide⟩ : CoinTypeOf vocabulary) = false := by
  decide +kernel

end

end QuodSchemesTests.OpenedEntry.Committed.Speakers
