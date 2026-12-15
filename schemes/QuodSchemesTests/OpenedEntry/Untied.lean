module

public import QuodSchemesTests.OpenedEntry.Prover
import DemonstrandumTests.Support.KernelRfl

/-! A control of the goal of completeness of the opened entry: a speaking group whose transcript
gives the second position in place of the first (`speakerSwapped`), at the same stage.

The tie of the speaking group to the record's prover, a hypothesis of the goal of completeness
(`QuodLibrary.Tree.treeComplete`), fails there: at the true claim and the vector of zeros, which
are related, and at the chooser that gives the length of the path so far as a position, the
hearing ends with the positions one and two, and the swapped program gives two and two
(`swapped_unties`). The prover in hand around that program is checked code; it opens the vector
at twice the second position, not at the sum that the verifier asks, and the verifier in hand
refuses its proof at the offset zero of the line's hash, where it accepts the honest one
(`QuodSchemesTests.OpenedEntry.Prover`).

At a stage whose positions are below three, a slot of one byte does not decode every byte, so the
hypothesis that every coin is drawn at every seed is not carried by `decodes` there; the run of
the library's stage at a kind of three shows the prover giving no proof where the coin misses
(`QuodLibraryTests.Tree.Prover`). -/

namespace QuodSchemesTests.OpenedEntry.Untied

open Demonstrandum Quod.Datum QuodLibrary.Tree OracleSpec OracleComp QuodSchemes.OpenedEntry
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Completeness QuodSchemes.OpenedEntry.Prover
open QuodSchemes.OpenedEntry.Soundness (L check_law)
open QuodSchemesTests.OpenedEntry.Prover (honestRun)

attribute [local instance] QuodSchemes.OpenedEntry.Soundness.coins

@[expose] public section

/-! ## The control: the speaking group's transcript swapped -/

/-- A speaking group that gives the second position in place of the first in its transcript. -/
def speakerSwapped : Resolved :=
  .mk { vocabulary := vocabulary
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨2, [.bool, vector], spokenType,
          ⟨[.ofKind entries.key .send, Core.getCoin.key], []⟩⟩
        body := .mk [
          .op handle (.ofKind entries.key .send) ⟨[], []⟩ [0],
          .op position Core.getCoin.key ⟨[], [position]⟩ [],
          .op position Core.getCoin.key ⟨[], [position]⟩ [],
          .op target Core.getCoin.key ⟨[], [target]⟩ [],
          .compute unit (.tuple []),
          .compute transcript (.tuple [4, 2, 2, 1]),
          .compute (.tuple [unit]) (.tuple [1]),
          .compute spokenType (.tuple [1, 2, 0])] 0 } 0 [] [] [] []

/-- The prover in hand around the swapped speaking group. -/
def proverSwapped : Option Resolved :=
  proverInHand purpose 0 1 3 1 1 1 opening.signature hearer decision speakerSwapped entries .nat
    length

-- The prover in hand around it is checked code, and the verifier in hand refuses its proof at
-- the offset zero.
example : proverSwapped.any (·.checked vocabulary) = true := by decide +kernel
example : proverSwapped.bind (fun prover => (honestRun prover 0 [0, 0, 0, 0]).2) = some false := by
  decide +kernel

-- A slot of one byte decodes every byte as a position below four and a natural below the size,
-- and not as a position below three.
example : everyByte positionCoin = true ∧ everyByte targetCoin = true ∧
    everyByte ⟨.bounded 3, by decide⟩ = false := by
  decide +kernel

/-- A chooser that gives, as a position, the length of the path so far below the vector's
length. -/
noncomputable def chooseByLength (path : LeafPath L 0) (type : CoinTypeOf vocabulary) :
    CoinOf L type :=
  if same : type = positionCoin then
    cast (congrArg (CoinOf L) same.symm)
      (⟨path.length % length, Nat.mod_lt _ (by decide)⟩ : Fin length)
  else Classical.ofNonempty

/-- The position that the chooser by length gives. -/
theorem position_chosen (path : LeafPath L 0) :
    (chooseByLength path positionCoin : Fin length).val = path.length % length :=
  rfl

/-- The run of the swapped speaking group at names against a chooser of coins. -/
theorem swapped_run (choose : LeafPath L 0 → (type : CoinTypeOf vocabulary) → CoinOf L type) :
    (simulateQ (namesSpeaker L 0 length entriesLabel choose)
      (meaning L speakerSwapped [0, 1] [.bool true, encode L.carrier witnessType zeroVector])).run
        [] =
    let first := choose (sentPath zeroVector) positionCoin
    let second := choose (sentPath zeroVector ++ [.coin positionCoin first]) positionCoin
    let drawn := choose (sentPath zeroVector ++ [.coin positionCoin first,
      .coin positionCoin second]) targetCoin
    pure (.tuple [.tuple [.handle entries.key [] [] 0, .nat second.val, .nat second.val,
        .nat drawn.val], .tuple [], .tuple [.tuple []]],
      sentPath zeroVector ++ [.coin positionCoin first, .coin positionCoin second,
        .coin targetCoin drawn]) := by
  kernel_rfl

/-- **The tie fails at the swapped speaking group**: at the true claim and the vector of zeros,
which are related, and at the chooser by length, the hearing ends with the positions one and two,
and the swapped program gives two and two. -/
theorem swapped_unties : ¬ ∀ (tagged : List UInt8 × El L.carrier .bool)
    (known : El L.carrier witnessType),
    relates L scheme.relation scheme.naturals
      [encode L.carrier .bool tagged.2, encode L.carrier witnessType known] →
    TreeSpeaksAs L 0 length entriesLabel
      (meaning L speakerSwapped (scheme.naturals ++ List.range 2)
        [encode L.carrier .bool tagged.2, encode L.carrier witnessType known])
      (leafHearing table 0 hearer decision [] .bool tagged) (tableComplete.speak tagged known) := by
  intro tied
  have related : relates L scheme.relation scheme.naturals
      [encode L.carrier .bool true, encode L.carrier witnessType zeroVector] :=
    relates_zeros check_law.zero
  have spoken : (leafHearing table 0 hearer decision [] .bool ([], true)).spokenPath
      (tableComplete.speak ([], true) zeroVector) chooseByLength [] =
      let held : Provider.Unsalted (TreePayload L 0) entriesLabel := ((), witnessLeaves zeroVector)
      let first := chooseByLength [.heard (.oracle entriesLabel held)] positionCoin
      let second := chooseByLength [.heard (.oracle entriesLabel held), .coin positionCoin first]
        positionCoin
      let drawn := chooseByLength [.heard (.oracle entriesLabel held), .coin positionCoin first,
        .coin positionCoin second] targetCoin
      some (fullPath held first second drawn,
        (openedView first second drawn, [⟨entriesLabel, held⟩])) := by
    rw [leaf_hearing]
    rfl
  obtain ⟨rest, run⟩ := tied ([], true) zeroVector related chooseByLength _ _ spoken
  have same := (OracleComp.pure_inj _ _).mp ((swapped_run chooseByLength).symm.trans run)
  simp only [Prod.mk.injEq, Val.tuple.injEq, List.cons.injEq, openedView] at same
  have positions := same.1.1.2.1
  rw [position_chosen, position_chosen] at positions
  injection positions with lengths
  simp at lengths
  exact absurd lengths (by decide)

end

end QuodSchemesTests.OpenedEntry.Untied
