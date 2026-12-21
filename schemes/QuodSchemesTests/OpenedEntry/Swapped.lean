module

public import QuodSchemesTests.OpenedEntry.Prover
import DemonstrandumTests.Support.KernelRfl

/-! A control of the goal of completeness of the opened entry: a speaking group whose transcript
gives the second position in place of the first (`speakerSwapped`), at the same stage.

The bound of the speaking group's program, a hypothesis of the goal of completeness
(`QuodLibrary.Provider.hashedComplete`), fails there, by its condition that the program gives the
transcript of the hearing: at the true claim and the vector of zeros, which are related, and at
the chooser that gives the length of the path so far as a position, the hearing ends with the
positions one and two, and the swapped program gives two and two (`swapped_fails`). The prover
in hand around that program is checked code; it opens the vector at twice the second position,
not at the sum that the verifier asks, and the verifier in hand refuses its proof at the offset
zero of the line's hash, where it accepts the honest one
(`QuodSchemesTests.OpenedEntry.Prover`).

A slot of one byte reduces to a position below four and to a natural below the size, both sizes
that divide the number of values of a byte, and to a position below three, a size up to
sixteen; it reduces to no natural below 255, so a stage that draws one is not admitted over the
line. -/

namespace QuodSchemesTests.OpenedEntry.Swapped

open Demonstrandum Quod.Datum QuodLibrary.Tree OracleSpec OracleComp QuodSchemes.OpenedEntry
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Completeness QuodSchemes.OpenedEntry.Prover
open QuodSchemes.OpenedEntry.Soundness (L check_law)
open QuodLibrary.Provider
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

-- A slot of one byte reduces to a position below four, a natural below the size and a position
-- below three, and not to a natural below 255.
example : slotSupports 1 positionCoin = true ∧ slotSupports 1 targetCoin = true ∧
    slotSupports 1 (⟨.bounded 3, by decide⟩ : CoinTypeOf vocabulary) = true ∧
    slotSupports 1 (⟨.bounded 255, by decide⟩ : CoinTypeOf vocabulary) = false := by
  decide +kernel

/-- A chooser that gives, as a position, the length of the path so far below the vector's
length. -/
noncomputable def chooseByLength (path : PayloadPath L (TreePayload L 0))
    (type : CoinTypeOf vocabulary) : CoinOf L type :=
  if same : type = positionCoin then
    cast (congrArg (CoinOf L) same.symm)
      (⟨path.length % length, Nat.mod_lt _ (by decide)⟩ : Fin length)
  else Classical.ofNonempty

/-- The position that the chooser by length gives. -/
theorem position_chosen (path : PayloadPath L (TreePayload L 0)) :
    (chooseByLength path positionCoin : Fin length).val = path.length % length :=
  rfl

/-- The path of the speaking group at the wire after the oracle message of a witness. -/
noncomputable abbrev sentPath (known : El L.carrier witnessType) :
    PayloadPath L (TreePayload L 0) :=
  [.heard (.oracle entriesLabel ((),
    vectorLeaves L 0 length entriesLabel (encode L.carrier witnessType known)))]

/-- The run of the swapped speaking group at the wire at names against a chooser of coins. -/
theorem swapped_said (choose : PayloadPath L (TreePayload L 0) → (type : CoinTypeOf vocabulary) →
      CoinOf L type) :
    Speaking.said (m := Option) ⟨fun _ => none⟩ (fun before type => some (choose before type))
      (namesSpeaking L 0 entriesLabel (vectorLeaves L 0 length entriesLabel)
        (meaning L speakerSwapped [0, 1] [.bool true, encode L.carrier witnessType zeroVector]))
        [] =
    let first := choose (sentPath zeroVector) positionCoin
    let second := choose (sentPath zeroVector ++ [.coin positionCoin first]) positionCoin
    let drawn := choose (sentPath zeroVector ++ [.coin positionCoin first,
      .coin positionCoin second]) targetCoin
    some (.tuple [.tuple [.handle entries.key [] [] 0, .nat second.val, .nat second.val,
        .nat drawn.val], .tuple [], .tuple [.tuple []]],
      sentPath zeroVector ++ [.coin positionCoin first, .coin positionCoin second,
        .coin targetCoin drawn]) := by
  kernel_rfl

/-- **The bound fails at the swapped speaking group**: at the true claim and the vector of
zeros, which are related, and at the chooser by length, the hearing ends with the positions one
and two, and the swapped program gives two and two. -/
theorem swapped_fails : ¬ ∀ (tagged : List UInt8 × El L.carrier .bool)
    (known : El L.carrier witnessType),
    relates L scheme.relation scheme.naturals
      [encode L.carrier .bool tagged.2, encode L.carrier witnessType known] →
    FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
      (payloadHearing table (chunkChecking L 0 1) 0 hearer decision scheme.naturals .bool tagged)
      (namesSpeaking L 0 entriesLabel (vectorLeaves L 0 length entriesLabel)
        (meaning L speakerSwapped (scheme.naturals ++ List.range 2)
          [encode L.carrier .bool tagged.2, encode L.carrier witnessType known]))
      (HashedCompiles table (chunkChecking L 0 1) (chunkOpener L 0 1) 0
        (openingsAt entriesLabel 1) hearer decision scheme.naturals .bool tagged) 0 := by
  intro bound
  have related : relates L scheme.relation scheme.naturals
      [encode L.carrier .bool true, encode L.carrier witnessType zeroVector] :=
    relates_zeros check_law.zero
  have run := swapped_said chooseByLength
  obtain ⟨result, path, transcript, said, reached, ⟨rest, given⟩, -⟩ :=
    ((bound ([], true) zeroVector related).chosen chooseByLength)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans said))
  have closed : payloadHearing table (chunkChecking L 0 1) 0 hearer decision scheme.naturals
      .bool ([], true) = idealHearing := leaf_hearing ([], true)
  rw [closed] at reached
  obtain ⟨held, first, second, drawn, along, rfl⟩ := idealHearing_done reached
  simp only [sentPath, fullPath, List.cons_append, List.nil_append, List.cons.injEq] at along
  simp only [Val.tuple.injEq, List.cons.injEq, openedView] at given
  have heard : chooseByLength (sentPath zeroVector) positionCoin = first :=
    eq_of_heq (Path.Step.coin.inj along.2.1).2
  have gave := Val.nat.inj given.1.2.1
  rw [position_chosen, ← heard, position_chosen] at gave
  exact absurd gave (by decide)

end

end QuodSchemesTests.OpenedEntry.Swapped
