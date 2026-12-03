import Zkc.Tests.Core.Deployment.LineCarries

/-!
A scheme whose message is composed of more than one leaf, in the kernel.

The scheme whose response is a pair (`pairDecl`) holds the commitment, a point, and the pair
`(z, c = z)` of the type `(scalar, bool)`, which is not one leaf: its format is the scalar's
leaf followed by the Boolean's, the index `fin 2` (`pair_leaf_types`). Its layout is the
fixtures' with the leaf of `fin 2` (`pairLayoutModule`). Its record holds a leaf for every leaf
type of what the proof holds (`pair_holds_its_leaves`, `pair_leaf_for_each_type`). On the
prover's wire of the scheme's run at the witness `7`, the statement `13` and the nonce `5`
(the commitment `9`, the challenge `3`, the response `4` with the flag `false`) the transport
read as it comes writes the units `[9, 4, 0]` (`pair_wire_written`), and the format of the
pair reads its two units back, the second by the leaf at `fin 2`
(`pair_reads_back_the_units`).

The layout meets the layout's law (`pairLayout_lawful`). The leaf of `fin 2` has two valid
values, so its law is two evaluations of the admitted reader, each on the value followed by
any units (`bit_zero_reads`, `bit_one_reads`); the scalar's and the point's leaves have the
law by the terms typed by hand (`LineCarries.lean`). So the transport read as it comes carries
every wire of this record whose values cross (`pair_transport_carries`): the law of three
leaves is the law of the pair, by the composition's theorem. The same run is evaluated
natively end to end in `Zkc/Tests/CoreExec/LineLeaves.lean`: the verifier reads the proof back
and accepts it; with the controls of a missing leaf, a value that does not cross and a reader
that is not the writer's inverse.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

set_option maxRecDepth 16000

theorem pair_resolves : (linesOf pairDecl).isSome = true := by decide +kernel

/-- The record of the scheme whose response is a pair. -/
@[irreducible] noncomputable def pairLines : Lines deployVocab :=
  (linesOf pairDecl).get pair_resolves


/-- **The pair is not one leaf**: its format reads the scalar's leaf and the index `fin 2`. -/
theorem pair_leaf_types : dPair.leafTypes = [dScalar, .fin 2] := rfl

/-- **What the proof holds, and the record's leaves**: the commitment and the pair; the leaves
of the point, of the scalar and of the index `fin 2`. -/
theorem pair_holds_its_leaves :
    pairLines.written.map (·.2) = [dPoint, dPair] ∧
      pairLines.leaves.map (·.1) = [dPoint, dScalar, .fin 2] :=
  ⟨by kernel_rfl, by kernel_rfl⟩

/-- **The record has a leaf for every leaf type of every type that the proof holds.** -/
theorem pair_leaf_for_each_type :
    (pairLines.written.all fun held =>
      held.2.leafTypes.all fun leaf => (pairLines.leaves.find leaf).isSome) = true := by
  decide +kernel

/-- The pair of the run: the response `4` and the flag `false`. -/
def pairOfTheRun : deployModel.Val dPair := ((4 : Nat), (false, ()))

/-- The prover's wire of the scheme's run at the witness `7`, the statement `13` and the nonce
`5`: the commitment `9`, the challenge `3` told at the prover's occurrence, and the pair. -/
def pairSent : Transport.Wire deployModel :=
  [.message ⟨[], ⟨12⟩⟩ dPoint (9 : Nat),
    .told ((⟨[], ⟨13⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar (3 : Nat),
    .message ⟨[], ⟨18⟩⟩ dPair pairOfTheRun]

/-- **The transport read as it comes writes `pairSent`**: the commitment, then the pair as the
response's byte and the flag's. -/
theorem pair_wire_written :
    ((pairLines.streaming deployModel).writes [] pairSent).toOption.bind
      (unitsOf deployModel pairLines) = some [9, 4, 0] := by
  decide +kernel

/-- The layout's unit is a byte. -/
theorem pair_unit : pairLines.unitTy = dByte := by kernel_rfl

/-- **The format of the pair reads its units back**: the response by the scalar's leaf and the
flag by the leaf at `fin 2`, and nothing is left. -/
theorem pair_reads_back_the_units :
    (pairLines.format deployModel dPair).read
        (cast (by rw [pair_unit]) ([4, 0] : List Nat)) =
      .ok (pairOfTheRun, []) := by
  kernel_rfl

/-! ## The law of the layout with the leaf of `fin 2` -/

theorem bitWrite_found :
    (findTypedFnRef admittedSuite ⟨110⟩ [dBit] [dBytes]).isSome = true := by decide +kernel
theorem bitRead_found :
    (findTypedFnRef admittedSuite ⟨111⟩ [dBytes] [readOption dBit]).isSome = true := by
  decide +kernel

@[irreducible] noncomputable def bitWrite :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dBit] [dBytes] :=
  (findTypedFnRef admittedSuite ⟨110⟩ [dBit] [dBytes]).get bitWrite_found
@[irreducible] noncomputable def bitRead :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dBytes] [readOption dBit] :=
  (findTypedFnRef admittedSuite ⟨111⟩ [dBytes] [readOption dBit]).get bitRead_found

theorem bitWrite_key : bitWrite.hdr.key = ⟨110⟩ := by kernel_rfl
theorem bitRead_key : bitRead.hdr.key = ⟨111⟩ := by kernel_rfl

/-- **The admitted program's writer of an index below two, for every value.** -/
theorem bitWrite_gives (v : Nat) :
    bitWrite.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (v : Nat) .nil) = .done (.cons ([v] : List Nat) .nil) := by
  kernel_rfl

/-- **The admitted program's reader of an index below two reads `0` back**, among any units
after it. -/
theorem bit_zero_reads (rest : List Nat) :
    bitRead.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons ((0 :: rest : List Nat)) .nil) = .done (.cons (.inl (0, (1, ()))) .nil) := by
  kernel_rfl

/-- **And `1`.** -/
theorem bit_one_reads (rest : List Nat) :
    bitRead.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons ((1 :: rest : List Nat)) .nil) = .done (.cons (.inl (1, (1, ()))) .nil) := by
  kernel_rfl

/-- The law of a leaf whose two keys the layout with the leaf of `fin 2` names, in a program
that is the fixtures'. A writer and a reader of two types are no leaf: the reader's result has
the writer's type. -/
theorem pair_reads (a : Admitted deployVocab) (same : a = admittedSuite)
    (unitTy τ : deployVocab.Ty) (leaf : LeafRef deployVocab a.program.headers.fns unitTy τ)
    (wkey : leaf.write.hdr.key = ⟨102⟩ ∨ leaf.write.hdr.key = ⟨103⟩ ∨
      leaf.write.hdr.key = ⟨110⟩)
    (rkey : leaf.read.hdr.key = ⟨105⟩ ∨ leaf.read.hdr.key = ⟨106⟩ ∨
      leaf.read.hdr.key = ⟨111⟩) :
    leaf.ReadsBack deployModel (Defs.fnTable deployModel a.program.defs) := by
  rcases wkey with w | w | w <;> rcases rkey with r | r | r
  · exact toy_reads a same unitTy τ leaf (.inl w) (.inl r)
  · exact toy_reads a same unitTy τ leaf (.inl w) (.inr r)
  · subst same
    obtain ⟨⟨wHdr, wMember, wIns, wOuts, _, _⟩, option, ⟨rHdr, rMember, rIns, rOuts, _, _⟩⟩ :=
      leaf
    dsimp only at w r
    have sameW := member_of_key suite_functions_distinct wMember scalarWrite.member
      (w.trans scalarWrite_key.symm)
    have sameR := member_of_key suite_functions_distinct rMember bitRead.member
      (r.trans bitRead_key.symm)
    cases sameW
    cases sameR
    have ofType := wIns.symm.trans scalarWrite.insEq
    cases ofType
    have other := rOuts.symm.trans bitRead.outsEq
    cases other
  · exact toy_reads a same unitTy τ leaf (.inr w) (.inl r)
  · exact toy_reads a same unitTy τ leaf (.inr w) (.inr r)
  · subst same
    obtain ⟨⟨wHdr, wMember, wIns, wOuts, _, _⟩, option, ⟨rHdr, rMember, rIns, rOuts, _, _⟩⟩ :=
      leaf
    dsimp only at w r
    have sameW := member_of_key suite_functions_distinct wMember pointWrite.member
      (w.trans pointWrite_key.symm)
    have sameR := member_of_key suite_functions_distinct rMember bitRead.member
      (r.trans bitRead_key.symm)
    cases sameW
    cases sameR
    have ofType := wIns.symm.trans pointWrite.insEq
    cases ofType
    have other := rOuts.symm.trans bitRead.outsEq
    cases other
  · subst same
    obtain ⟨⟨wHdr, wMember, wIns, wOuts, _, _⟩, option, ⟨rHdr, rMember, rIns, rOuts, _, _⟩⟩ :=
      leaf
    dsimp only at w r
    have sameW := member_of_key suite_functions_distinct wMember bitWrite.member
      (w.trans bitWrite_key.symm)
    have sameR := member_of_key suite_functions_distinct rMember scalarRead.member
      (r.trans scalarRead_key.symm)
    cases sameW
    cases sameR
    have ofType := wIns.symm.trans bitWrite.insEq
    cases ofType
    have other := rOuts.symm.trans scalarRead.outsEq
    cases other
  · subst same
    obtain ⟨⟨wHdr, wMember, wIns, wOuts, _, _⟩, option, ⟨rHdr, rMember, rIns, rOuts, _, _⟩⟩ :=
      leaf
    dsimp only at w r
    have sameW := member_of_key suite_functions_distinct wMember bitWrite.member
      (w.trans bitWrite_key.symm)
    have sameR := member_of_key suite_functions_distinct rMember pointRead.member
      (r.trans pointRead_key.symm)
    cases sameW
    cases sameR
    have ofType := wIns.symm.trans bitWrite.insEq
    cases ofType
    have other := rOuts.symm.trans pointRead.outsEq
    cases other
  · subst same
    obtain ⟨⟨wHdr, wMember, wIns, wOuts, _, _⟩, option, ⟨rHdr, rMember, rIns, rOuts, _, _⟩⟩ :=
      leaf
    dsimp only at w r
    have sameW := member_of_key suite_functions_distinct wMember bitWrite.member
      (w.trans bitWrite_key.symm)
    have sameR := member_of_key suite_functions_distinct rMember bitRead.member
      (r.trans bitRead_key.symm)
    cases sameW
    cases sameR
    have ofType := wIns.symm.trans bitWrite.insEq
    cases ofType
    have ofUnit := wOuts.symm.trans bitWrite.outsEq
    cases ofUnit
    have ofOption := rOuts.symm.trans bitRead.outsEq
    cases ofOption
    intro x valid
    change Nat at x
    change x < 2 at valid
    refine ⟨[x], congrArg Local.result (bitWrite_gives x), fun rest => ?_⟩
    match x, valid with
    | 0, _ => exact congrArg Local.result (bit_zero_reads rest)
    | 1, _ => exact congrArg Local.result (bit_one_reads rest)

/-- **The layout with the leaf of `fin 2` meets the layout's law**, for every record over the
fixtures' program whose layout is that module. -/
theorem pairLayout_lawful (L : Lines deployVocab) (program : L.admitted = admittedSuite)
    (module : L.layout.module = pairLayoutModule) : L.LayoutLawful deployModel := by
  refine Lines.LayoutLawful.of_members deployModel L ?_ ?_
  · intro τ leaf inWrite inRead
    rw [module] at inWrite inRead
    have wkey : leaf.write.hdr.key = ⟨102⟩ ∨ leaf.write.hdr.key = ⟨103⟩ ∨
        leaf.write.hdr.key = ⟨110⟩ := by
      simp only [pairLayoutModule, toyLayoutModule, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at inWrite
      rcases inWrite with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact .inl h
      · exact .inr (.inl h)
      · cases h
      · cases h
      · cases h
      · exact .inr (.inr h)
      · cases h
    have rkey : leaf.read.hdr.key = ⟨105⟩ ∨ leaf.read.hdr.key = ⟨106⟩ ∨
        leaf.read.hdr.key = ⟨111⟩ := by
      simp only [pairLayoutModule, toyLayoutModule, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at inRead
      rcases inRead with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · cases h
      · exact .inl h
      · exact .inr (.inl h)
      · cases h
      · cases h
      · exact .inr (.inr h)
    exact pair_reads L.admitted program L.unitTy τ leaf wkey rkey
  · intro τ equal inEqual x _
    rw [module] at inEqual
    have key : equal.hdr.key = ⟨107⟩ := by
      simp only [pairLayoutModule, toyLayoutModule, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at inEqual
      rcases inEqual with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · exact h
      · cases h
      · cases h
    exact toy_equal L.admitted program τ equal key x

/-- The pair scheme's record is over the fixtures' program and the layout with the leaf of
`fin 2`. -/
theorem pair_over_the_fixtures :
    pairLines.admitted = admittedSuite ∧ pairLines.layout.module = pairLayoutModule :=
  ⟨by kernel_rfl, by kernel_rfl⟩

/-- **The pair scheme's layout is lawful.** -/
theorem pair_layout_lawful : pairLines.LayoutLawful deployModel :=
  pairLayout_lawful pairLines pair_over_the_fixtures.1 pair_over_the_fixtures.2

/-- **The format of the pair reads back every pair that crosses**: the law of the scalar's
leaf and of the leaf at `fin 2` is the law of the pair, by the composition's theorem. -/
theorem pair_format_reads_back :
    (pairLines.format deployModel dPair).ReadsBack (Ty.Crosses deployModel.toCarriers dPair) :=
  Lines.format_readsBack pair_layout_lawful
    (slot := Slot.ofSite ⟨[], ⟨18⟩⟩) (by decide +kernel)

/-- **The pair scheme's transport, read as it comes, carries the prover's wire as the
verifier's**, for every two wires of one run whose values cross. -/
theorem pair_transport_carries (sent received : Transport.Wire deployModel)
    (crosses : Lines.CrossesWire deployModel sent) (same : Lines.SameWire sent received) :
    (pairLines.streaming deployModel).Carries [] sent received :=
  Lines.streaming_carries pair_layout_lawful sent received crosses same

end Zkc.Core.Tests.Deployment
