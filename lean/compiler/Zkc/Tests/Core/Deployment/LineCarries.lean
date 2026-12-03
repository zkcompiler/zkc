import Zkc.Tests.Core.Deployment.WitnessFixtures
import Zkc.Tests.Core.Deployment.FunctionTerms
import Zkc.Core.Scheme.LinesCarry
import Zkc.Kernel.Normal
import Zkc.Core.Program.OccurrenceLemmas

/-!
The fixtures' layout meets the layout's law, and a scheme's transport carries its wires.

The law of a layout (`Lines.LayoutLawful`) quantifies over values, so its instance is a proof
and not an evaluation. For the fixtures' layout over the fixtures' program it is made of three
things: the record holds that its tables are members of the layout's module
(`Lines.ofLayout`); each member of that module is, for every argument, the term typed by hand
(`FunctionTerms.lean`), which the kernel finds by evaluating the admitted program on a
symbolic argument; and what those terms give is known for every buffer. The module's leaves
are the scalar's and the point's; a writer and a reader of two types are no leaf.

Applied at the Schnorr scheme's record: its layout is lawful, and its transport read as it
comes carries the prover's wire of values that cross as the verifier's
(`schnorr_transport_carries`). Applied at the record of the scheme with its commitment
recovered, on two wires with the values of the scheme's run at the witness `7`, the statement
`13` and the nonce `5` (the commitment `9`, the challenge `8` that the transcript derives, the
response `6`): what the proof holds is the record's `wire` in order, at distinct slots, the
recovery computes the commitment, and the transport that is read whole carries the one wire as
the other (`compact_transport_carries`). The wires are written by hand here. That the
prover's is the wire of that run of the protocol under the scheme's lines is in
`LineComplete.lean` (`schnorr_run`, `compact_run`), where the scheme is complete on the run;
here what ties them to it is evaluated: the units that the transport writes for the prover's
wire are `[8, 6]` (`compact_wire_written`), and end-to-end `linedProve`/`linedVerify` tie-ins
run natively in `Zkc/Tests/CoreExec/LineCarriesExec.lean`.
The theorems hold of every wire, also of one that the prover's transport cannot write, where they say
nothing; on these wires the transports write (`schnorr_wire_written`, `compact_wire_written`). A
layout whose reader gives another count, as a control of the law, runs natively
(`Zkc/Tests/CoreExec/LineLeaves.lean`).
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

set_option maxRecDepth 16000

/-- Two members of a list of headers with distinct keys, of headers with one key, are one. -/
theorem member_of_key {fns : List (FnHeader deployVocab)} (distinct : (fns.map (·.key)).Nodup)
    {h₁ h₂ : FnHeader deployVocab} (m₁ : Member fns h₁) (m₂ : Member fns h₂)
    (same : h₁.key = h₂.key) :
    (⟨h₁, m₁⟩ : (h : FnHeader deployVocab) × Member fns h) = ⟨h₂, m₂⟩ := by
  have one := Member.withKey_key (fun h : FnHeader deployVocab => h.key) m₁ distinct
  have two := Member.withKey_key (fun h : FnHeader deployVocab => h.key) m₂ distinct
  rw [same] at one
  exact (List.cons.inj (one.symm.trans two)).1

/-- The keys of the fixture program's functions are distinct. -/
theorem suite_functions_distinct :
    (admittedSuite.program.headers.fns.map (·.key)).Nodup :=
  (List.nodup_append.mp admittedSuite.program.distinct).1

/-! ## The members of the fixtures' layout, in the admitted program -/

theorem scalarWrite_found :
    (findTypedFnRef admittedSuite ⟨102⟩ [dScalar] [dBytes]).isSome = true := by decide +kernel
theorem pointWrite_found :
    (findTypedFnRef admittedSuite ⟨103⟩ [dPoint] [dBytes]).isSome = true := by decide +kernel
theorem scalarRead_found :
    (findTypedFnRef admittedSuite ⟨105⟩ [dBytes] [readOption dScalar]).isSome = true := by
  decide +kernel
theorem pointRead_found :
    (findTypedFnRef admittedSuite ⟨106⟩ [dBytes] [readOption dPoint]).isSome = true := by
  decide +kernel

@[irreducible] noncomputable def scalarWrite :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dScalar] [dBytes] :=
  (findTypedFnRef admittedSuite ⟨102⟩ [dScalar] [dBytes]).get scalarWrite_found
@[irreducible] noncomputable def pointWrite :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dPoint] [dBytes] :=
  (findTypedFnRef admittedSuite ⟨103⟩ [dPoint] [dBytes]).get pointWrite_found
@[irreducible] noncomputable def scalarRead :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dBytes] [readOption dScalar] :=
  (findTypedFnRef admittedSuite ⟨105⟩ [dBytes] [readOption dScalar]).get scalarRead_found
@[irreducible] noncomputable def pointRead :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dBytes] [readOption dPoint] :=
  (findTypedFnRef admittedSuite ⟨106⟩ [dBytes] [readOption dPoint]).get pointRead_found

theorem scalarWrite_key : scalarWrite.hdr.key = ⟨102⟩ := by kernel_rfl
theorem pointWrite_key : pointWrite.hdr.key = ⟨103⟩ := by kernel_rfl
theorem scalarRead_key : scalarRead.hdr.key = ⟨105⟩ := by kernel_rfl
theorem pointRead_key : pointRead.hdr.key = ⟨106⟩ := by kernel_rfl

/-- **The admitted program's writer of a scalar, for every value.** -/
theorem scalarWrite_gives (v : Nat) :
    scalarWrite.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (v : Nat) .nil) = .done (.cons ([v % 256] : List Nat) .nil) := by
  kernel_rfl

theorem pointWrite_gives (v : Nat) :
    pointWrite.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (v : Nat) .nil) = .done (.cons ([v % 256] : List Nat) .nil) := by
  kernel_rfl

/-- **The admitted program's reader of a scalar is the term typed by hand**, for every
buffer. -/
theorem scalarRead_term (buf : List Nat) :
    scalarRead.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (buf : List Nat) .nil) =
      wFnReadScalar.denote
        (localSem deployModel _ (Defs.fnTable deployModel admittedSuite.program.defs)) []
        (Env.empty.extend (Names.counting 0 [dBytes]) (.cons (buf : List Nat) .nil)) := by
  kernel_rfl

theorem pointRead_term (buf : List Nat) :
    pointRead.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (buf : List Nat) .nil) =
      wFnReadPoint.denote
        (localSem deployModel _ (Defs.fnTable deployModel admittedSuite.program.defs)) []
        (Env.empty.extend (Names.counting 0 [dBytes]) (.cons (buf : List Nat) .nil)) := by
  kernel_rfl

/-- **What is written for a valid scalar is read back**, before any units, with the count of
its one byte. -/
theorem scalar_reads_back (v : Nat) (valid : v < 11) (rest : List Nat) :
    Local.result (scalarRead.eval deployModel
      (Defs.fnTable deployModel admittedSuite.program.defs)
      (.cons ([v % 256] ++ rest : List Nat) .nil)) =
      .ok (.cons (.inl (v, (1, ()))) .nil) := by
  have small : v % 256 = v := Nat.mod_eq_of_lt (by omega)
  have inside : 0 < ([v % 256] ++ rest).length := by simp
  have here : ([v % 256] ++ rest)[0]'inside = v := by simp [small]
  rw [scalarRead_term, wFnReadScalar_deploy_eval, dite_eq_left inside]
  dsimp only
  rw [here, ite_eq_left valid]
  have same := Nat.mod_eq_of_lt valid
  erw [same]
  rfl

theorem point_reads_back (v : Nat) (valid : v < 23) (rest : List Nat) :
    Local.result (pointRead.eval deployModel
      (Defs.fnTable deployModel admittedSuite.program.defs)
      (.cons ([v % 256] ++ rest : List Nat) .nil)) =
      .ok (.cons (.inl (v, (1, ()))) .nil) := by
  have small : v % 256 = v := Nat.mod_eq_of_lt (by omega)
  have inside : 0 < ([v % 256] ++ rest).length := by simp
  have here : ([v % 256] ++ rest)[0]'inside = v := by simp [small]
  rw [pointRead_term, wFnReadPoint_deploy_eval, dite_eq_left inside]
  dsimp only
  rw [here, ite_eq_left valid]
  have same := Nat.mod_eq_of_lt valid
  erw [same]
  rfl

theorem scalarEqual_found :
    (findTypedFnRef admittedSuite ⟨107⟩ [dScalar, dScalar] [.bool]).isSome = true := by
  decide +kernel

@[irreducible] noncomputable def scalarEqual :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dScalar, dScalar] [.bool] :=
  (findTypedFnRef admittedSuite ⟨107⟩ [dScalar, dScalar] [.bool]).get scalarEqual_found

theorem scalarEqual_key : scalarEqual.hdr.key = ⟨107⟩ := by kernel_rfl

/-- **The admitted program's equality of two scalars, for every two.** -/
theorem scalarEqual_gives (a b : Nat) :
    scalarEqual.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (a : Nat) (.cons (b : Nat) .nil)) = .done (.cons (decide (a = b)) .nil) := by
  kernel_rfl

/-! ## The law, for every record over the fixtures' program and layout -/

/-- The law of a leaf whose writer and reader the fixtures' layout names, in a program that is
the fixtures'. A writer and a reader of two types are no leaf: the types of their members
differ. -/
theorem toy_reads (a : Admitted deployVocab) (same : a = admittedSuite)
    (unitTy τ : deployVocab.Ty) (leaf : LeafRef deployVocab a.program.headers.fns unitTy τ)
    (wkey : leaf.write.hdr.key = ⟨102⟩ ∨ leaf.write.hdr.key = ⟨103⟩)
    (rkey : leaf.read.hdr.key = ⟨105⟩ ∨ leaf.read.hdr.key = ⟨106⟩) :
    leaf.ReadsBack deployModel (Defs.fnTable deployModel a.program.defs) := by
  subst same
  obtain ⟨⟨wHdr, wMember, wIns, wOuts, _, _⟩, option, ⟨rHdr, rMember, rIns, rOuts, _, _⟩⟩ :=
    leaf
  dsimp only at wkey rkey
  rcases wkey with wkey | wkey <;> rcases rkey with rkey | rkey
  · have w := member_of_key suite_functions_distinct wMember scalarWrite.member
      (wkey.trans scalarWrite_key.symm)
    have r := member_of_key suite_functions_distinct rMember scalarRead.member
      (rkey.trans scalarRead_key.symm)
    cases w
    cases r
    have ofType := wIns.symm.trans scalarWrite.insEq
    cases ofType
    have ofUnit := wOuts.symm.trans scalarWrite.outsEq
    cases ofUnit
    have ofOption := rOuts.symm.trans scalarRead.outsEq
    cases ofOption
    intro x valid
    change Nat at x
    change x < 11 at valid
    refine ⟨[x % 256], congrArg Local.result (scalarWrite_gives x), fun rest => ?_⟩
    exact scalar_reads_back x valid rest
  · have w := member_of_key suite_functions_distinct wMember scalarWrite.member
      (wkey.trans scalarWrite_key.symm)
    have r := member_of_key suite_functions_distinct rMember pointRead.member
      (rkey.trans pointRead_key.symm)
    cases w
    cases r
    have ofType := wIns.symm.trans scalarWrite.insEq
    cases ofType
    have other := rOuts.symm.trans pointRead.outsEq
    cases other
  · have w := member_of_key suite_functions_distinct wMember pointWrite.member
      (wkey.trans pointWrite_key.symm)
    have r := member_of_key suite_functions_distinct rMember scalarRead.member
      (rkey.trans scalarRead_key.symm)
    cases w
    cases r
    have ofType := wIns.symm.trans pointWrite.insEq
    cases ofType
    have other := rOuts.symm.trans scalarRead.outsEq
    cases other
  · have w := member_of_key suite_functions_distinct wMember pointWrite.member
      (wkey.trans pointWrite_key.symm)
    have r := member_of_key suite_functions_distinct rMember pointRead.member
      (rkey.trans pointRead_key.symm)
    cases w
    cases r
    have ofType := wIns.symm.trans pointWrite.insEq
    cases ofType
    have ofUnit := wOuts.symm.trans pointWrite.outsEq
    cases ofUnit
    have ofOption := rOuts.symm.trans pointRead.outsEq
    cases ofOption
    intro x valid
    change Nat at x
    change x < 23 at valid
    refine ⟨[x % 256], congrArg Local.result (pointWrite_gives x), fun rest => ?_⟩
    exact point_reads_back x valid rest

/-- The law of an equality that the fixtures' layout names, in a program that is the
fixtures'. -/
theorem toy_equal (a : Admitted deployVocab) (same : a = admittedSuite) (τ : deployVocab.Ty)
    (equal : TypedFnRef deployVocab a.program.headers.fns [τ, τ] [.bool])
    (key : equal.hdr.key = ⟨107⟩) (x : deployModel.Val τ) :
    Local.result (equal.eval deployModel (Defs.fnTable deployModel a.program.defs)
      (.cons x (.cons x .nil))) = .ok (.cons (true : Bool) .nil) := by
  subst same
  obtain ⟨hdr, member, ins, outs, u, s⟩ := equal
  dsimp only at key
  have e := member_of_key suite_functions_distinct member scalarEqual.member
    (key.trans scalarEqual_key.symm)
  cases e
  have ofType : τ = dScalar := (List.cons.inj (ins.symm.trans scalarEqual.insEq)).1
  subst ofType
  change Nat at x
  have gives := scalarEqual_gives x x
  show Local.result (scalarEqual.eval deployModel
    (Defs.fnTable deployModel admittedSuite.program.defs) (.cons x (.cons x .nil))) = _
  rw [gives]
  have holds : decide ((x : Nat) = x) = true := decide_eq_true rfl
  erw [holds]
  rfl

/-- **The fixtures' layout meets the layout's law**, for every record over the fixtures'
program whose layout is the fixtures' module: the instance of `Lines.LayoutLawful`. -/
theorem toyLayout_lawful (L : Lines deployVocab) (program : L.admitted = admittedSuite)
    (module : L.layout.module = toyLayoutModule) : L.LayoutLawful deployModel := by
  refine Lines.LayoutLawful.of_members deployModel L ?_ ?_
  · intro τ leaf inWrite inRead
    rw [module] at inWrite inRead
    have wkey : leaf.write.hdr.key = ⟨102⟩ ∨ leaf.write.hdr.key = ⟨103⟩ := by
      simp only [toyLayoutModule, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at inWrite
      rcases inWrite with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact .inl h
      · exact .inr h
      · cases h
      · cases h
      · cases h
    have rkey : leaf.read.hdr.key = ⟨105⟩ ∨ leaf.read.hdr.key = ⟨106⟩ := by
      simp only [toyLayoutModule, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at inRead
      rcases inRead with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · cases h
      · cases h
      · exact .inl h
      · exact .inr h
      · cases h
    exact toy_reads L.admitted program L.unitTy τ leaf wkey rkey
  · intro τ equal inEqual x _
    rw [module] at inEqual
    have key : equal.hdr.key = ⟨107⟩ := by
      simp only [toyLayoutModule, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at inEqual
      rcases inEqual with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · exact h
    exact toy_equal L.admitted program τ equal key x

/-! ## At the Schnorr scheme's record -/

/-- The Schnorr record is over the fixtures' program and the fixtures' layout. -/
theorem schnorr_over_the_fixtures :
    schnorrLines.admitted = admittedSuite ∧ schnorrLines.layout.module = toyLayoutModule :=
  ⟨by kernel_rfl, by kernel_rfl⟩

/-- **The Schnorr scheme's layout is lawful.** -/
theorem schnorr_layout_lawful : schnorrLines.LayoutLawful deployModel :=
  toyLayout_lawful schnorrLines schnorr_over_the_fixtures.1 schnorr_over_the_fixtures.2

/-- **The Schnorr scheme's transport, read as it comes, carries the prover's wire as the
verifier's**, for every two wires of one run whose values cross: whatever the prover's lines hand
it, what it wrote opens, reads back value by value and leaves nothing. The hypothesis of
`Lines.streaming_carries` about the layout is met at this record. -/
theorem schnorr_transport_carries (sent received : Transport.Wire deployModel)
    (crosses : Lines.CrossesWire deployModel sent) (same : Lines.SameWire sent received) :
    (schnorrLines.streaming deployModel).Carries [] sent received :=
  Lines.streaming_carries schnorr_layout_lawful sent received crosses same

/-! ## At the record of the scheme with its commitment recovered -/

theorem compact_resolves : (linesOf schnorrCompactDecl).isSome = true := by decide +kernel

/-- The record of the Schnorr scheme with its challenge carried and its commitment
recovered. -/
@[irreducible] noncomputable def compactLines : Lines deployVocab :=
  (linesOf schnorrCompactDecl).get compact_resolves

/-- A prover's wire with the values of the scheme's run at the witness `7`, the statement `13`
and the nonce `5`: the commitment `9`, the challenge `8` told at the prover's occurrence, the
response `6`. -/
def compactSent : Transport.Wire deployModel :=
  [.message ⟨[], ⟨12⟩⟩ dPoint (9 : Nat),
    .told ((⟨[], ⟨13⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar (8 : Nat),
    .message ⟨[], ⟨16⟩⟩ dScalar (6 : Nat)]

/-- The verifier's wire with those values: the same, with the challenge told at the verifier's
occurrence. -/
def compactReceived : Transport.Wire deployModel :=
  [.message ⟨[], ⟨12⟩⟩ dPoint (9 : Nat),
    .told ((⟨[], ⟨13⟩⟩ : Occurrence).under (.line Lines.tellsVerifier)) dScalar (8 : Nat),
    .message ⟨[], ⟨16⟩⟩ dScalar (6 : Nat)]

theorem compact_over_the_fixtures :
    compactLines.admitted = admittedSuite ∧ compactLines.layout.module = toyLayoutModule :=
  ⟨by kernel_rfl, by kernel_rfl⟩

/-- What the proof holds of the prover's wire is the record's `wire`, slot by slot in order,
and those slots are distinct. -/
theorem compact_wire_in_order :
    ((Lines.heldOf compactLines compactSent).map fun entry => (entry.1, entry.2.1)) =
        compactLines.wire ∧
      (compactLines.wire.map (·.1)).Nodup :=
  ⟨by kernel_rfl, by decide +kernel⟩

/-- The recovery of the commitment computes `9` from the statement `13` and what the proof
holds of the wire, and the response is not recovered. -/
theorem compact_recovery_computes :
    (compactLines.recovered.find (⟨[], ⟨12⟩⟩ : Occurrence).slot dPoint).map
        (fun recover => compactLines.recoverMessage deployModel [⟨dPoint, (13 : Nat)⟩]
          ⟨[], Lines.heldOf compactLines compactSent⟩ recover) = some (.ok (9 : Nat)) ∧
      (compactLines.recovered.find (⟨[], ⟨16⟩⟩ : Occurrence).slot dScalar).isNone = true :=
  ⟨by kernel_rfl, by decide +kernel⟩

/-- **Each recovered message of the wire is what its definition computes** from the statement
and what the proof holds. -/
theorem compact_recovers (r : compactLines.Reading deployModel)
    (holds : r.ahead = Lines.heldOf compactLines compactSent) :
    ∀ (at_ : Occurrence) (τ : deployVocab.Ty) (x : deployModel.Val τ) recover,
      Transport.Entry.message at_ τ x ∈ compactSent →
        compactLines.recovered.find at_.slot τ = some recover →
          compactLines.recoverMessage deployModel [⟨dPoint, (13 : Nat)⟩] r recover = .ok x := by
  intro at_ τ x recover inside found
  simp only [compactSent, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with here | here | here
  · cases here
    have known := compact_recovery_computes.1
    rw [found] at known
    have same : compactLines.recoverMessage deployModel [⟨dPoint, (13 : Nat)⟩] r recover =
        compactLines.recoverMessage deployModel [⟨dPoint, (13 : Nat)⟩]
          ⟨[], Lines.heldOf compactLines compactSent⟩ recover := by
      unfold Lines.recoverMessage
      rw [holds]
    rw [same]
    exact Option.some.inj known
  · cases here
  · cases here
    have absent := compact_recovery_computes.2
    rw [found] at absent
    cases absent

/-- **The transport of the scheme with its commitment recovered carries the one wire as the
other**: the hypotheses of `Lines.compact_carries` are met at this record and these two wires
(the layout's law, values that cross, the same messages and the same told coin at one slot, the
order of what the proof holds, the distinct slots, and the recovery). -/
theorem compact_transport_carries :
    (compactLines.compact deployModel [⟨dPoint, (13 : Nat)⟩]).Carries [] compactSent
      compactReceived :=
  Lines.compact_carries
    (toyLayout_lawful compactLines compact_over_the_fixtures.1 compact_over_the_fixtures.2)
    [⟨dPoint, (13 : Nat)⟩] compactSent compactReceived
    ⟨(by decide : (9 : Nat) < 23), (by decide : (8 : Nat) < 11), (by decide : (6 : Nat) < 11),
      trivial⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    compact_wire_in_order.1 compact_wire_in_order.2 compact_recovers

/-- **The compact transport writes `compactSent`**: its fold is defined on that wire and gives
the concrete proof `[8, 6]`, providing the non-vacuity witness for `compact_transport_carries`.
(End-to-end `linedProve`/`linedVerify` tie-in checks run natively in `ZkcCoreExecTests`.) -/
theorem compact_wire_written :
    ((compactLines.compact deployModel [⟨dPoint, (13 : Nat)⟩]).writes []
      compactSent).toOption.bind (unitsOf deployModel compactLines) = some [8, 6] := by
  decide +kernel

/-- A prover's wire with the values of the Schnorr scheme's run at the same witness, statement
and nonce: the commitment `9`, the challenge `2`, the response `8`. -/
def schnorrSent : Transport.Wire deployModel :=
  [.message ⟨[], ⟨12⟩⟩ dPoint (9 : Nat),
    .told ((⟨[], ⟨13⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar (2 : Nat),
    .message ⟨[], ⟨16⟩⟩ dScalar (8 : Nat)]

/-- **The transport read as it comes writes `schnorrSent`**: its fold is defined on that wire and
gives `[9, 8]`, providing the non-vacuity witness for `schnorr_transport_carries`. -/
theorem schnorr_wire_written :
    ((schnorrLines.streaming deployModel).writes [] schnorrSent).toOption.bind
      (unitsOf deployModel schnorrLines) = some [9, 8] := by
  decide +kernel

end Zkc.Core.Tests.Deployment
