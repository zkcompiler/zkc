module

public import QuodLibrary.Commitment.Law
public import QuodLibrary.Transport.Opening.Datum
public import QuodLibrary.Transport.Law
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Bridge.Opening.Settling
import Demonstrandum.Semantics.Plain

/-!
# The verifier's wrapper is the stage under the handler that checks

**The verifier's wrapper runs as the stage under the handler that checks** (`verifierDef_process`).
The verifier's wrapper of the line with the package that checks the uses (`verifierDef`), run by the
language's `eval` with the line's package and the checking package installed at the checks of the
uses and at their setups, is the theory's side of the wrapper (`verifierProcess`): where the proof
is framed, the stage under the handler that checks (`Demonstrandum.Opening.checking`), read by the
line's reader from the proof's chunks, and then the bytes that are left; a proof that is not framed
is rejected. The cells of the line are those of the line's input at the root (`lineCell`), and its
draws are the line's (`lineDraw`).

The wrapper first writes the line's prefix: the root, the tag, the naturals and the claim
(`beginLine`). The hearing and the decision then run under the checking package, which, with its
table forgotten, is the handler that checks (`check_both`, from the simulation of the checking
package, `QuodLibrary.Commitment.checkingPackage_simulates`). Where the cells are fixed seeds, the
theory's side returns a value exactly where the deterministic stream of the checked hearing reaches
it (`verifierProcess_stream`).

SKELETON: real.
-/

@[expose] public section

/-! ## The theory's side of the verifier's wrapper -/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment QuodLibrary.Commitment.Keeper

variable {v : Vocabulary} (I : Interpretation v)

/-- The theory's side of the one wrapper: the framing of the proof; the stage under the handler that
checks, under the reader of the line; and then the bytes that are left. -/
def verifierProcess (profile : Nat) {Seed : Type}
    (draw : Nat → (type : CoinTypeOf v) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (g : Grounds)
    (test : Occurrence I g → Process I Bool)
    (hearing : Process I (Val I.carrier)) (decision : Val I.carrier → Process I (Val I.carrier))
    (proof : List UInt8) : Process I (Val I.carrier) :=
  if QuodLibrary.Transport.isChunked proof then
    (simulateQ (Demonstrandum.lineReader I profile draw cell)
      ((·.1) <$> (simulateQ (checking I g test) (hearing >>= decision)).run [])).run
        ⟨[], none, proof⟩ >>= readerEnd I
  else exit .reject

end QuodLibrary.Transport

/-! ## Writing the common line prefix from slot two and the first family -/

namespace QuodLibrary.Transport.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment QuodLibrary.Commitment.Keeper
open Quod.Datum.Binders
open QuodLibrary.Transport

variable {v : Vocabulary} {I : Interpretation v} {width capacity : Nat}

/-- The meaning of the code that reads the naturals of the input, at a number of them. -/
def numbers (I : Interpretation v) (profile width capacity : Nat) (ns : List Nat) : Meaning I :=
  fun _ _ => meaning I (.mk (naturalsCode profile width capacity ns.length) 0 [] [] [] []) ns []

/-- The core's write at the claim's family is the bytes that the format writes of the
claim. -/
theorem written (I : Interpretation v) (profile : Nat) {claimTy : GroundTy}
    {fs : List (List Nat → GroundTy)} (typed : fs.head? = some fun _ => claimTy)
    (x : El I.carrier claimTy) :
    I.apply Core.formatWrite.key ⟨[profile], [Ty.family [] fs [] claim]⟩
      [encode I.carrier claimTy x] = .ok (.bytes ⟨(writeValue I.formats profile claimTy
        x).toArray⟩) := by
  cases fs with
  | nil => cases typed
  | cons f fs =>
    cases typed
    exact I.apply_formatWrite profile (fun _ => claimTy) x

/-- The sizes of a write at a profile are the profile. -/
theorem count (profile : Nat) : [Size.literal profile].mapM (sized [] []) =
    (Except.ok [profile] : Except Ending (List Nat)) := by simp [sized_literal]

/-- **The start of the line**: the code that starts the line gives the address cell of
the root and of the input, and then the rest. -/
theorem beginLine (install : LineInstallation I width capacity) (env : Environment I)
    (root tag : ByteArray) (profile : Nat) (ns : List Nat) {claimTy : GroundTy}
    (typed : env.families.head? = some fun _ => claimTy)
    (called : callAt I env [] [] 2 [] [] = numbers I profile width capacity ns [] [])
    (x : El I.carrier claimTy) (rest : Val I.carrier → Code (Val I.carrier)) :
    (startCode root profile 2 (.bytes tag) (encode I.carrier claimTy x) rest).run I env [] [] =
      (rest (.bytes ⟨(addressCell root.data.toList
        (lineInput I profile ns claimTy tag x) []).toArray⟩)).run I env [] [] := by
  simp only [startCode, Code.run_compute, Code.run_call, Expression.value, count, List.map,
    Except.bind, apply_formatWrite_bytes, orEnd, pure_bind, called, numbers,
    naturalsCode_meaning I install, written I profile typed, noStatics, List.mapM_nil,
      except_pure_ok,
    I.apply_bytesConcat]
  simp only [addressCell, framedLine, lineInput, taggedInput, Frames.write, List.append_nil,
    List.append_assoc]

/-- The code of the verifier's wrapper is related to itself at the tag, the claim and
the proof. -/
theorem verifier_related {A : Type} (root : ByteArray) (setupTy : Ty) (profile w c : Nat)
    (tag x proof : A) :
    Code.Related [proof,x,tag] (verifierCode root setupTy profile w c 0 1 2)
      (verifierCode root setupTy profile w c tag x proof) := by
  unfold verifierCode startCode closedState
  repeat (first | intro _ | exact rfl | exact rejected_related _ _ | constructor)

/-- The code of the sender's wrapper is related to itself at the tag, the claim and the
witness. -/
theorem sender_related {A : Type} (root : ByteArray) (setupTy : Ty) (profile w c : Nat)
    (tag x known : A) :
    Code.Related [known,x,tag] (senderCode root setupTy profile w c 0 1 2)
      (senderCode root setupTy profile w c tag x known) := by
  unfold senderCode startCode closedState
  repeat (first | intro _ | exact rfl | constructor)


end QuodLibrary.Transport.Keeper

/-! ## Forgetting the table after running both slots -/

namespace QuodLibrary.Transport.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment QuodLibrary.Commitment.Keeper
open Quod.Datum.Binders
open QuodLibrary.Transport

variable {v : Vocabulary} {I : Interpretation v} {width capacity : Nat}

/-- A process under the package of a slot, its table forgotten, is the process under a
handler of the theory that the package's handler simulates on its operations. -/
theorem enclosed {τ : Type} (env : Environment I) (pkg : PackageMeaning I)
    (params : Val I.carrier) (h : Handler I)
    (found : env.packages[1]? = some pkg) (installed : pkg [] [params] = .ok h)
    (theory : QueryImpl (signature I) (StateT τ (Process I))) (rep : τ → Val I.carrier × HeldTable
      I)
    (keys : List OperationKey)
    (step : ∀ (op : Operation I) t, op.declaration.key ∈ keys →
      Prod.map id rep <$> (theory (.inl op)).run t = (h op).run (rep t))
    (stop : ∀ e, theory (.inr e) = liftM (liftM ((signature I).query (.inr e)) :
      Process I (control.Range e)))
    (p : Process I (Val I.carrier)) (only : Effects.Only keys p)
    (t : τ) (init : (.tuple [], []) = rep t) :
    (underAt I env [] [] 1 [] [params] (.tuple []) p >>= fun r =>
      orEnd (projectAt r 0)) = Prod.fst <$> (simulateQ theory p).run t := by
  rw [underAt_known env [] [] 1 [] _ _ _ _ [] _ found rfl installed,
    bind_map_left, ← project h theory rep keys step stop p only t (.tuple [], []) init,
    map_eq_bind_pure_comp]
  rfl

/-- **The hearing and the decision under the checking package** are the hearing and
the decision under the handler that checks. -/
theorem check_both (vocabulary : Vocabulary) (holds : v.holds vocabulary = true) (uses : List Use)
    (test : Occurrence I (groundsOf uses) → Process I Bool)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (shares : ∀ entry ∈ withSetups I setups, CheckShare I (groundsOf uses) test entry.1 entry.2)
    (env : Environment I) (found : env.packages[1]? =
      some (evalPackage I (checkEnv I uses) (checkingPackage vocabulary uses)))
    (hearing : Process I (Val I.carrier)) (decide : Val I.carrier → Process I (Val I.carrier))
    (hears : Effects.Only ([Core.coin.key, Core.receive.key] ++
      uses.map (.ofKind ·.kind.key .receive)) hearing)
    (asks : ∀ view, Effects.Only (uses.map (.ofKind ·.kind.key .query)) (decide view)) :
    (underAt I env [] [] 1 [] [setupsValue I setups] (.tuple []) (hearing >>= decide) >>=
      fun r => orEnd (projectAt r 0)) =
        Prod.fst <$> (simulateQ (checking I (groundsOf uses) test) (hearing >>= decide)).run [] :=
  have declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind := fun use member =>
    CommitmentCode.serves_declared (serves use member) holds
          by
  have installed : ∃ h, evalPackage I (checkEnv I uses) (checkingPackage vocabulary uses)
      [] [setupsValue I setups] = .ok h := by
    exact evalPackage_installed _ holds rfl rfl
  obtain ⟨h,law⟩ := installed
  let ks := [Core.coin.key, Core.receive.key] ++ uses.map (.ofKind ·.kind.key .receive) ++
    uses.map (.ofKind ·.kind.key .query)
  refine enclosed env _ _ h found law _ (fun t => (.tuple [], tableOf I t))
    ks ?_ (fun _ => rfl) _ ?_ [] rfl
  · intro op t mem
    apply checkingPackage_simulates I vocabulary uses test serves declared setups shares law _ rfl
      op t
    intro k a eq
    simp only [ks, eq, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_map] at mem
    rcases mem with (((h | h | h) | ⟨u,mem,h⟩) | ⟨u,mem,h⟩)
    all_goals first | contradiction | cases h
    all_goals exact ⟨List.mem_map_of_mem mem, by decide⟩
  · exact (hears.mono (List.subset_append_left _ _)).bind fun x =>
      (asks x).mono (List.subset_append_right _ _)


end QuodLibrary.Transport.Keeper

/-! ## The verifier wrapper at an arbitrary family of admitted uses -/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment QuodLibrary.Commitment.Keeper
open Keeper Quod.Datum.Binders QuodLibrary.Transport

variable {v : Vocabulary} (I : Interpretation v)

set_option maxHeartbeats 1200000 in
/-- **The verifier's wrapper at any meanings of its slots.** Where the first family is the
claim's type, the hearing and the decision hear and ask as the stage may, and the four slots mean
the hearer, the decision, the code of the naturals and a reader that gives the setups, the
language's `eval` of the wrapper with the line's package and the checking package installed is the
theory's side of the wrapper (`verifierProcess`) at the hearing and the decision. -/
theorem verifierDef_at_calls {width capacity : Nat}
    (install : QuodLibrary.Transport.LineInstallation I width capacity)
    (vocabulary : Vocabulary) (holds : v.holds vocabulary = true) (uses : List Use)
    (test : Occurrence I (groundsOf uses) → Process I Bool)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (shares : ∀ entry ∈ withSetups I setups, CheckShare I (groundsOf uses) test entry.1 entry.2)
    (root : ByteArray) (profile : Nat) (hearer decision : Resolved) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (claim : GroundTy)
    (typed : families.head? = some fun _ => claim)
    (hears : ∀ stated, Effects.Only ([Core.coin.key, Core.receive.key] ++
      uses.map (.ofKind ·.kind.key .receive)) (meaning I hearer naturals [stated]))
    (asks : ∀ stated view, Effects.Only (uses.map (.ofKind ·.kind.key .query))
      (meaning I decision naturals [stated, view]))
    (given : ElAll I.carrier [.bytes, claim, .bytes])
    (h d n r : Meaning I)
    (hearing : h [] = meaning I hearer naturals)
    (decisionAt : d [] = meaning I decision naturals)
    (numbersAt : n [] [] = numbers I profile width capacity naturals [] [])
    (carried : r [] [encode I.carrier claim given.2.1] =
      pure (setupsValue I setups)) :
    let keeper := checkingPackage vocabulary uses
    let lineOf := QuodLibrary.Transport.lineInput I profile naturals claim given.1 given.2.1
    eval I
        ⟨families,
          [h,d,n,r],
          [packageMeaning I (.mk (QuodLibrary.Transport.linePackage width capacity) 0 [] [] [] []),
            evalPackage I ⟨[], uses.map fun use => meaning I use.code.check, []⟩ keeper]⟩
        (verifierDef vocabulary (uses.map (·.kind)) (setupsType uses) keeper.signature root
          profile width capacity)
        [] (encodeAll I.carrier _ given) =
      verifierProcess I profile (QuodLibrary.Transport.lineDraw I width capacity)
        (QuodLibrary.Transport.lineCell I install.admitted root.data.toList lineOf) (groundsOf uses)
        test (meaning I hearer naturals [encode I.carrier claim given.2.1])
        (fun view => meaning I decision naturals [encode I.carrier claim given.2.1, view])
        given.2.2.1.data.toList := by
  have declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind := fun use member =>
    CommitmentCode.serves_declared (serves use member) holds
  obtain ⟨tag,x,proof,⟨⟩⟩ := given
  change ByteArray at tag proof
  let stated := encode I.carrier claim x
  let lineOf := lineInput I profile naturals claim tag x
  let keeper := checkingPackage vocabulary uses
  let line := packageMeaning I (.mk (linePackage width capacity) 0 [] [] [] [])
  let env : Environment I := ⟨families,
    [h,d,n,r],
    [line, evalPackage I (checkEnv I uses) keeper]⟩
  have same : eval I env (verifierDef vocabulary (uses.map (·.kind)) (setupsType uses)
      keeper.signature root profile width capacity) [] [.bytes tag, stated, .bytes proof] =
      (verifierCode root (setupsType uses) profile width capacity
        (.bytes tag) stated (.bytes proof)).run I env [] [] := by
    simp only [eval, verifierDef, holds, List.length_cons, List.length_nil, beq_self_eq_true,
      Bool.and_self, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
    exact Code.adequate_body I env [] (verifier_related _ _ _ _ _ _ _ _) []
  refine same.trans ?_
  have prefixLine := beginLine install env root tag profile naturals (claimTy := claim) typed
    numbersAt x
  have carry : callAt I env [] [] 3 [] [stated] = pure (setupsValue I setups) := by
    exact carried
  have hear (args) : callAt I env [] [] 0 [] args = meaning I hearer naturals args :=
    congrFun hearing args
  have decide (args) : callAt I env [] [] 1 [] args = meaning I decision naturals args :=
    congrFun decisionAt args
  have guard : Expression.value I env [] [] (.function chunked.key noStatics [.bytes proof]) =
      .ok (.bool (isChunked proof.data.toList)) := install.functions.chunked proof
  dsimp only
  rw [verifierCode, Code.run_compute, guard]
  simp only [orEnd, pure_bind, Code.run_branch, Code.run_ret, bind_pure, verifierProcess]
  cases framed : isChunked proof.data.toList with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, rejected_run]
  | true =>
    simp only [↓reduceIte]
    rw [prefixLine]
    simp only [closedState, Code.run_compute, Expression.value, orEnd,
      pure_bind, Code.run_call, carry, Code.run_under, hear, decide, Code.run_ret, bind_pure]
    have inside := check_both vocabulary holds uses test serves setups shares env
      rfl _ _ (hears stated) (asks stated)
    erw [inside]
    obtain ⟨handler, installed⟩ := install.installed profile
    have actual : line [profile] [] = .ok handler := by
      unfold line
      rw [packageMeaning_mk]
      simp only [Nat.zero_le, ↓reduceIte, List.map_nil, List.take_zero, meanings_nil,
        packageMeanings_nil, List.drop_zero]
      exact installed
    have start : Val.tuple [Val.bytes proof, Val.bytes ⟨(addressCell root.data.toList
        (lineInput I profile naturals claim tag x) []).toArray⟩, Val.inject 0 (Val.tuple [])] =
        packageState I width capacity root.data.toList lineOf ⟨[], none, proof.data.toList⟩ := by
      simp only [packageState, blockValue, Array.toArray_toList]
      rfl
    rw [underAt_known env [] [] 0 _ [] _ _ line _ handler rfl (count profile) actual,
      start, ← (lineSimulates install installed root.data.toList lineOf).run,
      bind_map_left, bind_map_left]
    refine bind_congr (m := OracleComp (signature I)) fun result => ?_
    obtain ⟨out,s⟩ := result
    have empty : ByteArray.empty.data.toList = [] := rfl
    simp only [Prod.map, id, projectAt, packageState, List.getElem?_cons_zero,
      List.getElem?_cons_succ, inScope, pure_bind, List.mapM_nil, except_pure_ok,
      Except.bind, List.map, I.apply_dataEq_bytes, Code.run_branch, rejected_run,
      Code.run_ret, bind_pure, readerEnd, empty]
    simp

end QuodLibrary.Transport

/-! ## The verifier wrapper is the theory's side of it -/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment QuodLibrary.Commitment.Keeper
open Keeper Quod.Datum.Binders QuodLibrary.Transport

variable {v : Vocabulary} (I : Interpretation v)

set_option maxHeartbeats 1200000 in
/-- **The verifier's wrapper is the theory's side of it.** Where the first family is the claim's
type, the hearing and the decision hear and ask as the stage may, and the reader gives the setups,
the language's `eval` of the wrapper with the hearer, the decision, the code of the naturals and
the reader at its slots and with the line's package and the checking package installed is the
theory's side of the wrapper (`verifierProcess`) at the hearing and the decision. -/
theorem verifierDef_process {width capacity : Nat}
    (install : QuodLibrary.Transport.LineInstallation I width capacity)
    (vocabulary : Vocabulary) (holds : v.holds vocabulary = true) (uses : List Use)
    (test : Occurrence I (groundsOf uses) → Process I Bool)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (shares : ∀ entry ∈ withSetups I setups, CheckShare I (groundsOf uses) test entry.1 entry.2)
    (root : ByteArray) (profile : Nat) (hearer decision : Resolved) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (claim : GroundTy)
    (typed : families.head? = some fun _ => claim)
    (hears : ∀ stated, Effects.Only ([Core.coin.key, Core.receive.key] ++
      uses.map (.ofKind ·.kind.key .receive)) (meaning I hearer naturals [stated]))
    (asks : ∀ stated view, Effects.Only (uses.map (.ofKind ·.kind.key .query))
      (meaning I decision naturals [stated, view]))
    (given : ElAll I.carrier [.bytes, claim, .bytes]) (reader : Resolved)
    (carried : meaning I reader naturals [encode I.carrier claim given.2.1] =
      pure (setupsValue I setups)) :
    let keeper := checkingPackage vocabulary uses
    let lineOf := QuodLibrary.Transport.lineInput I profile naturals claim given.1 given.2.1
    eval I
        ⟨families,
          [fun _ values => meaning I hearer naturals values,
            fun _ values => meaning I decision naturals values,
            fun _ _ => meaning I (.mk (QuodLibrary.Transport.naturalsCode profile width capacity
              naturals.length) 0 [] [] [] []) naturals [],
            fun _ values => meaning I reader naturals values],
          [packageMeaning I (.mk (QuodLibrary.Transport.linePackage width capacity) 0 [] [] [] []),
            evalPackage I ⟨[], uses.map fun use => meaning I use.code.check, []⟩ keeper]⟩
        (verifierDef vocabulary (uses.map (·.kind)) (setupsType uses) keeper.signature root
          profile width capacity)
        [] (encodeAll I.carrier _ given) =
      verifierProcess I profile (QuodLibrary.Transport.lineDraw I width capacity)
        (QuodLibrary.Transport.lineCell I install.admitted root.data.toList lineOf) (groundsOf uses)
        test (meaning I hearer naturals [encode I.carrier claim given.2.1])
        (fun view => meaning I decision naturals [encode I.carrier claim given.2.1, view])
        given.2.2.1.data.toList := by
  have declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind := fun use member =>
    CommitmentCode.serves_declared (serves use member) holds
  exact verifierDef_at_calls I install vocabulary holds uses test serves setups
    shares root profile hearer decision naturals families claim typed hears asks given
    (fun _ => meaning I hearer naturals) (fun _ => meaning I decision naturals)
    (numbers I profile width capacity naturals) (fun _ => meaning I reader naturals)
    rfl rfl rfl carried

end QuodLibrary.Transport

/-! ## The framed verifier and the deterministic stream -/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment QuodLibrary.Commitment.Keeper
open LineProof

variable {v : Vocabulary} (I : Interpretation v)

/-- **The verifier's side as a stream**: where the cells are fixed seeds and the proof
is framed, the theory's side of the verifier's wrapper, its ends read as rejections, returns a
value exactly where the deterministic stream of the checked hearing reaches it. -/
theorem verifierProcess_stream (profile : Nat) {Seed : Type}
    (draw : Nat → (type : CoinTypeOf v) → Seed → Option (CoinOf I type))
    (cell : List (List UInt8) → Process I Seed) (seeds : List (List UInt8) → Seed)
    (g : Grounds) (test : Occurrence I g → Process I Bool) (fixed)
    (cells : ∀ before, simulateQ (settling I fixed) (cell before) = pure (seeds before))
    (hearing : Process I (Val I.carrier)) (decision : Val I.carrier → Process I (Val I.carrier))
    (proof : List UInt8) (framed : QuodLibrary.Transport.isChunked proof = true)
    (answered : Effects.Only [Core.coin.key, Core.receive.key]
      (simulateQ (settling I fixed) ((simulateQ (checking I g test) (hearing >>= decision)).run
        [])))
    (out : Val I.carrier) :
    rejecting (simulateQ (settling I fixed)
        (verifierProcess I profile draw cell g test hearing decision proof)) = pure out ↔
      ∃ path table, stream (m := Id) draw seeds chunkFrames.next
        (checkedHearing I profile g test fixed (hearing >>= decision) []) [] none proof =
          some (path, (out, table)) := by
  let body := (simulateQ (checking I g test) (hearing >>= decision)).run []
  let p := simulateQ (settling I fixed) body
  have streamLaw := reader_stream profile draw (fun b => pure (seeds b))
    (Prod.fst <$> p) (answered.map Prod.fst) [] none proof
  unfold verifierProcess
  simp only [framed, ↓reduceIte]
  rw [ended profile draw cell seeds fixed cells, simulateQ_map]
  erw [streamLaw, hearingOfBy_map, LineProof.project, pure_bind]
  exact LineProof.returned _ _

end QuodLibrary.Transport

end
