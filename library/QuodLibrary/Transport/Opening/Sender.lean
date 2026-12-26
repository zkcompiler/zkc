module

public import QuodLibrary.Transport.Opening.Law
public import QuodLibrary.Commitment.Prover.Law
public import QuodLibrary.Transport.Sender
import Demonstrandum.Semantics.Plain

/-!
# The sender's wrapper is the speaking group under the handler that commits

**The sender's wrapper runs as the speaking group under the handler that commits**
(`senderDef_process`). The sender's wrapper of the line with the package that commits to the uses
(`senderDef`), run by the language's `eval` with the line's sender package and the committing
package installed at the commitments and presentations of the uses and at their setups, is the
line's sender (`QuodLibrary.Transport.senderProcess`) at the speaking group and the decision at its
view under the handler that commits (`Demonstrandum.Opening.committing`).

The wrapper writes the line's prefix as the verifier's does (`beginLine`). The speaking group's
result is a triple whose first item is the view (`first_view`, `givenView`). The group and the
decision run under the committing package, which, with its table forgotten, is the handler that
commits (`commit_both`, from `QuodLibrary.Commitment.committingPackage_simulates`).

SKELETON: real.
-/

@[expose] public section

/-! ## Taking the submitted view and running both slots of the sender -/

namespace QuodLibrary.Transport.Keeper

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment QuodLibrary.Commitment.Keeper
open Quod.Datum.Binders
open QuodLibrary.Transport

variable {v : Vocabulary} {I : Interpretation v} {width capacity : Nat}

/-- A speaking group whose results are triples, then the decision at its first item, is
the group and the decision at its view (`givenView`). -/
theorem first_view (p : Process I (Val I.carrier))
    (decide : Val I.carrier → Process I (Val I.carrier))
    (safe : Safe I (fun _ => True)
      (fun value => ∃ items, value = Val.tuple items ∧ items.length = 3) p) :
    (p >>= fun result => orEnd (projectAt result 0) >>= fun view =>
      decide view >>= fun _ => pure (Val.tuple [] : Val I.carrier)) =
        (fun _ => Val.tuple []) <$> (p >>= fun result =>
          decide (givenView I result)) := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    change ∃ items, x = Val.tuple items ∧ items.length = 3 at safe
    obtain ⟨items,rfl,sz⟩ := safe
    cases items with
    | nil => cases sz
    | cons view rest =>
      simp only [pure_bind,projectAt,List.getElem?_cons_zero,inScope,orEnd,
        givenView,map_eq_bind_pure_comp]
      rfl
  | query_bind q k ih =>
    simp only [bind_assoc,map_bind]
    apply bind_congr
    intro value
    cases q with
    | inr => exact nomatch value
    | inl => simpa only [map_bind] using ih value (safe.2 value)

/-- **The speaking group and the decision under the committing package** are the group
and the decision under the handler that commits. -/
theorem commit_both (vocabulary : Vocabulary) (holds : v.holds vocabulary = true) (uses : List Use)
    (programs : Programs I (groundsOf uses))
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (shares : ∀ entry ∈ withSetups I setups,
      CommitShare I (groundsOf uses) programs entry.1 entry.2)
    (env : Environment I) (found : env.packages[1]? =
      some (evalPackage I (commitEnv I uses) (committingPackage vocabulary uses)))
    (speaking : Process I (Val I.carrier)) (decide : Val I.carrier → Process I (Val I.carrier))
    (own : List OperationKey) (local_ : own.all Apart = true)
    (speaks : Effects.Only ([Core.send.key, Core.getCoin.key] ++
      uses.map (.ofKind ·.kind.key .send) ++ own) speaking)
    (asks : ∀ view, Effects.Only (uses.map (.ofKind ·.kind.key .query)) (decide view)) :
    let group := speaking >>= fun result => decide (givenView I result)
    (underAt I env [] [] 1 [] [setupsValue I setups] (.tuple [])
        ((fun _ => Val.tuple []) <$> group) >>= fun r => orEnd (projectAt r 0)) =
      (fun _ => Val.tuple []) <$>
        (Prod.fst <$> (simulateQ (committing I (groundsOf uses) programs) group).run []) := by
  have declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind := fun use member =>
    CommitmentCode.serves_declared (serves use member) holds
  have installed : ∃ h, evalPackage I (commitEnv I uses) (committingPackage vocabulary uses)
      [] [setupsValue I setups] = .ok h := by
    exact evalPackage_installed _ holds rfl rfl
  obtain ⟨h,law⟩ := installed
  let ks := [Core.send.key, Core.getCoin.key] ++ uses.map (.ofKind ·.kind.key .send) ++ own ++
    uses.map (.ofKind ·.kind.key .query)
  intro group
  have only : Effects.Only ks group :=
    (speaks.mono (List.subset_append_left _ _)).bind fun x =>
      (asks _).mono (List.subset_append_right _ _)
  have allowed (op : Operation I) (mem : op.declaration.key ∈ ks) : ∀ k a,
      op.declaration.key = .ofKind k a → k ∈ uses.map (·.kind.key) ∧ a ≠ .receive := by
    intro k a eq
    simp only [ks,eq,List.mem_append,List.mem_cons,List.not_mem_nil,List.mem_map] at mem
    rcases mem with ((((h|h|h)|⟨u,mem,h⟩)|localKey)|⟨u,mem,h⟩)
    all_goals first
      | contradiction
      | cases h; exact ⟨List.mem_map_of_mem mem,by decide⟩
      | have off := List.all_eq_true.mp local_ _ localKey
        simp [Apart] at off
  have step := committingPackage_simulates I vocabulary uses programs serves declared setups
    shares law _ rfl
  rw [enclosed env _ _ h found law (committing I (groundsOf uses) programs)
    (fun t => (.tuple [],heldTable I t)) ks (fun op t m => step op t (allowed op m))
    (fun _ => rfl) _ (only.map _) [] rfl,simulateQ_map,StateT.run_map]
  simp only [Functor.map_map]


end QuodLibrary.Transport.Keeper

/-! ## The sender wrapper and the writer at the submitted typed pair -/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary.Commitment QuodLibrary.Commitment.Keeper
open Keeper Quod.Datum.Binders QuodLibrary.Transport

variable {v : Vocabulary} (I : Interpretation v)

set_option maxHeartbeats 1200000 in
/-- **The sender's wrapper is the line's sender at the group under the handler that commits.**
Where the first two of five families are the claim's and the witness's types, the speaking group
speaks as the stage may and gives triples, the decision asks as it may, and the reader gives the
setups, the language's `eval` of the wrapper with the speaker, the decision, the code of the
naturals and the reader at its slots and with the line's sender package and the committing
package installed is the line's sender (`QuodLibrary.Transport.senderProcess`) at the speaking
group and the decision at its view under the handler that commits. -/
theorem senderDef_process {width capacity : Nat}
    (install : QuodLibrary.Transport.LineInstallation I width capacity)
    (vocabulary : Vocabulary) (holds : v.holds vocabulary = true) (uses : List Use)
    (programs : Programs I (groundsOf uses))
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (setups : SetupsOf I uses)
    (shares : ∀ entry ∈ withSetups I setups,
      CommitShare I (groundsOf uses) programs entry.1 entry.2)
    (root : ByteArray) (profile : Nat) (speaker decision : Resolved) (naturals roles : List Nat)
    (families : List (List Nat → GroundTy)) (claim witness : GroundTy)
    (typed : families.take 2 = [fun _ => claim, fun _ => witness]) (five : families.length = 5)
    (own : List OperationKey) (local_ : own.all Apart = true)
    (speaks : ∀ stated known, Effects.Only ([Core.send.key, Core.getCoin.key] ++
      uses.map (.ofKind ·.kind.key .send) ++ own) (meaning I speaker (naturals ++ roles)
        [stated, known]))
    (triple : ∀ (stated : El I.carrier claim) (known : El I.carrier witness), Safe I (fun _ => True)
      (fun value => ∃ items, value = Val.tuple items ∧ items.length = 3)
      (meaning I speaker (naturals ++ roles)
        [encode I.carrier claim stated, encode I.carrier witness known]))
    (asks : ∀ stated view, Effects.Only (uses.map (.ofKind ·.kind.key .query))
      (meaning I decision naturals [stated, view]))
    (given : ElAll I.carrier [.bytes, claim, witness]) (reader : Resolved)
    (carried : meaning I reader naturals [encode I.carrier claim given.2.1] =
      pure (setupsValue I setups)) :
    let keeper := committingPackage vocabulary uses
    let lineOf := QuodLibrary.Transport.lineInput I profile naturals claim given.1 given.2.1
    let stated := encode I.carrier claim given.2.1
    eval I
        ⟨families,
          [fun _ values => meaning I speaker (naturals ++ roles) values,
            fun _ values => meaning I decision naturals values,
            fun _ _ => meaning I (.mk (QuodLibrary.Transport.naturalsCode profile width capacity
              naturals.length) 0 [] [] [] []) naturals [],
            fun _ values => meaning I reader naturals values],
          [packageMeaning I (.mk (QuodLibrary.Transport.senderPackage width capacity) 0 [] [] []
            []),
            evalPackage I ⟨[], uses.flatMap fun use =>
              [meaning I use.code.commit, meaning I use.code.present], []⟩ keeper]⟩
        (senderDef vocabulary (uses.map (·.kind)) (setupsType uses) own keeper.signature root
          profile width capacity)
        [] (encodeAll I.carrier _ given) =
      QuodLibrary.Transport.senderProcess I profile install.admitted root.data.toList lineOf
        ((·.1) <$> (simulateQ (committing I (groundsOf uses) programs)
          (meaning I speaker (naturals ++ roles) [stated, encode I.carrier witness given.2.2.1] >>=
            fun result => meaning I decision naturals
              [stated, givenView I result])).run []) := by
  have declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind := fun use member =>
    CommitmentCode.serves_declared (serves use member) holds
  obtain ⟨tag,x,y,⟨⟩⟩ := given
  change ByteArray at tag
  let stated := encode I.carrier claim x
  let known := encode I.carrier witness y
  let lineOf := lineInput I profile naturals claim tag x
  let keeper := committingPackage vocabulary uses
  let line := packageMeaning I (.mk (senderPackage width capacity) 0 [] [] [] [])
  let env : Environment I := ⟨families,
    [fun _ args => meaning I speaker (naturals ++ roles) args,
     fun _ args => meaning I decision naturals args,
     numbers I profile width capacity naturals, fun _ args => meaning I reader naturals args],
    [line, evalPackage I (commitEnv I uses) keeper]⟩
  have same : eval I env (senderDef vocabulary (uses.map (·.kind)) (setupsType uses) own
      keeper.signature root profile width capacity) [] [.bytes tag, stated, known] =
      (senderCode root (setupsType uses) profile width capacity
        (.bytes tag) stated known).run I env [] [] := by
    simp only [eval, senderDef, holds, List.length_cons, List.length_nil, beq_self_eq_true,
      Bool.and_self, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
    exact Code.adequate_body I env [] (sender_related _ _ _ _ _ _ _ _) []
  refine same.trans ?_
  have typedFirst : families.head? = some fun _ => claim := by
    cases families with
    | nil => cases typed
    | cons a rest => exact congrArg List.head? typed
  have prefixLine := beginLine install env root tag profile naturals (claimTy := claim) typedFirst
    rfl x
  have carry : callAt I env [] [] 3 [] [stated] = pure (setupsValue I setups) := carried
  have speak (args) : callAt I env [] [] 0 [] args = meaning I speaker (naturals ++ roles) args :=
    rfl
  have decide (args) : callAt I env [] [] 1 [] args = meaning I decision naturals args := rfl
  dsimp only
  rw [senderCode,prefixLine]
  simp only [closedState, Code.run_compute, Expression.value, orEnd, pure_bind, Code.run_call,
    carry, Code.run_under, speak, decide, Code.run_ret, bind_pure]
  have get := first_view _ (fun view => meaning I decision naturals [stated,view]) (triple x y)
  have inside := commit_both vocabulary holds uses programs serves setups shares
    env
    rfl _ _ own local_ (speaks stated known) (asks stated)
  erw [get,inside]
  obtain ⟨handler, installed⟩ := install.installsSender profile
  have actual : line [profile] [] = .ok handler := by
    unfold line
    rw [packageMeaning_mk]
    simp only [Nat.zero_le, ↓reduceIte, List.map_nil, List.take_zero, meanings_nil,
      packageMeanings_nil, List.drop_zero]
    exact installed
  have start : Val.tuple [Val.bytes ByteArray.empty, Val.bytes ⟨(addressCell root.data.toList
      (lineInput I profile naturals claim tag x) []).toArray⟩, Val.inject 0 (Val.tuple [])] =
      senderState I width capacity root.data.toList lineOf ⟨[], none⟩ := rfl
  rw [underAt_known env [] [] 0 _ [] _ _ line _ handler rfl (count profile) actual,
    start, ← (senderSimulates install installed root.data.toList lineOf).run,
    bind_map_left,bind_map_left]
  unfold senderProcess
  rw [simulateQ_map, StateT.run_map, bind_map_left]
  conv_rhs => rw [map_eq_bind_pure_comp]
  refine bind_congr (m := OracleComp (signature I)) fun result => ?_
  obtain ⟨out,s⟩ := result
  rfl

end QuodLibrary.Transport

end
