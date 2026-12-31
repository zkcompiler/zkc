module

public import Demonstrandum.Source.Decision.Code

/-!
# A told check and a call in the decision's code

A told check is a call of the description's own slot and a branch on its outcome, which goes on
where the check holds and rejects otherwise; it decides as the fold's check. A call of a child
reads the child's transcript, an entry of the transcript, and calls the slot of its site at the
claim and that transcript; it decides as the fold's call, where the slot holds a meaning that
decides as the decision of the linked child.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {source : Place}
  {bench : Bench I} {environment : Environment I} {final : List CallSite}
  {indices : List Nat} {transcript : Val I.carrier}

/-- **A told check**: the call of the check and the branch on its outcome decide as the fold's
check, and bind no value of the fold. -/
theorem check_decided (benched : Benched source bench environment final) {scope : CodeScope}
    {values held : List (Val I.carrier)} (reading : Reading scope values held transcript)
    {slot : Nat} {naturals : List Size} {arguments positions : List Nat}
    (written : slot < source.slots.length ∧
      naturals.all (·.wellScoped source.naturals indices.length) = true)
    (mapped : arguments.mapM scope.position = .ok positions) :
    Decided environment bench.naturals indices transcript
      [.call .bool slot naturals positions,
        .branch Core.unit .boolean 0
          [ending .reject Core.unit, .mk [.compute Core.unit (.tuple [])] 0]]
      (callMeaning bench.environment bench.naturals indices held slot naturals arguments >>=
        fun outcome => (fun _ => (scope.entry, held)) <$> checked outcome)
      scope.extra.extra values := by
  intro rest result next agree
  have same := benched.linked.action reading.tied indices (.call .bool slot naturals arguments)
    (.call .bool slot naturals positions) written (by rw [Action.code, mapped]; rfl)
  simp only [Bench.place, List.append_nil] at same
  rw [List.cons_append, List.cons_append, List.nil_append, evalStatements_cons, same]
  change decidingOf I (callMeaning bench.environment bench.naturals indices held slot naturals
    arguments >>= _) = _
  rw [decidingOf_bind, decidingOf_bind, bind_assoc]
  refine congrArg _ (funext fun outcome => ?_)
  rw [evalStatements_cons, evalStatement_branch]
  change decidingOf I (branchMeaning .boolean (some outcome) 2 (outcome :: values) _ >>= _) = _
  rw [decides_check, decidingOf_bind, decidingOf_map_bind]
  refine congrArg _ (funext fun _ => ?_)
  exact agree _ held ((reading.extra outcome).extra _)

/-- **A call of a child**: the read of the child's transcript and the call of the slot of the
site decide as the fold's call, and bind the transcript and then the output. -/
theorem invoke_decided (benched : Benched source bench environment final) {scope : CodeScope}
    {values held : List (Val I.carrier)} (reading : Reading scope values held transcript)
    {protocol claim : Nat} {naturals : List Size} {players witnesses : List Nat}
    {played : List Bool} {output heard : Ty} {results : List Ty} {code : List Statement}
    {after : CodeScope}
    (built : Local.decision source.slots.length
      (.invoke protocol naturals players claim witnesses played output heard results) scope =
        .ok (code, after))
    (within : after.sites.toList <+: final) :
    Decided environment bench.naturals indices transcript code
      (Local.decides bench
        (.invoke protocol naturals players claim witnesses played output heard results) indices
        transcript scope.entry held) after values := by
  simp only [Local.decision] at built
  obtain ⟨claimed, placed, last⟩ := Check.of_bind built
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj last)
  obtain ⟨callee, decision, filled, found, same⟩ :=
    benched.calls scope.sites.size ⟨protocol, naturals, players⟩ (site_of_prefix within)
  intro rest result next agree
  rw [List.cons_append, evalStatements_cons, decidingOf_bind, CodeScope.read,
    evalStatement_compute, decides_entry environment bench.naturals indices values _ _
      transcript reading.position]
  simp only [Local.decides]
  rw [decidingOf_bind, bind_assoc]
  refine congrArg _ (funext fun child => ?_)
  have taken : Tied scope.extra.taken (child :: values) held [] :=
    (reading.extra child).tied.same rfl rfl rfl
  obtain ⟨value, here, there⟩ := taken.position placed
  have arguments : valuesAt (child :: values) [claimed, 0] = some [value, child] := by
    simp [valuesAt, there]
  rw [List.cons_append, List.nil_append, evalStatements_cons, evalStatement_call, found, here]
  cases sized : naturals.mapM (sized bench.naturals indices) with
  | error which =>
    have called : callMeaning environment bench.naturals indices (child :: values)
        (source.slots.length + scope.sites.size) naturals [claimed, 0] = exit which := by
      unfold callMeaning
      simp only [filled, sized, inScope, bind, Except.bind]
    rw [called, exit_bind, decidingOf_exit]
    change _ = decidingOf I (exit .fault) >>= next
    rw [decidingOf_exit]
    rfl
  | ok sizes =>
    have called : callMeaning environment bench.naturals indices (child :: values)
        (source.slots.length + scope.sites.size) naturals [claimed, 0] =
          callee sizes [value, child] := by
      unfold callMeaning
      simp only [filled, sized, arguments, inScope, bind, Except.bind, pure, Except.pure]
    rw [called, decidingOf_bind, same]
    change _ = decidingOf I (_ <$> decision sizes value child) >>= next
    rw [decidingOf_map_bind]
    refine congrArg _ (funext fun given => ?_)
    have top : atLevel (child :: values) scope.depth = some child := by
      rw [← reading.tied.depth]
      exact atLevel_top child values
    exact agree (given :: child :: values) (given :: child :: held)
      ⟨(((reading.extra child).tied.bindAt top).bind given).same rfl rfl rfl,
        ((reading.extra child).extra given).source⟩

end

end Demonstrandum.Source
