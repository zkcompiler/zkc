module

public import Demonstrandum.Source.Decision.Code

/-!
# A branch in the decision's code

A branch among everyone in the decision's code reads the case of the transcript, branches on
its subject as the fold selects, and in the arm that the subject selects opens the case: in
the arm's own case it decides the arm on the case's transcript and packs what the arm yields,
and it rejects every other case. After the branch it takes the yielded values off the tuple.
It decides as the fold's branch, where the code of the steps of each arm decides as the fold's
steps and each arm yields as many values as the branch has results.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}
  {environment : Environment I} {naturals indices : List Nat}

/-! ## The cases of other arms -/

/-- No case decides among bodies that reject. -/
theorem deciding_rejected (type : Ty) (values : List (Val I.carrier)) :
    (count position : Nat) →
    decidingOf I (evalArm I environment naturals (List.replicate count (otherArm type)) position
      indices values) = failure
  | 0, _ => by
    rw [List.replicate_zero, evalArm_nil, decidingOf_exit]
  | count + 1, 0 => by
    rw [List.replicate_succ, evalArm_zero, otherArm, ending, evalBody_mk, evalStatements_cons,
      evalStatement_exit, exit_bind, decidingOf_exit]
  | count + 1, position + 1 => by
    rw [List.replicate_succ, evalArm_succ]
    exact deciding_rejected type values count position

/-- **Among the cases of a transcript, the arm's own decides and the others reject.** -/
theorem deciding_others (type : Ty) (own : Body) (after : Nat)
    (values : List (Val I.carrier)) : (first position : Nat) →
    decidingOf I (evalArm I environment naturals
        (List.replicate first (otherArm type) ++ own :: List.replicate after (otherArm type))
        position indices values) =
      if position = first then decidingOf I (evalBody I environment naturals own indices values)
      else failure
  | 0, 0 => by
    rw [List.replicate_zero, List.nil_append, evalArm_zero]
    rfl
  | 0, position + 1 => by
    rw [List.replicate_zero, List.nil_append, evalArm_succ, deciding_rejected]
    rfl
  | first + 1, 0 => by
    rw [List.replicate_succ, List.cons_append, evalArm_zero, otherArm, ending, evalBody_mk,
      evalStatements_cons, evalStatement_exit, exit_bind, decidingOf_exit]
    rfl
  | first + 1, position + 1 => by
    rw [List.replicate_succ, List.cons_append, evalArm_succ,
      deciding_others type own after values first position]
    simp only [Nat.add_right_cancel_iff]

/-! ## What an arm yields -/

/-- **What follows an arm is read at as many values as the arm yields.** -/
theorem decidesArm_yields (bench : Bench I) {count : Nat} (given : Val I.carrier)
    (held : List (Val I.carrier)) {β : Type}
    (first second : List (Val I.carrier) → OptionT (OracleComp (Asks I)) β)
    (same : ∀ yielded, yielded.length = count → first yielded = second yielded) :
    (arms : List LocalBlock) → ArmsCounted count arms → (position : Nat) →
    decidingOf I (LocalBlock.decidesArm bench arms position indices given held) >>= first =
      decidingOf I (LocalBlock.decidesArm bench arms position indices given held) >>= second
  | [], _, _ => by
    simp only [LocalBlock.decidesArm, decidingOf_exit]
    rfl
  | .mk steps positions :: rest, counted, 0 => by
    rw [ArmsCounted] at counted
    simp only [LocalBlock.decidesArm]
    rw [decidingOf_bind, bind_assoc, bind_assoc]
    refine congrArg _ (funext fun after => ?_)
    exact deciding_at?_congr _ _ _ _ fun yielded found =>
      same yielded ((valuesAt_length _ _ _ found).trans counted.1)
  | .mk _ _ :: rest, counted, position + 1 => by
    rw [ArmsCounted] at counted
    simp only [LocalBlock.decidesArm]
    exact decidesArm_yields bench given held first second same rest counted.2.2 position

/-! ## The body of an arm -/

/-- A decision on a case of the transcript: where the case is the one at `own`, the decision on
the case's transcript; a failure at every other case and at a value that is no case. -/
def onCase {β : Type} (case : Val I.carrier) (own : Nat)
    (decide : Val I.carrier → OptionT (OracleComp (Asks I)) β) :
    OptionT (OracleComp (Asks I)) β :=
  match case with
  | .inject at_ given => if at_ = own then decide given else failure
  | _ => failure

/-- A decision that fails on every transcript fails on every case. -/
theorem onCase_failure {β : Type} (case : Val I.carrier) (own : Nat) :
    onCase case own (fun _ => (failure : OptionT (OracleComp (Asks I)) β)) = failure := by
  unfold onCase
  split
  · split <;> rfl
  · rfl

/-- **The body of an arm decides the arm on its own case**, where the code of its steps decides
as the fold's steps on the transcript of the case. -/
theorem armBody_decided (bench : Bench I) (type : Ty) (first after level : Nat)
    {arm last : CodeScope} {statements : List Statement} {steps : List Local}
    {positions places : List Nat} {values held : List (Val I.carrier)} {case : Val I.carrier}
    (tied : Tied arm values held []) (found : atLevel values level = some case)
    (placed : positions.mapM last.position = .ok places)
    (decided : ∀ given, Decided environment naturals indices given statements
      (Local.decidesAll bench steps indices given 0 held) last (given :: values)) :
    decidingOf I (evalBody I environment naturals
        (.mk [.branch type .variant (arm.at level)
          (List.replicate first (otherArm type) ++
            .mk (statements ++ [.compute type (.tuple places)]) 0 ::
              List.replicate after (otherArm type))] 0) indices values) =
      onCase case first fun given =>
        decidingOf I (Local.decidesAll bench steps indices given 0 held >>= fun out =>
          at? out.2 positions) >>= fun yielded => pure (.tuple yielded) := by
  have here : values[arm.at level]? = some case := by
    rw [CodeScope.at, ← tied.depth, atLevel_position (atLevel_some found), found]
  have last : ∀ value : Val I.carrier, decidingOf I
      (evalStatements I environment naturals [] 0 indices (value :: values)) = pure value :=
    fun _ => rfl
  rw [evalBody_mk, evalStatements_cons, evalStatement_branch, decidingOf_bind,
    branchMeaning_selected, here]
  simp only [last, bind_pure]
  cases case with
  | inject at_ given =>
    change decidingOf I (evalArm I environment naturals _ at_ indices (given :: values)) =
      if at_ = first then _ else failure
    rw [deciding_others]
    by_cases own : at_ = first
    · subst own
      simp only [↓reduceIte]
      rw [evalBody_mk,
        decided given [.compute type (.tuple places)] 0 (fun out =>
          decidingOf I (at? out.2 positions) >>= fun yielded => pure (.tuple yielded)),
        decidingOf_bind, bind_assoc]
      intro later group reading
      obtain ⟨yielded, mine, theirs⟩ := reading.tied.found _ _ placed
      rw [compute_tuple theirs]
      unfold at?
      rw [mine]
      rfl
    · simp only [own, ↓reduceIte]
  | _ =>
    change decidingOf I (exit .fault) = failure
    rw [decidingOf_exit]

/-! ## A branch -/

/-- The fold's branch at what its subject selects and a case of the transcript. -/
def branchDecision (bench : Bench I) (arms : List LocalBlock) (indices : List Nat)
    (held : List (Val I.carrier)) (entry : Nat)
    (chosen : Option (Nat × List (Val I.carrier))) (case : Val I.carrier) :
    Process I (Nat × List (Val I.carrier)) :=
  match chosen, case with
  | some (index, bound), .inject position payload =>
    if position = index then
      LocalBlock.decidesArm bench arms index indices payload bound >>= fun yielded =>
        pure (entry + 1, yielded.reverse ++ held)
    else exit .reject
  | _, _ => exit .fault

/-- The fold's branch reads the case of the transcript and decides at what its subject
selects. -/
theorem decides_branch (bench : Bench I) (form : BranchForm) (subject : Nat) (among : Bool)
    (results : List Ty) (arms : List LocalBlock) (indices : List Nat)
    (transcript : Val I.carrier) (entry : Nat) (held : List (Val I.carrier)) :
    Local.decides bench (.branch form subject among results arms) indices transcript entry held =
      entryAt transcript entry >>= fun case =>
        branchDecision bench arms indices held entry
          (selected form held[subject]? arms.length held) case := by
  simp only [Local.decides]
  refine congrArg _ (funext fun case => ?_)
  unfold branchDecision
  cases selected form held[subject]? arms.length held <;> cases case <;> rfl

/-- **The code of a branch decides as the fold's branch**, where the bodies of its arms decide
the arms at tied values and each arm yields as many values as the branch has results. -/
theorem branch_decided {bench : Bench I} {transcript : Val I.carrier} {form : BranchForm}
    {subject : Nat} {among : Bool} {results : List Ty} {arms : List LocalBlock}
    {scope after : CodeScope} {code : List Statement} {values held : List (Val I.carrier)}
    (base : Nat)
    (built : Local.decision base (.branch form subject among results arms) scope =
      .ok (code, after))
    (reading : Reading scope values held transcript)
    (counted : ArmsCounted results.length arms)
    (armsDecide : ∀ bodies sites, sites = after.sites →
      LocalBlock.decisionArms base form.binds (LocalBlock.transcripts arms).length
        (.tuple results) 0 arms scope.extra.taken = .ok (bodies, sites) →
      bodies.length = arms.length ∧ ∀ position later group case,
        Tied (if form.binds == 0 then scope.extra.taken else scope.extra.taken.bind) later group
          [] →
        atLevel later scope.depth = some case →
        decidingOf I (evalArm I environment bench.naturals bodies position indices later) =
          onCase case position fun given =>
            decidingOf I (LocalBlock.decidesArm bench arms position indices given group) >>=
              fun yielded => pure (.tuple yielded)) :
    Decided environment bench.naturals indices transcript code
      (Local.decides bench (.branch form subject among results arms) indices transcript
        scope.entry held) after values := by
  simp only [Local.decision] at built
  obtain ⟨chosen, placed, built⟩ := Check.of_bind built
  obtain ⟨⟨bodies, sites⟩, armed, last⟩ := Check.of_bind built
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj last)
  obtain ⟨sameCount, armsAt⟩ := armsDecide bodies sites
    (unpack_sites scope.extra.taken.depth 0 results { scope.extra.taken.extra with sites }).symm
    armed
  intro rest result next agree
  rw [List.cons_append, evalStatements_cons, decidingOf_bind, CodeScope.read,
    evalStatement_compute, decides_entry environment bench.naturals indices values _ _
      transcript reading.position, decides_branch, decidingOf_bind, bind_assoc]
  refine congrArg _ (funext fun case => ?_)
  have taken : Tied scope.extra.taken (case :: values) held [] :=
    (reading.extra case).tied.same rfl rfl rfl
  obtain ⟨value, here, there⟩ := taken.position placed
  have top : atLevel (case :: values) scope.depth = some case := by
    rw [← reading.tied.depth]
    exact atLevel_top case values
  have below : scope.depth < (case :: values).length := atLevel_some top
  rw [List.cons_append, evalStatements_cons, evalStatement_branch, decidingOf_bind,
    branchMeaning_selected, there, here, sameCount]
  have armCase : ∀ (index : Nat) (bound group : List (Val I.carrier)),
      Tied (if form.binds == 0 then scope.extra.taken else scope.extra.taken.bind) bound group
        [] →
      atLevel bound scope.depth = some case →
      decidingOf I (evalArm I environment bench.naturals bodies index indices bound) >>=
          (fun yielded => decidingOf I (evalStatements I environment bench.naturals
            ((CodeScope.unpack scope.extra.taken.depth 0 results
              { scope.extra.taken.extra with sites }).1 ++ rest) result indices
            (yielded :: case :: values))) =
        decidingOf I (branchDecision bench arms indices held scope.entry (some (index, group))
          case) >>= next := by
    intro index bound group tiedArm caseAt
    rw [armsAt index bound group case tiedArm caseAt]
    cases case with
    | inject position payload =>
      by_cases own : position = index
      · subst own
        simp only [onCase, branchDecision, ↓reduceIte]
        rw [bind_assoc, decidingOf_bind, bind_assoc]
        refine decidesArm_yields bench payload group _ _ (fun yielded length => ?_) arms counted
          position
        rw [pure_bind, decidingOf_pure, pure_bind]
        have loaded : Tied ({ scope.extra.taken.extra with sites } : CodeScope)
            (.tuple yielded :: Val.inject position payload :: values) held [] :=
          (taken.extra (.tuple yielded)).same rfl rfl rfl
        have level : atLevel (.tuple yielded :: Val.inject position payload :: values)
            scope.extra.taken.depth = some (.tuple yielded) := by
          rw [← taken.depth]
          exact atLevel_top _ _
        rw [unpack_eval environment bench.naturals indices results 0 loaded level rest result,
          ← length, partsFrom_all]
        have source : atLevel (yielded.reverse ++ .tuple yielded ::
            Val.inject position payload :: values)
            (CodeScope.unpack scope.extra.taken.depth 0 results
              { scope.extra.taken.extra with sites }).2.source = some transcript := by
          rw [(unpack_reads _ results 0 _).1]
          have kept := ((reading.extra (Val.inject position payload)).extra
            (.tuple yielded)).source
          exact (atLevel_append _ _ (atLevel_some kept)).trans kept
        have closed := agree _ (yielded.reverse ++ held)
          ⟨Tied.unpacked _ results 0 yielded length loaded, source⟩
        rw [(unpack_reads _ results 0 _).2] at closed
        exact closed
      · simp only [onCase, branchDecision, own, ↓reduceIte, decidingOf_exit]
        rfl
    | _ =>
      simp only [onCase, branchDecision, decidingOf_exit]
      rfl
  have faultCase : decidingOf I (exit .fault : Process I (Val I.carrier)) >>=
        (fun yielded => decidingOf I (evalStatements I environment bench.naturals
          ((CodeScope.unpack scope.extra.taken.depth 0 results
            { scope.extra.taken.extra with sites }).1 ++ rest) result indices
          (yielded :: case :: values))) =
      decidingOf I (branchDecision bench arms indices held scope.entry none case) >>= next := by
    simp only [branchDecision, decidingOf_exit]
    rfl
  cases form with
  | boolean =>
    cases value with
    | bool flag => cases flag <;> exact armCase _ _ _ taken top
    | _ => exact faultCase
  | natural =>
    cases value with
    | nat count => exact armCase _ _ _ taken top
    | _ => exact faultCase
  | variant =>
    cases value with
    | inject position payload =>
      exact armCase _ _ _ (taken.bind payload) ((atLevel_cons _ _ below).trans top)
    | _ => exact faultCase

end

end Demonstrandum.Source
