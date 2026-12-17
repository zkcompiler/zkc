module

public import Demonstrandum.Source.Program.Means
public import Demonstrandum.Source.Program.Scoped
public import Demonstrandum.Source.Program.Sites

/-!
# The code of a branch

A branch in the live code of a group: the branch statement, whose arms each run their steps and
yield the tuple of the case of the arm's transcript, where the branch is among everyone, and of
the results that the group holds; and the statements that take the case and the results off
that tuple. It means the branch of the group, where the code of each arm means the arm.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## An arm -/

/-- **The code of the first arm of arms.** Its steps are coded with nothing on the wire; the
other arms are coded after its call sites; and its body, where the code of its steps means
their run, is the arm of the group: the case of its transcript, where the branch is among
everyone, and what it yields. -/
theorem programArms_cons {addresses base : Nat} {variant : Option Ty} {payload : Nat} {type : Ty}
    {steps : List Local} {positions : List Nat} {rest : List LocalBlock} {index : Nat}
    {scope : CodeScope} {bodies : List Body} {sites : Array CallSite}
    (built : LocalBlock.programArms addresses base variant payload type index
      (.mk steps positions :: rest) scope = .ok (bodies, sites)) :
    ∃ statements last body others,
      Local.programs addresses base steps
        { (if payload == 0 then scope else scope.bind) with wire := [] } =
          .ok (statements, last) ∧
      LocalBlock.programArms addresses base variant payload type (index + 1) rest
        { scope with sites := last.sites } = .ok (others, sites) ∧
      bodies = body :: others ∧
      ∀ (environment : Environment I) (place : LocalPlace I) (naturals indices : List Nat)
        (values held : List (Val I.carrier)),
        Means environment naturals indices statements (Local.runs place steps indices held) last
          values [] →
        evalBody I environment naturals body indices values =
          Local.runs place steps indices held >>= fun inner =>
            (fun kept => Val.tuple
                ((if variant.isSome then [.inject index (.tuple inner.2)] else []) ++ kept)) <$>
              orEnd (inScope (valuesAt inner.1 positions)) := by
  simp only [LocalBlock.programArms, bind, Except.bind, pure, Except.pure] at built
  cases stepsBuilt : Local.programs addresses base steps
      { (if payload == 0 then scope else scope.bind) with wire := [] } with
  | error _ => simp only [stepsBuilt] at built; cases built
  | ok pair =>
    obtain ⟨statements, last⟩ := pair
    simp only [stepsBuilt] at built
    cases variant with
    | none =>
      dsimp only at built
      cases heldBuilt : positions.mapM last.position with
      | error _ => simp only [heldBuilt] at built; cases built
      | ok places =>
        simp only [heldBuilt] at built
        split at built
        · cases built
        rename_i pair restBuilt
        obtain ⟨others, later⟩ := pair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
        refine ⟨statements, last, _, others, rfl, restBuilt, rfl, ?_⟩
        intro environment place naturals indices values held means
        rw [evalBody_mk, List.append_assoc]
        refine means _ 0 _ fun later out tiedLast => ?_
        obtain ⟨kept, heldAt, valuesAt'⟩ := tiedLast.found positions places heldBuilt
        simp only [List.nil_append, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [compute_tuple valuesAt', evalStatements_nil, heldAt]
        simp only [inScope, orEnd, map_pure, List.getElem?_cons_zero]
    | some wire =>
      dsimp only at built
      cases heldBuilt : positions.mapM last.extra.extra.position with
      | error _ => simp only [heldBuilt] at built; cases built
      | ok places =>
        simp only [heldBuilt] at built
        split at built
        · cases built
        rename_i pair restBuilt
        obtain ⟨others, later⟩ := pair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
        refine ⟨statements, last, _, others, rfl, restBuilt, rfl, ?_⟩
        intro environment place naturals indices values held means
        rw [evalBody_mk, List.append_assoc]
        refine means _ 0 _ fun later out tiedLast => ?_
        have onWire := tiedLast.onWires
        rw [List.nil_append] at onWire
        have tiedClosed := (tiedLast.extra (Val.tuple out.2)).extra
          (Val.inject index (Val.tuple out.2))
        obtain ⟨kept, heldAt, valuesAt'⟩ := tiedClosed.found positions places heldBuilt
        have all : valuesAt (Val.inject index (Val.tuple out.2) :: Val.tuple out.2 :: later)
            (0 :: places) = some (Val.inject index (Val.tuple out.2) :: kept) := by
          simp only [valuesAt, List.getElem?_cons_zero, valuesAt']
        simp only [Option.isSome_some, ↓reduceIte, List.cons_append, List.nil_append]
        rw [compute_tuple onWire, evalStatements_cons, evalStatement_compute]
        simp only [evalExpression, List.getElem?_cons_zero, inScope]
        change (pure _ >>= _) = _
        rw [pure_bind, compute_tuple all, evalStatements_nil, heldAt]
        simp only [inScope, orEnd, map_pure, List.getElem?_cons_zero]

/-! ## The arm that a branch takes -/

/-- **The branch of the code takes the arm that the branch of the group takes**, where the
arms agree at tied values: at the values of the branch, and with the payload of the case where
the branch is over a variant. -/
theorem branchMeaning_tied {scope : CodeScope} {values held wired : List (Val I.carrier)}
    (tied : Tied scope values held wired) (form : BranchForm) {subject selected : Nat}
    (placed : scope.position subject = .ok selected) {count count' : Nat} (same : count = count')
    {arm arm' : Nat → List (Val I.carrier) → Process I (Val I.carrier)}
    (arms : ∀ position later group,
      Tied (if form.binds == 0 then scope else scope.bind) later group wired →
      arm position later = arm' position group) :
    branchMeaning form values[selected]? count values arm =
      branchMeaning form held[subject]? count' held arm' := by
  obtain ⟨value, here, there⟩ := tied.position placed
  subst same
  rw [here, there]
  unfold branchMeaning
  cases form with
  | boolean =>
    cases value with
    | bool flag => cases flag <;> exact arms _ values held tied
    | _ => rfl
  | natural =>
    cases value with
    | nat chosen => exact arms _ values held tied
    | _ => rfl
  | variant =>
    cases value with
    | inject position payload => exact arms position _ _ (tied.bind payload)
    | _ => rfl

/-! ## What a branch yields -/

/-- The first part of a tuple. -/
def firstPart (value : Val I.carrier) : Except Ending (Val I.carrier) :=
  match value with
  | .tuple items => inScope items[0]?
  | _ => .error .fault

theorem project_first (environment : Environment I) (naturals indices : List Nat)
    (yielded : Val I.carrier) (values : List (Val I.carrier)) :
    evalExpression I environment naturals indices (yielded :: values) (.project 0 0) =
      firstPart yielded := by
  cases yielded <;> rfl

/-- The first parts of a tuple are its first part and the parts after it. -/
theorem partsOf_first (count : Nat) (value : Val I.carrier) :
    partsOf (count + 1) value =
      firstPart value >>= fun taken => (taken :: ·) <$> partsFrom 1 count value := by
  cases value with
  | tuple items =>
    rw [← partsFrom_zero, partsFrom_succ]
    change _ = inScope items[0]? >>= fun taken =>
      (taken :: ·) <$> partsFrom 1 count (.tuple items)
    cases items[0]? <;> rfl
  | _ => rfl

/-! ## A branch -/

/-- **The code of a branch means the branch of the group**, where the code of its arms means
the arms at tied values. -/
theorem branch_means {environment : Environment I} (place : LocalPlace I) (base : Nat)
    (indices : List Nat) {form : BranchForm} {subject : Nat} {amongEveryone : Bool}
    {results : List Ty} {arms : List LocalBlock} {scope after : CodeScope}
    {code : List Statement} {values held wired : List (Val I.carrier)}
    (built : Local.program place.naturals.length base
      (.branch form subject amongEveryone results arms) scope = .ok (code, after))
    (tied : Tied scope values held wired)
    (armsMean : ∀ variant type bodies sites, variant.isSome = amongEveryone →
      sites = after.sites →
      LocalBlock.programArms place.naturals.length base variant form.binds type 0 arms scope =
        .ok (bodies, sites) →
      bodies.length = arms.length ∧
      ∀ position later group,
        Tied (if form.binds == 0 then scope else scope.bind) later group wired →
        evalArm I environment (place.naturals ++ place.addresses) bodies position indices later =
          LocalBlock.runArm place amongEveryone arms 0 position indices group) :
    Means environment (place.naturals ++ place.addresses) indices code
      (Local.run place (.branch form subject amongEveryone results arms) indices held) after
      values wired := by
  cases amongEveryone with
  | false =>
    simp only [Local.program, bind, Except.bind, pure, Except.pure, Bool.false_eq_true,
      ↓reduceIte] at built
    cases selected : scope.position subject with
    | error _ => simp only [selected] at built; cases built
    | ok chosen =>
    simp only [selected] at built
    split at built
    · cases built
    rename_i pair armed
    obtain ⟨bodies, sites⟩ := pair
    have same : sites = after.sites := by
      rw [← (Prod.mk.inj (Except.ok.inj built)).2, unpack_sites]
    obtain ⟨counted, arm⟩ := armsMean _ _ bodies sites rfl same armed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    intro rest result next agree
    change evalStatements I environment _ (Statement.branch _ form chosen bodies :: _) result
      indices values = _
    rw [evalStatements_cons, evalStatement_branch, Local.run, bind_assoc,
      branchMeaning_tied tied form selected counted arm]
    refine congrArg _ (funext fun yielded => ?_)
    have top : atLevel (yielded :: values) scope.depth = some yielded := by
      rw [← tied.depth]
      exact atLevel_top yielded values
    refine (unpack_means environment _ indices scope.depth yielded results 0 _
      (yielded :: values) held wired ((tied.extra yielded).sites sites) top rest result
      (fun kept => next (kept.reverse ++ held, [])) ?_).trans ?_
    · intro kept tiedKept
      exact agree _ (kept.reverse ++ held, []) (by simpa using tiedKept)
    · rw [partsFrom_zero]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      cases partsOf results.length yielded with
      | error which =>
        change exit which >>= _ = (exit which >>= _) >>= next
        rw [exit_bind, exit_bind, exit_bind]
      | ok kept =>
        change pure kept >>= _ = (pure kept >>= _) >>= next
        rw [pure_bind, pure_bind]
        rw [pure_bind]
  | true =>
    simp only [Local.program, bind, Except.bind, pure, Except.pure, ↓reduceIte] at built
    cases selected : scope.position subject with
    | error _ => simp only [selected] at built; cases built
    | ok chosen =>
    simp only [selected] at built
    split at built
    · cases built
    rename_i pair armed
    obtain ⟨bodies, sites⟩ := pair
    have same : sites = after.sites := by
      rw [← (Prod.mk.inj (Except.ok.inj built)).2, unpack_sites]
      rfl
    obtain ⟨counted, arm⟩ := armsMean _ _ bodies sites rfl same armed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    intro rest result next agree
    change evalStatements I environment _ (Statement.branch _ form chosen bodies :: _) result
      indices values = _
    rw [evalStatements_cons, evalStatement_branch, Local.run, bind_assoc,
      branchMeaning_tied tied form selected counted arm]
    refine congrArg _ (funext fun yielded => ?_)
    simp only [↓reduceIte, Nat.add_comm 1 results.length]
    change evalStatements I environment _ (Statement.compute _ (.project 0 0) :: _) result
      indices (yielded :: values) =
      (orEnd (partsOf (results.length + 1) yielded) >>= _) >>= next
    rw [evalStatements_cons, evalStatement_compute, project_first, partsOf_first]
    cases firstPart yielded with
    | error which =>
      change exit which >>= _ = (exit which >>= _) >>= next
      rw [exit_bind, exit_bind, exit_bind]
    | ok taken =>
      change pure taken >>= _ = _
      rw [pure_bind]
      have depth := tied.depth
      have top : atLevel (taken :: yielded :: values) scope.depth = some yielded := by
        rw [atLevel_cons _ _ (by simp only [List.length_cons, depth]; omega), ← depth]
        exact atLevel_top yielded values
      have above : atLevel (taken :: yielded :: values) (scope.depth + 1) = some taken := by
        have := atLevel_top taken (yielded :: values)
        rwa [List.length_cons, depth] at this
      refine (unpack_means environment _ indices scope.depth yielded results 1 _
        (taken :: yielded :: values) held (wired ++ [taken])
        ((((tied.extra yielded).sites sites).extra taken).onWire above) top rest result
        (fun kept => next (kept.reverse ++ held, [taken])) ?_).trans ?_
      · intro kept tiedKept
        exact agree _ (kept.reverse ++ held, [taken]) tiedKept
      · cases partsFrom 1 results.length yielded with
        | error which =>
          change exit which >>= _ = (exit which >>= _) >>= next
          rw [exit_bind, exit_bind, exit_bind]
        | ok kept =>
          change pure kept >>= _ = (pure (taken :: kept) >>= _) >>= next
          rw [pure_bind, pure_bind]
          change _ = pure _ >>= next
          rw [pure_bind]

end

end Demonstrandum.Source
