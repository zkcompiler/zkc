module

public import Demonstrandum.Source.Program.Means
public import Demonstrandum.Source.Program.Scoped
public import Demonstrandum.Source.Program.Sites

/-!
# The code of a loop

A loop in the live code of a group: the tuple of the initial values, the loop statement whose
body unpacks the carried values, runs the steps and packs the next values with the wire of the
round, and the statements that take the last values and the sequence of the rounds. It means
the loop of the group, where the code of its steps means their run at every scope and values
and the bound is read alike with and without the addresses.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- **A loop reads its values at the initial value and at the sequences alone**, and otherwise
through its round at as many items as sequences. -/
theorem loopMeaning_congr {naturals naturals' indices : List Nat}
    {values values' : List (Val I.carrier)} {bound : Size} {initial initial' : Nat}
    {over over' : List Nat}
    {round round' : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)}
    (start : values[initial]? = values'[initial']?)
    (count : sized naturals indices bound = sized naturals' indices bound)
    (read : valuesAt values over = valuesAt values' over')
    (same : ∀ done after carried items, items.length = over'.length →
      round done after carried items = round' done after carried items) :
    loopMeaning naturals indices values bound initial over round =
      loopMeaning naturals' indices values' bound initial' over' round' := by
  dsimp only [loopMeaning, loopRounds]
  rw [start, count, read]
  cases values'[initial']? with
  | none => rfl
  | some first =>
  cases sized naturals' indices bound with
  | error _ => rfl
  | ok bounded =>
  cases found : valuesAt values' over' with
  | none => rfl
  | some sequences =>
  have counted := Demonstrandum.Source.valuesAt_length values' over' sequences found
  change (_ <$> rounds bounded _ first) = (_ <$> rounds bounded _ first)
  refine congrArg (fun body => _ <$> rounds bounded body first) (funext fun index => funext
    fun carried => ?_)
  cases items : itemsAt sequences index.val with
  | none => rfl
  | some found =>
    have length : found.length = over'.length := by
      rw [← counted]; exact (List.mapM_eq_some_iff_forall₂.mp items).length_eq.symm
    simp only [same _ _ _ _ length]

/-- What follows a loop is read at pairs alone. -/
theorem loopMeaning_bind_congr {β : Type} (naturals indices : List Nat)
    (values : List (Val I.carrier)) (bound : Size) (initial : Nat) (over : List Nat)
    (round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier))
    (first second : Val I.carrier → Process I β)
    (same : ∀ last items, first (.tuple [last, items]) = second (.tuple [last, items])) :
    loopMeaning naturals indices values bound initial over round >>= first =
      loopMeaning naturals indices values bound initial over round >>= second := by
  dsimp only [loopMeaning, loopRounds]
  split
  · simp only [bind_map_left]
    exact congrArg _ (funext fun result => same _ _)
  · rw [exit_bind, exit_bind]

/-- **The code of a loop means the loop of the group**, where the code of its steps means
their run at every scope and values, and the bound is read alike with and without the
addresses. -/
theorem loop_means {environment : Environment I} (place : LocalPlace I) (base : Nat)
    (indices : List Nat) {bound : Size} {carried : List (Ty × Nat)} {over : List Nat}
    {steps : List Local} {positions : List Nat} {scope after : CodeScope}
    {code : List Statement} {values held wired : List (Val I.carrier)}
    (built : Local.program place.naturals.length base
      (.loop bound carried over (.mk steps positions)) scope = .ok (code, after))
    (tied : Tied scope values held wired)
    (count : sized (place.naturals ++ place.addresses) indices bound =
      sized place.naturals indices bound)
    (body : ∀ (done left : Nat) (inner last : CodeScope) (statements : List Statement)
      (stack group : List (Val I.carrier)), last.sites = after.sites →
      Local.programs place.naturals.length base steps inner = .ok (statements, last) →
      Tied inner stack group [] →
      Means environment (place.naturals ++ place.addresses) (done :: left :: indices) statements
        (Local.runs place steps (done :: left :: indices) group) last stack []) :
    Means environment (place.naturals ++ place.addresses) indices code
      (Local.run place (.loop bound carried over (.mk steps positions)) indices held) after
      values wired := by
  simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
  cases read : over.mapM scope.level with
  | error _ => simp only [read] at built; cases built
  | ok levels =>
  simp only [read] at built
  cases stepsBuilt : Local.programs place.naturals.length base steps
      (CodeScope.unpack (over.foldl (fun (inner : CodeScope) _ => inner.bind)
          { scope.extra with wire := [] }).depth 0 (carried.map (·.1.atCarried))
        (over.foldl (fun (inner : CodeScope) _ => inner.bind)
          { scope.extra with wire := [] }).extra).2 with
  | error _ => simp only [stepsBuilt] at built; cases built
  | ok pair =>
  obtain ⟨statements, last⟩ := pair
  simp only [stepsBuilt] at built
  cases nextBuilt : positions.mapM last.extra.position with
  | error _ => simp only [nextBuilt] at built; cases built
  | ok nextPlaces =>
  simp only [nextBuilt] at built
  cases initialBuilt : carried.mapM (fun pair => scope.position pair.2) with
  | error _ => simp only [initialBuilt] at built; cases built
  | ok initialPlaces =>
  simp only [initialBuilt] at built
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
  intro rest result next agree
  have depth := tied.depth
  -- The initial tuple.
  obtain ⟨initial, heldAt, valuesAt'⟩ := tied.found (carried.map (·.2)) initialPlaces
    (by rw [List.mapM_map]; exact initialBuilt)
  have tiedStart := tied.extra (Val.tuple initial)
  -- The sequences that the loop reads.
  obtain ⟨sequences, heldOver, valuesOver⟩ := tiedStart.found over (levels.map scope.extra.at)
    (mapM_position scope.extra over levels read)
  have readEq : valuesAt (Val.tuple initial :: values) (levels.map scope.extra.at) =
      valuesAt (Val.tuple initial :: held) (over.map (· + 1)) := by
    rw [valuesOver, valuesAt_succ, heldOver]
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [compute_tuple valuesAt', evalStatements_cons, evalStatement_loop, Local.run, heldAt]
  change _ = (pure initial >>= _) >>= next
  rw [pure_bind, bind_assoc]
  -- A round of the code is a round of the group.
  have sameRound : ∀ (done left : Nat) (state : Val I.carrier) (items : List (Val I.carrier)),
      items.length = (over.map (· + 1)).length →
      evalBody I environment (place.naturals ++ place.addresses)
          (.mk ((CodeScope.unpack (over.foldl (fun (inner : CodeScope) _ => inner.bind)
              { scope.extra with wire := [] }).depth 0 (carried.map (·.1.atCarried))
            (over.foldl (fun (inner : CodeScope) _ => inner.bind)
              { scope.extra with wire := [] }).extra).1 ++
            (statements ++
              [.compute (.tuple (Local.wires steps)) (.tuple last.wirePositions),
               .compute (Ty.tuple (carried.map (·.1))).atNext (.tuple nextPlaces),
               .compute (.tuple [(Ty.tuple (carried.map (·.1))).atNext,
                 .tuple (Local.wires steps)]) (.tuple [0, 1])])) 0)
          (done :: left :: indices) (state :: items.reverse ++ Val.tuple initial :: values) =
        orEnd (partsOf carried.length state) >>= fun current =>
          Local.runs place steps (done :: left :: indices)
              (current.reverse ++ items.reverse ++ held) >>= fun inner =>
            (fun next => Val.tuple [.tuple next, .tuple inner.2]) <$>
              orEnd (inScope (valuesAt inner.1 positions)) := by
    intro done left state items length
    rw [List.length_map] at length
    have tiedItems := (tiedStart.block.binds over items length).extra state
    have top : atLevel (state :: (items.reverse ++ Val.tuple initial :: values))
        (over.foldl (fun (inner : CodeScope) _ => inner.bind)
          { scope.extra with wire := [] }).depth =
        some state := by
      have := atLevel_top state (items.reverse ++ Val.tuple initial :: values)
      rwa [(tiedStart.block.binds over items length).depth] at this
    rw [evalBody_mk]
    refine (unpack_means environment _ (done :: left :: indices) _ state _ 0 _ _
      (items.reverse ++ held) [] tiedItems top _ 0
      (fun current => Local.runs place steps (done :: left :: indices)
          (current.reverse ++ items.reverse ++ held) >>= fun inner =>
        (fun next => Val.tuple [.tuple next, .tuple inner.2]) <$>
          orEnd (inScope (valuesAt inner.1 positions))) ?_).trans ?_
    · intro current tiedCurrent
      refine body done left _ last statements _ _
        (by show last.sites = (CodeScope.unpack _ _ _ _).2.sites; rw [unpack_sites]; rfl)
        stepsBuilt
        (by simpa [List.append_assoc] using tiedCurrent) _ 0 _ ?_
      intro later out tiedLast
      have onWire := tiedLast.onWires
      rw [List.nil_append] at onWire
      obtain ⟨following, heldNext, valuesNext⟩ :=
        (tiedLast.extra (Val.tuple out.2)).found positions nextPlaces nextBuilt
      have pair : valuesAt (Val.tuple following :: Val.tuple out.2 :: later) [0, 1] =
          some [Val.tuple following, Val.tuple out.2] := rfl
      rw [compute_tuple onWire, compute_tuple valuesNext, compute_tuple pair, evalStatements_nil,
        heldNext]
      rfl
    · rw [List.length_map, partsFrom_zero]
  rw [loopMeaning_congr (I := I) (naturals' := place.naturals)
    (values' := Val.tuple initial :: held) (initial' := 0) (over' := over.map (· + 1))
    (round' := fun done left state items =>
      orEnd (partsOf carried.length state) >>= fun current =>
        Local.runs place steps (done :: left :: indices)
            (current.reverse ++ items.reverse ++ held) >>= fun inner =>
          (fun next => Val.tuple [.tuple next, .tuple inner.2]) <$>
            orEnd (inScope (valuesAt inner.1 positions)))
    (show (Val.tuple initial :: values)[0]? = (Val.tuple initial :: held)[0]? from rfl) count
    readEq sameRound]
  refine loopMeaning_bind_congr _ _ _ _ _ _ _ _ _ fun final sequence => ?_
  -- After the loop: the last state, its parts, and the sequence of the rounds on the wire.
  have tiedLooped := (((tiedStart.extra (Val.tuple [final, sequence])).sites last.sites).extra
    final)
  have atLooped : atLevel (Val.tuple [final, sequence] :: Val.tuple initial :: values)
      (scope.depth + 1) = some (Val.tuple [final, sequence]) := by
    have := atLevel_top (Val.tuple [final, sequence]) (Val.tuple initial :: values)
    rwa [List.length_cons, depth] at this
  have atFinal : atLevel (final :: Val.tuple [final, sequence] :: Val.tuple initial :: values)
      (scope.depth + 2) = some final := by
    have := atLevel_top final (Val.tuple [final, sequence] :: Val.tuple initial :: values)
    rwa [List.length_cons, List.length_cons, depth] at this
  rw [evalStatements_cons, evalStatement_compute]
  change (pure final >>= _) = _
  rw [pure_bind]
  refine (unpack_means environment _ indices (scope.depth + 2) final _ 0 _ _ held wired tiedLooped
    atFinal _ result
    (fun finals => next (sequence :: finals.reverse ++ held, [sequence])) ?_).trans ?_
  · intro finals tiedFinals
    have below : scope.depth + 1 <
        (final :: Val.tuple [final, sequence] :: Val.tuple initial :: values).length := by
      simp only [List.length_cons, depth]; omega
    have atSequence : atLevel (finals.reverse ++
        final :: Val.tuple [final, sequence] :: Val.tuple initial :: values) (scope.depth + 1) =
        some (Val.tuple [final, sequence]) := by
      rw [atLevel_append _ _ below,
        atLevel_cons _ _ (by simp only [List.length_cons, depth]; omega)]
      exact atLooped
    refine (compute_project tiedFinals atSequence (part := 1) rfl _ _ result).trans ?_
    refine agree _ (sequence :: finals.reverse ++ held, [sequence]) ?_
    have top := atLevel_top sequence (finals.reverse ++
      final :: Val.tuple [final, sequence] :: Val.tuple initial :: values)
    rw [tiedFinals.depth] at top
    exact (tiedFinals.bind sequence).onWire top
  · change (orEnd (partsFrom 0 (carried.map (·.1.atRound bound (.literal 0))).length final) >>=
        fun finals => next (sequence :: finals.reverse ++ held, [sequence])) =
      orEnd (partsOf carried.length final >>= fun finals =>
        pure (sequence :: finals.reverse ++ held, [sequence])) >>= next
    rw [List.length_map, partsFrom_zero]
    cases partsOf carried.length final with
    | error which => exact (exit_bind which _).trans (exit_bind which next).symm
    | ok finals => rfl

end

end Demonstrandum.Source
