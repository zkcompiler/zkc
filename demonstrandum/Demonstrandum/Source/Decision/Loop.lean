module

public import Demonstrandum.Source.Decision.Code

/-!
# A loop in the decision's code

A loop in the decision's code reads the sequence of the transcripts of its rounds, packs the
initial values into a tuple, and runs the interpreter's loop over the sequences that the loop
reads and that sequence: a round takes the carried values off the tuple, decides the steps of
the body on the round's transcript, and packs the next values. After the loop it takes the last
values off the tuple. It decides as the fold's loop, where the code of the steps of the body
decides as the fold's steps and the body yields as many values as the loop carries.

The code passes the carried values on as a tuple and the fold as a list, so the rounds of the
two are compared over related states (`roundsFrom_related`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}
  {environment : Environment I} {indices : List Nat}

/-! ## Lists -/

/-- The values at positions and then at more positions. -/
theorem valuesAt_append {α : Type} {values : List α} {others : List α}
    {more : List Nat} (later : valuesAt values more = some others) :
    (first : List Nat) → (found : List α) → valuesAt values first = some found →
    valuesAt values (first ++ more) = some (found ++ others)
  | [], found, here => by
    cases here
    exact later
  | position :: rest, found, here => by
    rw [valuesAt] at here
    split at here
    · rename_i value tail at_ inner
      cases here
      rw [List.cons_append, valuesAt, at_, valuesAt_append later rest tail inner]
      rfl
    · cases here

/-- A list that is not empty, the last first: its last item and then the others. -/
theorem reverse_getLastD {α : Type} (otherwise : α) (items : List α) (some : items ≠ []) :
    items.reverse = items.getLastD otherwise :: items.dropLast.reverse := by
  rcases List.eq_nil_or_concat items with empty | ⟨front, last, rfl⟩
  · exact absurd empty some
  · simp

/-- A value at a level stays there under more values. -/
theorem atLevel_more {values : List (Val I.carrier)} {level : Nat} {value : Val I.carrier}
    (front : List (Val I.carrier)) (found : atLevel values level = some value) :
    atLevel (front ++ values) level = some value :=
  (atLevel_append front values (atLevel_some found)).trans found

/-! ## The interpreter's loop and the fold's -/

/-- One round of the interpreter's loop over sequences: the round at the items of the
sequences, giving the next carried value and an item. -/
def loopRound (read : List (Val I.carrier)) (count : Nat)
    (round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier))
    (index : Nat) (carried : Val I.carrier) : Process I (Val I.carrier × Val I.carrier) :=
  match itemsAt read index with
  | some items =>
    round index (count - index - 1) carried items >>= fun
      | .tuple [next, item] => pure (next, item)
      | _ => exit .fault
  | none => exit .fault

/-- The interpreter's loop at an initial value, a count and sequences in scope: the rounds. -/
theorem loopMeaning_rounds {naturals indices : List Nat} {values : List (Val I.carrier)}
    {bound : Size} {initial : Nat} {over : List Nat}
    {round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)}
    {first : Val I.carrier} {count : Nat} {read : List (Val I.carrier)}
    (start : values[initial]? = some first) (counted : sized naturals indices bound = .ok count)
    (found : valuesAt values over = some read) :
    loopMeaning naturals indices values bound initial over round =
      (fun result => Val.tuple [result.1, .sequence (Array.ofFn result.2)]) <$>
        rounds count (ι := fun _ => Val I.carrier)
          (fun index carried => loopRound read count round index.val carried) first := by
  dsimp only [loopMeaning, loopRounds]
  simp only [start, counted, found, inScope, bind, Except.bind, pure, Except.pure]
  rfl

/-- The interpreter's loop at a bound with no value ends. -/
theorem loopMeaning_error {naturals indices : List Nat} {values : List (Val I.carrier)}
    {bound : Size} {initial : Nat} {over : List Nat}
    {round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)}
    {first : Val I.carrier} {which : Ending}
    (start : values[initial]? = some first)
    (counted : sized naturals indices bound = .error which) :
    loopMeaning naturals indices values bound initial over round = exit which := by
  dsimp only [loopMeaning, loopRounds]
  simp only [start, counted, inScope, bind, Except.bind]

/-- One round of the fold's loop: the body's steps on the round's transcript, the last of the
items at the round, at the carried values and the other items, and then the next carried
values. -/
def foldRound (bench : Bench I) (steps : List Local) (positions : List Nat)
    (indices : List Nat) (count : Nat) (read held : List (Val I.carrier)) (round : Nat)
    (state : List (Val I.carrier)) : Process I (List (Val I.carrier) × Unit) :=
  match itemsAt read round with
  | some items =>
    Local.decidesAll bench steps (round :: (count - round - 1) :: indices)
        (items.getLastD (.tuple [])) 0 (state.reverse ++ items.dropLast.reverse ++ held) >>=
      fun after => (fun next => (next, ())) <$> at? after.2 positions
  | none => exit .fault

/-- The fold's loop reads the sequence of the transcripts of its rounds, the bound, the
sequences and the initial values, and decides round by round. -/
theorem decides_loop (bench : Bench I) (bound : Size) (carried : List (Ty × Nat))
    (over : List Nat) (steps : List Local) (positions : List Nat) (indices : List Nat)
    (transcript : Val I.carrier) (entry : Nat) (held : List (Val I.carrier)) :
    Local.decides bench (.loop bound carried over (.mk steps positions)) indices transcript entry
        held =
      entryAt transcript entry >>= fun sequence =>
      orEnd (sized bench.naturals indices bound) >>= fun count =>
      at? held over >>= fun read =>
      at? held (carried.map (·.2)) >>= fun initial =>
      rounds (m := Process I) count (ι := fun _ => Unit) (fun round state =>
          foldRound bench steps positions indices count (read ++ [sequence]) held round.val
            state) initial >>= fun final =>
        pure (entry + 1, sequence :: final.1.reverse ++ held) := by
  simp only [Local.decides]
  rfl

/-- **Rounds of the interpreter's loop over related states**: what follows the rounds of two
bodies and reads the values of their rounds as lists is one where a round of each from related
states is one whatever follows that agrees at related states. -/
theorem rounds_related {m : Type → Type} [Monad m] [LawfulMonad m] {σ τ B C β : Type}
    (related : σ → τ → Prop) (one : Nat → σ → m (σ × B)) (other : Nat → τ → m (τ × C))
    (step : ∀ (round : Nat) (state : σ) (state' : τ), related state state' →
      ∀ {β : Type} (next : σ × B → m β) (next' : τ × C → m β),
        (∀ out out', related out.1 out'.1 → next out = next' out') →
        one round state >>= next = other round state' >>= next')
    (count : Nat) (state : σ) (state' : τ) (holds : related state state')
    (next : σ × List B → m β) (next' : τ × List C → m β)
    (agree : ∀ out out', related out.1 out'.1 → next out = next' out') :
    (rounds count (ι := fun _ => B) (fun round state => one round.val state) state >>=
        fun result => next (result.1, List.ofFn result.2)) =
      rounds count (ι := fun _ => C) (fun round state => other round.val state) state' >>=
        fun result => next' (result.1, List.ofFn result.2) := by
  rw [rounds_bind, rounds_bind]
  exact roundsFrom_related related one other step count 0 state state' holds next next' agree

/-! ## A loop -/

/-- **The code of a loop decides as the fold's loop**, where the code of the steps of its body
decides as the fold's steps on the transcript of a round, and the body yields as many values as
the loop carries. -/
theorem loop_decided {bench : Bench I} {transcript : Val I.carrier} {bound : Size}
    {carried : List (Ty × Nat)} {over : List Nat} {steps : List Local} {positions : List Nat}
    {scope after : CodeScope} {code : List Statement} {values held : List (Val I.carrier)}
    (base : Nat)
    (built : Local.decision base (.loop bound carried over (.mk steps positions)) scope =
      .ok (code, after))
    (reading : Reading scope values held transcript)
    (counted : positions.length = carried.length)
    (body : ∀ (done left : Nat) (inner last : CodeScope) (statements : List Statement)
      (stack group : List (Val I.carrier)) (given : Val I.carrier), last.sites = after.sites →
      Local.decisions base steps inner = .ok (statements, last) →
      Reading inner stack group given →
      Decided environment bench.naturals (done :: left :: indices) given statements
        (Local.decidesAll bench steps (done :: left :: indices) given inner.entry group) last
        stack) :
    Decided environment bench.naturals indices transcript code
      (Local.decides bench (.loop bound carried over (.mk steps positions)) indices transcript
        scope.entry held) after values := by
  simp only [Local.decision, bind, Except.bind, pure, Except.pure] at built
  cases read : over.mapM scope.extra.taken.level with
  | error _ => simp only [read] at built; cases built
  | ok levels =>
  simp only [read] at built
  cases stepsBuilt : Local.decisions base steps
      { (CodeScope.unpack ((over.foldl (fun (inner : CodeScope) _ => inner.bind)
            scope.extra.taken.extra).depth + 1) 0 (carried.map (·.1.atCarried))
          (over.foldl (fun (inner : CodeScope) _ => inner.bind)
            scope.extra.taken.extra).extra.extra).2 with
        source := (over.foldl (fun (inner : CodeScope) _ => inner.bind)
          scope.extra.taken.extra).depth, entry := 0 } with
  | error _ => simp only [stepsBuilt] at built; cases built
  | ok pair =>
  obtain ⟨statements, last⟩ := pair
  simp only [stepsBuilt] at built
  cases nextBuilt : positions.mapM last.position with
  | error _ => simp only [nextBuilt] at built; cases built
  | ok nextPlaces =>
  simp only [nextBuilt] at built
  cases initialBuilt : carried.mapM (fun pair => scope.extra.taken.position pair.2) with
  | error _ => simp only [initialBuilt] at built; cases built
  | ok initialPlaces =>
  simp only [initialBuilt] at built
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
  intro rest result next agree
  have depth := reading.tied.depth
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  -- The sequence of the transcripts of the rounds.
  rw [evalStatements_cons, decidingOf_bind, CodeScope.read, evalStatement_compute,
    decides_entry environment bench.naturals indices values _ _ transcript reading.position,
    decides_loop, decidingOf_bind, bind_assoc]
  refine congrArg _ (funext fun sequence => ?_)
  have taken : Tied scope.extra.taken (sequence :: values) held [] :=
    (reading.extra sequence).tied.same rfl rfl rfl
  have top : atLevel (sequence :: values) scope.depth = some sequence := by
    rw [← depth]
    exact atLevel_top sequence values
  -- The initial values.
  obtain ⟨initial, heldAt, valuesAt'⟩ := taken.found (carried.map (·.2)) initialPlaces
    (by rw [List.mapM_map]; exact initialBuilt)
  have initialLength : initial.length = carried.length := by
    rw [valuesAt_length _ _ _ heldAt, List.length_map]
  have started := taken.extra (Val.tuple initial)
  -- The sequences that the loop reads, and the sequence of the transcripts.
  obtain ⟨sequences, heldOver, valuesOver⟩ := started.found over
    (levels.map scope.extra.taken.extra.at) (mapM_position scope.extra.taken.extra over levels read)
  have sequenceAt : valuesAt (Val.tuple initial :: sequence :: values)
      [scope.extra.taken.extra.at scope.depth] = some [sequence] := by
    have here : (Val.tuple initial :: sequence :: values)[scope.extra.taken.extra.at scope.depth]? =
        some sequence := by
      have found := (atLevel_cons (Val.tuple initial) _ (atLevel_some top)).trans top
      rw [CodeScope.at, ← started.depth, atLevel_position (atLevel_some found), found]
    simp only [valuesAt, here]
  have readAt : valuesAt (Val.tuple initial :: sequence :: values)
      ((levels ++ [scope.depth]).map scope.extra.taken.extra.at) =
        some (sequences ++ [sequence]) := by
    rw [List.map_append]
    exact valuesAt_append sequenceAt _ _ valuesOver
  rw [compute_tuple valuesAt', evalStatements_cons, evalStatement_loop, decidingOf_bind]
  cases bounded : sized bench.naturals indices bound with
  | error which =>
    rw [loopMeaning_error (first := Val.tuple initial) rfl bounded, decidingOf_exit]
    change _ = decidingOf I (exit which >>= _) >>= next
    rw [exit_bind, decidingOf_exit]
    rfl
  | ok count =>
  rw [loopMeaning_rounds (first := Val.tuple initial) rfl bounded readAt, decidingOf_map_bind,
    deciding_rounds]
  change _ = decidingOf I (at? held over >>= _) >>= next
  rw [at?_found heldOver, pure_bind, at?_found heldAt, pure_bind, decidingOf_bind,
    deciding_rounds, bind_assoc]
  -- The rounds, the code's over the tuple of the values that the fold's rounds carry.
  simp only [← List.toArray_ofFn]
  refine rounds_related
    (fun (state : Val I.carrier) (state' : List (Val I.carrier)) =>
      state = .tuple state' ∧ state'.length = carried.length)
    (fun round state => decidingOf I (loopRound (sequences ++ [sequence]) count _ round state))
    (fun round state => decidingOf I (foldRound bench steps positions indices count
      (sequences ++ [sequence]) held round state))
    ?_ count _ _ ⟨rfl, initialLength⟩
    (fun out => decidingOf I (evalStatements I environment bench.naturals _ result indices
      (Val.tuple [out.1, .sequence out.2.toArray] :: Val.tuple initial :: sequence :: values)))
    (fun out => decidingOf I (pure (scope.entry + 1, sequence :: out.1.reverse ++ held)) >>= next)
    ?_
  · -- A round of the code is a round of the fold.
    rintro round _ state ⟨rfl, stateLength⟩ β following following' agreeFollowing
    cases itemsFound : itemsAt (sequences ++ [sequence]) round with
    | none =>
      simp only [loopRound, foldRound, itemsFound, decidingOf_exit]
      rfl
    | some items =>
    simp only [loopRound, foldRound, itemsFound]
    have itemsLength : items.length = over.length + 1 := by
      rw [← (List.mapM_eq_some_iff_forall₂.mp itemsFound).length_eq, List.length_append,
        valuesAt_length _ _ _ heldOver]
      rfl
    have nonempty : items ≠ [] := by
      intro empty
      rw [empty] at itemsLength
      cases itemsLength
    have frontLength : items.dropLast.length = over.length := by
      rw [List.length_dropLast, itemsLength]
      rfl
    have tiedFront := started.binds over items.dropLast frontLength
    have tiedGiven := tiedFront.extra (items.getLastD (.tuple []))
    have tiedItems := tiedGiven.extra (Val.tuple state)
    have topState : atLevel (Val.tuple state :: items.getLastD (.tuple []) ::
        (items.dropLast.reverse ++ Val.tuple initial :: sequence :: values))
        ((over.foldl (fun (inner : CodeScope) _ => inner.bind) scope.extra.taken.extra).depth + 1) =
        some (Val.tuple state) := by
      have here := atLevel_top (Val.tuple state) (items.getLastD (.tuple []) ::
        (items.dropLast.reverse ++ Val.tuple initial :: sequence :: values))
      rwa [tiedGiven.depth] at here
    have givenAt : atLevel (state.reverse ++ Val.tuple state :: items.getLastD (.tuple []) ::
        (items.dropLast.reverse ++ Val.tuple initial :: sequence :: values))
        (over.foldl (fun (inner : CodeScope) _ => inner.bind) scope.extra.taken.extra).depth =
        some (items.getLastD (.tuple [])) := by
      have here := atLevel_top (items.getLastD (.tuple []))
        (items.dropLast.reverse ++ Val.tuple initial :: sequence :: values)
      rw [tiedFront.depth] at here
      exact atLevel_more _ ((atLevel_cons _ _ (atLevel_some here)).trans here)
    have inner := Tied.unpacked ((over.foldl (fun (inner : CodeScope) _ => inner.bind)
      scope.extra.taken.extra).depth + 1) (carried.map (·.1.atCarried)) 0 state
      (by rw [List.length_map]; exact stateLength) tiedItems
    rw [reverse_getLastD (.tuple []) items nonempty, decidingOf_bind, bind_assoc, evalBody_mk]
    simp only [List.cons_append, List.append_assoc]
    rw [unpack_eval environment bench.naturals _ (carried.map (·.1.atCarried)) 0 tiedItems
      topState, List.length_map, ← stateLength, partsFrom_all,
      show (orEnd (Except.ok state) : Process I _) = pure state from rfl, pure_bind]
    rw [body round (count - round - 1) _ last statements _ _ _ ?_ stepsBuilt
      ⟨inner.same rfl rfl rfl, givenAt⟩ _ 0
      (fun out => decidingOf I (at? out.2 positions) >>= fun yielded =>
        pure (Val.tuple [.tuple yielded, .tuple []])) ?_]
    rotate_left
    · show last.sites = (CodeScope.unpack _ _ _ _).2.sites
      rw [unpack_sites]
      rfl
    · intro later group readingLast
      obtain ⟨yielded, heldNext, valuesNext⟩ :=
        readingLast.tied.found positions nextPlaces nextBuilt
      rw [compute_tuple valuesNext, compute_tuple (show valuesAt _ [] = some [] from rfl),
        compute_tuple (show valuesAt (Val.tuple [] :: Val.tuple yielded :: later) [1, 0] =
          some [Val.tuple yielded, Val.tuple []] from rfl), at?_found heldNext]
      rfl
    conv_rhs => rw [decidingOf_bind, bind_assoc]
    conv_lhs => rw [bind_assoc]
    refine congrArg _ (funext fun out => ?_)
    rw [bind_assoc, decidingOf_map_bind]
    refine deciding_at?_congr _ _ _ _ fun yielded found => ?_
    rw [pure_bind]
    change decidingOf I (pure (Val.tuple yielded, Val.tuple [])) >>= following = _
    rw [decidingOf_pure, pure_bind]
    exact agreeFollowing (Val.tuple yielded, Val.tuple []) (yielded, ())
      ⟨rfl, (valuesAt_length _ _ _ found).trans counted⟩
  · -- After the loop: the last values off the tuple.
    rintro ⟨_, units⟩ ⟨final, _⟩ ⟨rfl, finalLength⟩
    dsimp only
    have looped : Tied ({ scope.extra.taken.extra.extra with
          sites := last.sites, source := scope.source, entry := scope.extra.taken.entry } :
          CodeScope).extra
        (Val.tuple final :: Val.tuple [Val.tuple final, .sequence units.toArray] ::
          Val.tuple initial :: sequence :: values) held [] :=
      ((started.extra _).extra _).same rfl rfl rfl
    have finalAt : atLevel (Val.tuple final ::
        Val.tuple [Val.tuple final, .sequence units.toArray] :: Val.tuple initial :: sequence ::
          values) scope.extra.taken.extra.extra.depth = some (Val.tuple final) := by
      have here := atLevel_top (Val.tuple final)
        (Val.tuple [Val.tuple final, .sequence units.toArray] :: Val.tuple initial :: sequence ::
          values)
      rwa [(started.extra _).depth] at here
    rw [evalStatements_cons, evalStatement_compute]
    change decidingOf I (pure (Val.tuple final) >>= _) = _
    rw [pure_bind, unpack_eval environment bench.naturals indices _ 0 looped finalAt rest result,
      List.length_map, ← finalLength, partsFrom_all,
      show (orEnd (Except.ok final) : Process I _) = pure final from rfl, pure_bind,
      decidingOf_pure, pure_bind]
    have sequenceAt' : atLevel (final.reverse ++ Val.tuple final ::
        Val.tuple [Val.tuple final, .sequence units.toArray] :: Val.tuple initial :: sequence ::
          values) scope.depth = some sequence :=
      atLevel_more final.reverse (atLevel_more [_, _, _] top)
    have source : atLevel (final.reverse ++ Val.tuple final ::
        Val.tuple [Val.tuple final, .sequence units.toArray] :: Val.tuple initial :: sequence ::
          values)
        (CodeScope.unpack scope.extra.taken.extra.extra.depth 0
          (carried.map fun pair => pair.1.atRound bound (.literal 0))
          ({ scope.extra.taken.extra.extra with
            sites := last.sites, source := scope.source, entry := scope.extra.taken.entry } :
            CodeScope).extra).2.source = some transcript := by
      rw [(unpack_reads _ _ 0 _).1]
      exact atLevel_more _
        ((((reading.extra sequence).extra (Val.tuple initial)).extra _).extra
          (Val.tuple final)).source
    have closed := agree _ (sequence :: (final.reverse ++ held))
      ⟨(Tied.unpacked _ _ 0 final (by rw [List.length_map]; exact finalLength) looped).bindAt
        sequenceAt', source⟩
    change _ = next ((CodeScope.unpack _ _ _ _).2.entry, _) at closed
    rw [(unpack_reads _ _ 0 _).2] at closed
    exact closed

end

end Demonstrandum.Source
