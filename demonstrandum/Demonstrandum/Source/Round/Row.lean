module

public import Demonstrandum.Source.Round.Paired
public import Demonstrandum.Source.Follows.Loop
import Demonstrandum.Bridge.Line.LineReader

/-!
# A row of challenges, taken apart

A row of challenges is a loop of which everyone sees that each round draws. A group may hold more
of its own: what it carries from one round to the next, and the values of steps that it takes
alone. The pairing of the two views keeps a row as one step, with the check of its loop
(`Round.Paired.row`). Here the loop is taken apart, and what the theorems on the code need of a row
is proved.

- **Its rounds** (`Round.RowRounds`, given by the check: `Round.rounds_of_row`). The count is in
  scope. The steps of a round are paired by the same relation as the steps of the description,
  under the two public naturals of the round. Where the group holds what everyone holds before the
  loop, it does at the start of each round, under what it carries, and after the loop, under what
  it carried and the sequence.
- **Its run** (`Round.runs_row`): the run of the loop of a group that only hears draws the row, by
  one induction on the pairing of the steps of a round (`Round.runs_challenges`) and one on the
  number of rounds (`Round.roundsFrom_challenges`). The loop reads no sequence, as the class asks of
  the verifiers (`Round.readsNothing`). A loop that reads one stops where the value is no sequence
  or has fewer items than the loop has rounds, and the hearing of the round stops at no row.
- **Its decision** (`Round.decides_row`): the row is one entry, and the decision asks nothing of it.
- **Its type** (`Round.type_row`): what the check gives the sequence of the loop is the type of the
  row.

A group that speaks and is given the challenges of a row, with nothing else in a round, has the loop
that everyone sees, and each challenge is of a type that the check grounds (`Round.rounds_of_given`,
from the steps of one round, `Round.round_of_row`). Its run is what a speaker passes, so it is not
here (`Round.row_awaited`, in `Demonstrandum.Source.Round.Says`).
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- **The loop of a row of challenges in the view of a group, taken apart**, where the group reads
no sequence in it. The loop of the group has `count` rounds, starts from the values `own`, and each
round has the steps `round` and yields the values at `yields`. Of a round everyone sees the steps
`body`. The group and no role stand at `names` and `everyone` before the loop, and at `middle` and
`between` after it. -/
structure RowRounds (d : Description) (has : Nat → Bool) (indices : Nat)
    (names everyone middle between : GroupLevels) (count : Size) (own : List (Ty × Nat))
    (round body : List Local) (yields : List Nat) : Prop where
  /-- The count is in scope. -/
  sized : d.place.sizes indices count = true
  /-- The group holds what it carries into the first round. -/
  starts : ∀ position ∈ own.map (·.2), ∃ joint, names.position joint = .ok position
  /-- A round yields as many values as the group carries into it. -/
  width : yields.length = own.length
  /-- The steps of a round are paired, the group holds what the round yields, and where it holds
  what everyone holds before the loop, it does at the start of a round, under what it carries. -/
  rounds : ∃ (inner last : List Bound) (start startShown finish finishShown : GroupLevels),
    Paired d has (indices + 2) inner start startShown round body last finish finishShown ∧
    (∀ position ∈ yields, ∃ joint, finish.position joint = .ok position) ∧
    ∀ {α : Type} {held shown : List α}, Aligned names held everyone shown →
      ∀ current : List α, current.length = own.length →
        Aligned start (current.reverse ++ held) startShown shown
  /-- Where the group holds what everyone holds before the loop, it does after it, under what it
  carried and the sequence. -/
  after : ∀ {α : Type} {held shown : List α}, Aligned names held everyone shown →
    ∀ (sequence : α) (finals : List α), finals.length = own.length →
      Aligned middle (sequence :: (finals.reverse ++ held)) between (sequence :: shown)

end

public section

/-- **The loop of a row of challenges, taken apart from its check**, in the view of a group whose
loop reads no sequence and has steps that the pairing takes: it has as many rounds as everyone
sees, and its parts are as `Round.RowRounds` says. -/
theorem rounds_of_row {d : Description} {has : Nat → Bool} {indices : Nat} {step : Step}
    {context : List Bound} {node : LayoutNode} {names everyone middle between : GroupLevels}
    {count bound : Size} {own : List (Ty × Nat)} {round body : List Local} {yields : List Nat}
    (typed : Joint.checkStep d .everyone indices step context = .ok node)
    (viewed : node.view has names = .ok ([.loop bound own [] (.mk round yields)], middle))
    (shownAs : node.view ([] : List Nat).contains everyone =
      .ok ([.loop count [] [] (.mk body [])], between))
    (row : isRow (.loop count [] [] (.mk body [])) = true)
    (taken : round.all isTaken = true) :
    bound = count ∧
      RowRounds d has indices names everyone middle between count own round body yields := by
  obtain ⟨binds, wire, blocks, rfl⟩ := checkStep_step typed
  obtain ⟨size, carried, over, ⟨joint, positions⟩, rfl⟩ :=
    (nodeView_origin has step binds wire blocks names _ middle viewed _ (.head _)).2.2.2 _ _ _ _
      rfl
  obtain ⟨stands, bare⟩ := loopView_bare shownAs
  simp only [Joint.checkStep] at typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  obtain ⟨inner, entered, typed⟩ := Check.of_bind typed
  obtain ⟨⟨nodes, last⟩, stepsTyped, typed⟩ := Check.of_bind typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  cases typed
  simp only [LayoutNode.view] at viewed shownAs
  obtain ⟨initial, initialAt, viewed⟩ := Check.of_bind viewed
  obtain ⟨read, readAt, viewed⟩ := Check.of_bind viewed
  obtain ⟨block, blockViewed, viewed⟩ := Check.of_bind viewed
  have same := Except.ok.inj viewed
  simp only [Prod.mk.injEq, List.cons.injEq, Local.loop.injEq, and_true] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := same
  obtain ⟨initialT, initialTAt, shownAs⟩ := Check.of_bind shownAs
  obtain ⟨readT, readTAt, shownAs⟩ := Check.of_bind shownAs
  obtain ⟨blockT, blockShown, shownAs⟩ := Check.of_bind shownAs
  have same := Except.ok.inj shownAs
  simp only [Prod.mk.injEq, List.cons.injEq, Local.loop.injEq, and_true] at same
  obtain ⟨⟨rfl, -, rfl, rfl⟩, rfl⟩ := same
  have sizedHere : d.place.sizes indices size = true := by
    unfold Joint.enterLoop at entered
    obtain ⟨_, sized, _⟩ := Check.of_bind entered
    exact demand_ok sized
  have silent {found : GroupLevels}
      (none : (over.filter found.holds).mapM found.position = .ok []) :
      ∀ joint ∈ over, found.holds joint = false := by
    intro joint member
    have empty := List.eq_nil_of_length_eq_zero (List.mapM_eq_ok_iff_forall₂.mp none).length_eq
    simpa using List.filter_eq_nil_iff.mp empty joint member
  rw [LayoutBlock.view] at blockViewed blockShown
  obtain ⟨⟨steps, finish⟩, stepsViewed, blockViewed⟩ := Check.of_bind blockViewed
  obtain ⟨results, marked, final⟩ := Check.of_bind blockViewed
  cases final
  obtain ⟨⟨stepsT, finishShown⟩, stepsShown, blockShown⟩ := Check.of_bind blockShown
  obtain ⟨resultsT, -, final⟩ := Check.of_bind blockShown
  cases final
  obtain ⟨counted, each⟩ := marked_ok _ _ marked
  have carries : ((carried.map (·.holders.heldBy has)).filter id).length =
      (carried.filter (·.holders.heldBy has)).length := by
    rw [List.filter_map, List.length_map]
    rfl
  have initials := List.mapM_eq_ok_iff_forall₂.mp initialAt
  have width : ((List.map (·.type) (carried.filter (·.holders.heldBy has))).zip initial).length =
      (carried.filter (·.holders.heldBy has)).length := by
    rw [List.length_zip, List.length_map, ← initials.length_eq, Nat.min_self]
  have inClass : body.all isStep = true := List.all_eq_true.mpr fun step member =>
    isStep_of_isChallenge (List.all_eq_true.mp (challenges_of_row row) step member)
  refine ⟨rfl, sizedHere, fun position member => ?_, (counted.trans carries).trans width.symm,
    ⟨inner, last, _, _, finish, finishShown, paired_of_checked d has (indices + 2) joint inner
      nodes last stepsTyped _ _ _ _ _ _ stepsViewed stepsShown taken inClass, each,
      fun aligned current long => ?_⟩, fun aligned sequence finals long => ?_⟩
  · rw [List.map_snd_zip (by rw [List.length_map, ← initials.length_eq])] at member
    obtain ⟨_, place⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨value, -, found⟩ := forall₂_getElem? initials.flip place
    exact ⟨_, found⟩
  · refine Aligned.keepInOrder _ _ carried (aligned.keepInOrder _ _ over [] ?_ (silent readTAt))
      current (long.trans width) bare
    rw [List.filter_eq_nil_iff.mpr fun joint member => by simp [silent readAt joint member]]
    rfl
  · refine (aligned.keepEach has _ finals.reverse ?_ fun bound member => ?_).push sequence
    · rw [List.length_reverse, List.filter_reverse, List.length_reverse, List.filter_map,
        List.length_map]
      exact long.trans width
    · obtain ⟨value, inside, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
      exact bare value inside

/-- **The loop of a row in the view of a group that only hears**, taken apart, where it reads no
sequence: the group only hears in its rounds too. -/
theorem rounds_of_passive {protocols : List DescriptionSignature} {d : Description}
    {has : Nat → Bool} {indices : Nat} {step : Step} {context : List Bound} {node : LayoutNode}
    {names everyone middle between : GroupLevels} {loop : Local} {count : Size}
    {body : List Local} (typed : Joint.checkStep d .everyone indices step context = .ok node)
    (viewed : node.view has names = .ok ([loop], middle))
    (shownAs : node.view ([] : List Nat).contains everyone =
      .ok ([.loop count [] [] (.mk body [])], between))
    (row : isRow (.loop count [] [] (.mk body [])) = true)
    (passive : Local.allPassive protocols [loop] = .ok ()) (reads : readsNothing loop = true) :
    ∃ own round yields, loop = .loop count own [] (.mk round yields) ∧
      Local.allPassive protocols round = .ok () ∧
      RowRounds d has indices names everyone middle between count own round body yields := by
  obtain ⟨binds, wire, blocks, rfl⟩ := checkStep_step typed
  obtain ⟨_, _, _, _, rfl⟩ := (nodeView_origin _ step binds wire blocks everyone _ between shownAs
    _ (.head _)).2.2.2 _ _ _ _ rfl
  obtain ⟨bound, own, read, ⟨round, yields⟩, same⟩ := loopView_single viewed
  cases same
  obtain rfl : read = [] := List.isEmpty_iff.mp reads
  have hears : Local.allPassive protocols round = .ok () := by
    simp only [Local.allPassive, Local.passive] at passive
    obtain ⟨⟨⟩, here, -⟩ := Check.of_bind passive
    exact here
  obtain ⟨rfl, apart⟩ := rounds_of_row typed viewed shownAs row (taken_of_passive hears)
  exact ⟨own, round, yields, rfl, hears, apart⟩

/-- **The steps of a round of a row in the view of a group that is given its challenges and does
nothing else** are the steps that everyone sees, and each is of a type that the check of the
description grounds. -/
theorem round_of_row {d : Description} {has : Nat → Bool} {indices : Nat}
    {context last : List Bound} {names everyone after later : GroupLevels}
    {mine theirs : List Local}
    (paired : Paired d has indices context names everyone mine theirs last after later) :
    mine.all isChallenge = true → theirs.all isChallenge = true →
      mine = theirs ∧ ∀ type, .given type ∈ mine →
        TypeGrounded d.place indices Core.coin.statics type := by
  induction paired with
  | done => exact fun _ _ => ⟨rfl, fun _ member => nomatch member⟩
  | hidden _ _ _ _ ih => exact ih
  | given type grounded _ ih =>
    intro given shown
    obtain ⟨same, each⟩ := ih given shown
    refine ⟨congrArg _ same, fun other member => ?_⟩
    rcases List.mem_cons.mp member with here | later
    · cases here
      exact grounded
    · exact each other later
  | _ => exact fun given shown => by simp [isChallenge] at given shown

/-- **The loop of a row that is one in the view of a group too**, taken apart: it is the loop that
everyone sees, and its challenges are of types that the check of the description grounds. The group
is given them and does nothing else in a round, so it carries nothing. -/
theorem rounds_of_given {d : Description} {has : Nat → Bool} {indices : Nat} {step : Step}
    {context : List Bound} {node : LayoutNode} {names everyone middle between : GroupLevels}
    {loop : Local} {count : Size} {body : List Local}
    (typed : Joint.checkStep d .everyone indices step context = .ok node)
    (viewed : node.view has names = .ok ([loop], middle))
    (shownAs : node.view ([] : List Nat).contains everyone =
      .ok ([.loop count [] [] (.mk body [])], between))
    (row : isRow (.loop count [] [] (.mk body [])) = true)
    (given : ∀ bound own read inner, loop = .loop bound own read inner → isRow loop = true) :
    loop = .loop count [] [] (.mk body []) ∧
      (∀ type, .given type ∈ body →
        TypeGrounded d.place (indices + 2) Core.coin.statics type) ∧
      RowRounds d has indices names everyone middle between count [] body body [] := by
  obtain ⟨binds, wire, blocks, rfl⟩ := checkStep_step typed
  obtain ⟨_, _, _, _, rfl⟩ := (nodeView_origin _ step binds wire blocks everyone _ between shownAs
    _ (.head _)).2.2.2 _ _ _ _ rfl
  obtain ⟨bound, own, read, inner, same⟩ := loopView_single viewed
  cases same
  have mine := given _ _ _ _ rfl
  obtain ⟨_, _, _, same, -⟩ := eq_row mine
  cases same
  have challenges := challenges_of_row mine
  obtain ⟨rfl, apart⟩ := rounds_of_row typed viewed shownAs row
    (List.all_eq_true.mpr fun step member => by
      have here := List.all_eq_true.mp challenges step member
      cases step with
      | given => rfl
      | _ => cases here)
  obtain ⟨_, _, _, _, _, _, paired, _⟩ := apart.rounds
  obtain ⟨rfl, grounded⟩ := round_of_row paired challenges (challenges_of_row row)
  exact ⟨rfl, grounded, apart⟩

/-! ## The run of a step that performs an operation -/

section Runs

variable {v : Vocabulary} {I : Interpretation v} {Message : Type} {place : LocalPlace I}
  {bench : Bench I}

/-- The run of steps after a step that performs an operation of no argument and puts its value on
the wire. -/
theorem runs_operation (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals) {step : Local} {key : OperationKey}
    {statics : StaticArgs} (rest : List Local) (indices : List Nat) (held : List (Val I.carrier))
    (run : step.run place indices held = (fun value => (value :: held, [value])) <$>
      place.operation indices held key statics []) :
    Local.runs place (step :: rest) indices held =
      evalOperation I bench.environment bench.naturals indices held key statics [] >>= fun value =>
        (fun others : Held I => (others.1, value :: others.2)) <$>
          Local.runs place rest indices (value :: held) := by
  rw [← environment, ← naturals]
  show step.run place indices held >>= _ = _
  rw [run, bind_map_left]
  rfl

/-! ## The run of the rounds -/

/-- **The run of the steps of a round of a row draws its challenges**, over paired steps of a
group that only hears, at the public naturals of the round. It puts the challenges on the wire,
and where it ends the group stands as the projection says. -/
theorem runs_challenges {d : Description} {verifiers : Nat → Bool}
    {protocols : List DescriptionSignature} {scale : Scale}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals)
    (scaled : scale = ⟨bench.naturals, bench.environment.families⟩)
    {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    (read : Reader I Message) (indices : List Nat) {context last : List Bound}
    {names everyone after later : GroupLevels} {mine theirs : List Local}
    (paired : Paired d verifiers indices.length context names everyone mine theirs last after
      later) :
    theirs.all isChallenge = true → Local.allPassive protocols mine = .ok () →
    ∀ held shown : List (Val I.carrier), Aligned names held everyone shown →
    Hearing.InStep (fun (ended : Held I) values =>
        ended.2 = encodeAll I.carrier _ values ∧ ∃ final, Aligned after ended.1 later final)
      (hearingOfBy I read (Local.runs place mine indices held))
      (challenges I (challengeTypes scale indices theirs)) := by
  subst scaled
  induction paired with
  | done => exact fun _ _ held shown aligned => .done ⟨rfl, shown, aligned⟩
  | hidden binds unheld unseen _ ih =>
    exact fun given passive held shown aligned =>
      ih given passive held shown (aligned.skipAll _ binds unheld unseen)
  | @drawn context last names everyone after later mine theirs type grounded _ ih =>
    intro given passive held shown aligned
    obtain ⟨admitted, node⟩ :=
      nodeAt_of_grounded fits indices (declaration := Core.coin) rfl rfl rfl grounded
    obtain ⟨coin, draws⟩ := hearingAtBy_coin read (coreNode (I := I) Core.coin rfl
      (type.eval bench.naturals bench.environment.families indices) admitted)
      (fun reply => hearingOfBy I read ((fun value =>
        (fun others : Held I => (others.1, value :: others.2)) <$>
          Local.runs place mine indices (value :: held)) (encode I.carrier _ reply))) rfl
    rw [runs_operation environment naturals mine indices held rfl, hearing_node, node]
    dsimp only
    rw [draws, challengeTypes, Round.challenges, challenge_bind
      (type := (⟨bench.naturals, bench.environment.families⟩ : Scale).type indices type) coin]
    refine .coin _ fun value => ?_
    rw [hearingOfBy_map]
    refine (ih given (allPassive_append [_] passive).2 (encode I.carrier _ value :: held)
      (encode I.carrier _ value :: shown) (aligned.push _)).map fun ended values kept => ?_
    exact ⟨congrArg (encode I.carrier _ value :: ·) kept.1, kept.2⟩
  | given =>
    intro _ passive
    have here := (allPassive_append [_] passive).1
    simp only [Local.allPassive, Local.passive] at here
    cases here
  | kept =>
    intro _ passive
    have here := (allPassive_append [_] passive).1
    simp only [Local.allPassive, Local.passive] at here
    cases here
  | performed =>
    intro _ passive
    have here := (allPassive_append [_] passive).1
    simp only [Local.allPassive, Local.passive] at here
    cases here
  | _ => exact fun given => nomatch given

/-- **Rounds that each draw the challenges of their types draw a row**, and give its items. What
holds of the state of a round holds of that of the next. -/
theorem roundsFrom_challenges {State : Type} (holds : State → Prop)
    (body : Nat → State → Hearing Message (CoinTypeOf v) (CoinOf I) (State × Val I.carrier)) :
    (count first : Nat) → (types : Fin count → List GroundTy) →
    (∀ (round : Fin count) state, holds state →
      Hearing.InStep (fun out values => holds out.1 ∧ out.2 = .tuple (encodeAll I.carrier _ values))
        (body (first + round) state) (challenges I (types round))) →
    ∀ state, holds state →
    Hearing.InStep (fun out row => holds out.1 ∧
        out.2 = List.ofFn fun round => .tuple (encodeAll I.carrier (types round) (row round)))
      (roundsFrom body count first state) (challengeRow I count types)
  | 0, _, _, _, _, start => .done ⟨start, rfl⟩
  | count + 1, first, types, each, state, start => by
    refine (each 0 state start).bind fun out values ends => ?_
    have later : ∀ (round : Fin count) state, holds state → Hearing.InStep
        (fun out values => holds out.1 ∧ out.2 = .tuple (encodeAll I.carrier _ values))
        (body (first + 1 + round) state) (challenges I (types round.succ)) := by
      intro round state start
      have here := each round.succ state start
      rwa [show first + (round.succ : Fin (count + 1)).val = first + 1 + round.val by
        rw [Fin.val_succ]; omega] at here
    rw [show ((fun rest : State × List (Val I.carrier) => (rest.1, out.2 :: rest.2)) <$>
        roundsFrom body count (first + 1) out.1) =
      (roundsFrom body count (first + 1) out.1).map fun rest => (rest.1, out.2 :: rest.2) from
        (Hearing.map_eq_bind _ _).symm]
    refine (roundsFrom_challenges holds body count (first + 1) (fun round => types round.succ)
      later out.1 ends.1).map fun rest row kept => ⟨kept.1, ?_⟩
    rw [List.ofFn_succ]
    exact congrArg₂ List.cons ends.2 kept.2

/-- **The run of a row of challenges draws the row**, where the group only hears: the run of its
loop, from values that hold what everyone holds. It puts the row on the wire as one entry, and
after it the group holds what everyone holds with the row. -/
theorem runs_row {d : Description} {verifiers : Nat → Bool}
    {protocols : List DescriptionSignature} {scale : Scale}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals)
    (scaled : scale = ⟨bench.naturals, bench.environment.families⟩)
    {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    (read : Reader I Message) {names everyone middle between : GroupLevels} {count : Size}
    {own : List (Ty × Nat)} {round body : List Local} {yields : List Nat}
    (apart : RowRounds d verifiers 0 names everyone middle between count own round body yields)
    (given : body.all isChallenge = true) (passive : Local.allPassive protocols round = .ok ())
    {held shown : List (Val I.carrier)} (aligned : Aligned names held everyone shown) :
    Hearing.InStep (fun (ended : Held I) row =>
        ended.2 = [encode I.carrier (rowType _ _) row] ∧
        Aligned middle ended.1 between (encode I.carrier (rowType _ _) row :: shown))
      (hearingOfBy I read (Local.run place (.loop count own [] (.mk round yields)) [] held))
      (challengeRow I (scale.size count) (rowTypes scale count body)) := by
  obtain ⟨inner, last, start, startShown, finish, finishShown, paired, yielded, starts⟩ :=
    apart.rounds
  have sizedHere : sized place.naturals [] count = .ok (scale.size count) := by
    rw [naturals, scaled]
    refine sized_of_wellScoped _ _ _ ?_
    rw [fits.naturals]
    exact Place.wellScoped_of_sizes apart.sized
  obtain ⟨initial, found⟩ := valuesAt_inside (values := held) (own.map (·.2))
    fun position member => by
      obtain ⟨_, there⟩ := apart.starts position member
      exact aligned.found there
  have wide : initial.length = own.length := by rw [valuesAt_length _ _ _ found, List.length_map]
  rw [Local.run_loop place count own [] round yields [] held initial [] _ (fun _ => []) sizedHere
    found rfl (fun _ _ => rfl), hearingOfBy_bind,
    roundsFrom_map (fun {_} => hearingOfBy I read) (fun _ => rfl)
      (fun x f => hearingOfBy_bind read x f), ← Hearing.bind_done (challengeRow _ _ _)]
  refine (roundsFrom_challenges (fun state : Val I.carrier => ∃ current : List (Val I.carrier),
    state = .tuple current ∧ current.length = own.length) _ _ 0 _ ?_ (.tuple initial)
      ⟨initial, rfl, wide⟩).bind ?_
  · rintro at_ _ ⟨current, rfl, long⟩
    rw [← long, groupRound_hearing, List.reverse_nil, List.append_nil, Nat.zero_add,
      ← Hearing.bind_done (challenges _ _)]
    refine (runs_challenges environment naturals scaled fits read
      [at_.val, scale.size count - at_.val - 1] paired given passive _ _
      (starts aligned current long)).bind fun ended values ends => ?_
    obtain ⟨wire, final, alignedFinal⟩ := ends
    obtain ⟨next, nextFound⟩ := valuesAt_inside (values := ended.1) yields
      fun position member => by
        obtain ⟨_, there⟩ := yielded position member
        exact alignedFinal.found there
    rw [nextFound]
    refine .done ⟨⟨next, rfl, ?_⟩, by rw [wire]; rfl⟩
    rw [valuesAt_length _ _ _ nextFound, apart.width, long]
  · rintro ⟨state, items⟩ row ⟨⟨finals, rfl, long⟩, rfl⟩
    rw [← long, partsOf_all]
    refine .done ?_
    rw [encode_row]
    exact ⟨rfl, apart.after aligned _ finals long⟩

/-! ## The decision of a row, and its type -/

/-- **The type of a row of challenges**, at a scale: the type that the check gives the sequence of
its loop is the type of the row. -/
theorem type_row (scale : Scale) (count : Size) {body : List Local}
    (given : body.all isChallenge = true) :
    scale.type [] (.sequence (.tuple (Local.wires body)) count) =
      rowType (scale.size count) (rowTypes scale count body) := by
  have each (indices : List Nat) : (steps : List Local) → steps.all isChallenge = true →
      Ty.evalAll scale.naturals scale.families indices (Local.wires steps) =
        challengeTypes scale indices steps := by
    intro steps
    induction steps with
    | nil => exact fun _ => rfl
    | cons step rest ih =>
      intro given
      rw [List.all_cons, Bool.and_eq_true] at given
      cases step with
      | given type =>
        exact congrArg (type.eval scale.naturals scale.families indices :: ·) (ih given.2)
      | _ => exact nomatch given.1
  exact congrArg (GroundTy.sequence _)
    (funext fun round => congrArg GroundTy.tuple (each _ body given))

/-- The decision of the steps of a round of a row takes an entry for each challenge. -/
theorem decidesAll_challenges (bench : Bench I) (indices : List Nat) : (steps : List Local) →
    steps.all isChallenge = true → ∀ before entries held : List (Val I.carrier),
    entries.length = steps.length →
    Local.decidesAll bench steps indices (.tuple (before ++ entries)) before.length held =
      pure ((before ++ entries).length, entries.reverse ++ held)
  | [], _, before, entries, held, counted => by
    obtain rfl := List.eq_nil_of_length_eq_zero counted
    simp [Local.decidesAll]
  | step :: rest, given, before, entries, held, counted => by
    rw [List.all_cons, Bool.and_eq_true] at given
    cases step with
    | given type =>
      cases entries with
      | nil => cases counted
      | cons value entries =>
        have later := decidesAll_challenges bench indices rest given.2 (before ++ [value]) entries
          (value :: held) (Nat.succ.inj counted)
        have entry : entryAt (I := I) (.tuple (before ++ value :: entries)) before.length =
            pure value := by
          simpa using entryAt_slice (I := I) before entries value
        simp only [Local.decidesAll, Local.decides, entry, map_pure, pure_bind]
        simpa using later
    | _ => exact nomatch given.1

/-- **The decision takes a row of challenges as one entry**, and holds it. It asks nothing. -/
theorem decides_row (known : Known I) {scale : Scale} {count : Size} {body : List Local}
    (counted : sized bench.naturals [] count = .ok (scale.size count))
    (given : body.all isChallenge = true) (before after held : List (Val I.carrier))
    (row : (round : Fin (scale.size count)) → ElAll I.carrier (rowTypes scale count body round)) :
    judgedBy I known (Local.decides bench (.loop count [] [] (.mk body [])) []
        (.tuple (before ++ [encode I.carrier (rowType _ _) row] ++ after)) before.length held) =
      pure (before.length + 1, encode I.carrier (rowType _ _) row :: held) := by
  have rounds : ∀ left first, first + left = scale.size count → ∃ units : List Unit,
      roundsFrom (fun round state => judgedBy I known (readerRound bench body [] [] held
          (scale.size count) (encode I.carrier (rowType _ _) row) round state)) left first [] =
        pure ([], units) := by
    intro left
    induction left with
    | zero => exact fun _ _ => ⟨[], rfl⟩
    | succ left ih =>
      intro first total
      obtain ⟨units, later⟩ := ih (first + 1) (by omega)
      have below : first < scale.size count := by omega
      have item : itemsAt ([] ++ [encode I.carrier (rowType _ _) row]) first =
          some [.tuple (encodeAll I.carrier _ (row ⟨first, below⟩))] := by
        rw [encode_row]
        simp [itemsAt, below]
      have taken := decidesAll_challenges bench [first, scale.size count - first - 1] body given []
        (encodeAll I.carrier _ (row ⟨first, below⟩)) held (by
          rw [(readsAll_encodeAll I _ _).length_eq]
          exact challengeTypes_length given)
      have here : readerRound bench body [] [] held (scale.size count)
          (encode I.carrier (rowType _ _) row) first [] = pure ([], ()) := by
        unfold readerRound
        rw [item]
        show Local.decidesAll bench body [first, scale.size count - first - 1]
          (.tuple ([] ++ encodeAll I.carrier _ (row ⟨first, below⟩)))
            ([] : List (Val I.carrier)).length held >>= _ = _
        rw [taken, pure_bind]
        rfl
      exact ⟨() :: units, by
        simp only [roundsFrom, here, judgedBy_pure, pure_bind, later, map_pure]⟩
  obtain ⟨units, done⟩ := rounds _ 0 (Nat.zero_add _)
  rw [Local.decides_loop known bench count [] body [] [] before after _ held [] _ counted rfl, done,
    pure_bind]
  rfl

end Runs

end

end Demonstrandum.Source.Round
