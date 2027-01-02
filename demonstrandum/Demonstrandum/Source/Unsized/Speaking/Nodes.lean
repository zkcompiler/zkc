module

public import Demonstrandum.Source.Law.Inside.Linked
public import Demonstrandum.Source.Speaks
public import Demonstrandum.Source.Unsized.Callees
import Demonstrandum.Source.Law.Whole.Called

/-!
# What a group says at the nodes of a description

The other side of the rules for a hearing. A group of roles runs its view of some nodes against the
meaning of those nodes (`meaningAll`), and it is owed that the run ends where the meaning does,
that every told check on the way holds, and that the two put the same on the wire (`Talk.Speaks`).

There is one rule for each kind of node, and each says what an author owes there: that a computation
gives a value, that a check passes, an invariant of the values that a loop carries, and of a call
the same statement of the protocol that is called. Each rule goes on with the nodes after it at the
values in scope then, so a proof is read as the text is.

The values in scope are all values, with those that the group alone holds, at the positions of the
layout. What the meaning has in scope is masked: the empty tuple stands in it for a value that is
not everyone's. That the two agree on what is everyone's is `Stands`.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v}

/-! ## The values in scope of the two sides -/

/-- **The group and everyone stand at the values in scope**: each at levels as binding numbers them,
one for each value, and what the masked values have for everyone is what the values have. -/
structure Stands (names reader : GroupLevels) (joint masked : List (Val I.carrier)) : Prop where
  numbered : Numbered names.levels names.depth
  long : names.levels.length = joint.length
  shownNumbered : Numbered reader.levels reader.depth
  shownLong : reader.levels.length = joint.length
  wide : masked.length = joint.length
  shown : valuesOf reader.levels masked = valuesOf reader.levels joint

section

variable {names reader : GroupLevels} {joint masked : List (Val I.carrier)}

theorem Stands.lives (stands : Stands names reader joint masked) :
    Along names.position joint (valuesOf names.levels joint) :=
  (holds_valuesOf _ _ _ stands.numbered stands.long).along

theorem Stands.shows (stands : Stands names reader joint masked) :
    Along reader.position joint (valuesOf reader.levels joint) :=
  (holds_valuesOf _ _ _ stands.shownNumbered stands.shownLong).along

theorem Stands.seen (stands : Stands names reader joint masked) :
    Along reader.position masked (valuesOf reader.levels joint) := by
  rw [← stands.shown]
  exact (holds_valuesOf _ _ _ stands.shownNumbered
    (stands.shownLong.trans stands.wide.symm)).along

/-- What everyone has is the same in the two. -/
theorem Stands.same (stands : Stands names reader joint masked) {position shown : Nat}
    (found : reader.position position = .ok shown) : masked[position]? = joint[position]? :=
  (stands.seen position shown found).symm.trans (stands.shows position shown found)

/-- A computation of everyone means the same at the two. -/
theorem Stands.action (stands : Stands names reader joint masked) (bench : Bench I)
    (indices : List Nat) {action theirs : Action} (found : action.local reader = .ok theirs) :
    actionMeaning bench indices masked action = actionMeaning bench indices joint action :=
  (actionMeaning_local bench indices stands.seen found).symm.trans
    (actionMeaning_local bench indices stands.shows found)

/-- A told check means the same at the two. -/
theorem Stands.told (stands : Stands names reader joint masked) (environment : Environment I)
    (naturals indices : List Nat) (slot : Nat) (sizes : List Size) {arguments theirs : List Nat}
    (found : arguments.mapM reader.position = .ok theirs) :
    callMeaning environment naturals indices masked slot sizes arguments =
      callMeaning environment naturals indices joint slot sizes arguments := by
  unfold callMeaning
  rw [← valuesAt_rename stands.seen found, ← valuesAt_rename stands.shows found]

/-- One more value, of everyone. -/
theorem Stands.everyone (stands : Stands names reader joint masked) (value : Val I.carrier) :
    Stands (names.bind true) (reader.bind true) (value :: joint) (value :: masked) where
  numbered := stands.numbered.bind true
  long := (bind_length _ _).trans (congrArg (· + 1) stands.long)
  shownNumbered := stands.shownNumbered.bind true
  shownLong := (bind_length _ _).trans (congrArg (· + 1) stands.shownLong)
  wide := congrArg (· + 1) stands.wide
  shown := congrArg (value :: ·) stands.shown

/-- One more value, which is not everyone's. -/
theorem Stands.hidden (stands : Stands names reader joint masked) (held : Bool)
    (value other : Val I.carrier) :
    Stands (names.bind held) (reader.bind false) (value :: joint) (other :: masked) where
  numbered := stands.numbered.bind held
  long := (bind_length _ _).trans (congrArg (· + 1) stands.long)
  shownNumbered := stands.shownNumbered.bind false
  shownLong := (bind_length _ _).trans (congrArg (· + 1) stands.shownLong)
  wide := congrArg (· + 1) stands.wide
  shown := stands.shown

/-- As many values are held of values that are as many. -/
theorem valuesOf_lengths {α : Type} : ∀ (levels : List (Option Nat)) (first second : List α),
    first.length = second.length → (valuesOf levels first).length = (valuesOf levels second).length
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | some _ :: levels, _ :: first, _ :: second, long =>
    congrArg (· + 1) (valuesOf_lengths levels first second (Nat.succ.inj long))
  | none :: levels, _ :: first, _ :: second, long =>
    valuesOf_lengths levels first second (Nat.succ.inj long)
  | _ :: _, [], _ :: _, long => nomatch long
  | _ :: _, _ :: _, [], long => nomatch long

/-- What a group holds in a loop: of the carried values, the last first, and of those before. -/
theorem valuesOf_bound {α : Type} (names : GroupLevels) (marks : List Bool)
    {current joint : List α} (long : marks.length = current.length) :
    valuesOf (marks.foldl GroupLevels.bind names).levels (current.reverse ++ joint) =
      (valuesOf (levelsFrom names.depth marks) current).reverse ++ valuesOf names.levels joint := by
  rw [bindMarks_levels]
  exact valuesOf_reverse_append _ _ _ _ ((levelsFrom_length _ _).trans long)

/-- Values that a loop carries, of which everyone's are the same in the two. -/
theorem Stands.carried (stands : Stands names reader joint masked) (marks readerMarks : List Bool)
    {current hidden : List (Val I.carrier)} (long : marks.length = current.length)
    (readerLong : readerMarks.length = current.length) (wide : hidden.length = current.length)
    (shown : valuesOf (levelsFrom reader.depth readerMarks) hidden =
      valuesOf (levelsFrom reader.depth readerMarks) current) :
    Stands (marks.foldl GroupLevels.bind names) (readerMarks.foldl GroupLevels.bind reader)
      (current.reverse ++ joint) (hidden.reverse ++ masked) where
  numbered := bindMarks_numbered _ stands.numbered
  long := by simp [bindMarks_levels, levelsFrom_length, long, stands.long]
  shownNumbered := bindMarks_numbered _ stands.shownNumbered
  shownLong := by simp [bindMarks_levels, levelsFrom_length, readerLong, stands.shownLong]
  wide := by simp [wide, stands.wide]
  shown := by
    rw [valuesOf_bound _ _ (readerLong.trans wide.symm), valuesOf_bound _ _ readerLong, shown,
      stands.shown]

/-- **What the two sides have at positions of values that a loop carries**, of values in scope that
the positions have: the group what it holds of them, and the masked values as many, of which
everyone's are the same. -/
theorem Stands.yielded (stands : Stands names reader joint masked) {marks readerMarks : List Bool}
    {positions results readerResults : List Nat} {found : List (Val I.carrier)} (start second : Nat)
    (yields : valuesAt joint positions = some found)
    (marked : names.marked marks positions = .ok results)
    (readerMarked : reader.marked readerMarks positions = .ok readerResults) :
    found.length = marks.length ∧
      valuesAt (valuesOf names.levels joint) results =
        some (valuesOf (levelsFrom start marks) found) ∧
      ((valuesAt masked positions).getD []).length = found.length ∧
      valuesOf (levelsFrom second readerMarks) ((valuesAt masked positions).getD []) =
        valuesOf (levelsFrom second readerMarks) found := by
  have inside := below_of_valuesAt yields
  obtain ⟨_, same, long, lives⟩ := marked_values stands.numbered stands.long marks positions start
    marked fun pair member => .inr (inside _ (List.of_mem_zip member).2)
  obtain rfl := Option.some.inj (same.symm.trans yields)
  obtain ⟨_, same, readerLong, shows⟩ := marked_values stands.shownNumbered stands.shownLong
    readerMarks positions second readerMarked fun pair member =>
      .inr (inside _ (List.of_mem_zip member).2)
  obtain rfl := Option.some.inj (same.symm.trans yields)
  obtain ⟨hidden, here, hiddenLong, hides⟩ := marked_values stands.shownNumbered
    (stands.shownLong.trans stands.wide.symm) readerMarks positions second readerMarked
    fun pair member => .inr (stands.wide ▸ inside _ (List.of_mem_zip member).2)
  rw [here, Option.getD_some]
  rw [stands.shown, shows] at hides
  exact ⟨long, lives, hiddenLong.trans readerLong.symm, (Option.some.inj hides).symm⟩

/-- Of marked values as many are held wherever the numbering starts. -/
theorem valuesOf_levelsFrom {α : Type} :
    ∀ (marks : List Bool) (values : List α) (start other : Nat),
    valuesOf (levelsFrom start marks) values = valuesOf (levelsFrom other marks) values
  | [], _, _, _ => rfl
  | true :: _, [], _, _ => rfl
  | false :: _, [], _, _ => rfl
  | true :: marks, value :: values, start, other =>
    congrArg (value :: ·) (valuesOf_levelsFrom marks values (start + 1) (other + 1))
  | false :: marks, _ :: values, start, other => valuesOf_levelsFrom marks values start other

/-- **The items at a round** of sequences in scope, one more value each: an item is held by who
holds its sequence, and everyone's are the same in the two. -/
theorem Stands.items (stands : Stands names reader joint masked) (over : List Nat) (round : Nat) :
    Stands ((over.map names.holds).foldl GroupLevels.bind names)
      ((over.map reader.holds).foldl GroupLevels.bind reader)
      ((itemsOf joint over round).reverse ++ joint)
      ((itemsOf masked over round).reverse ++ masked) := by
  refine stands.carried _ _ (by simp [itemsOf_length]) (by simp [itemsOf_length])
    (by simp [itemsOf_length]) ?_
  generalize reader.depth = start
  induction over generalizing start with
  | nil => rfl
  | cons position rest ih =>
    cases held : reader.holds position with
    | false => simpa only [List.map_cons, held, levelsFrom, itemsOf, valuesOf] using ih start
    | true =>
      have same : masked[position]? = joint[position]? := by
        unfold GroupLevels.holds at held
        split at held
        · rename_i level here
          exact stands.same (shown := reader.depth - 1 - level) (by
            simp only [GroupLevels.position, here]
            rfl)
        · cases held
      simp only [List.map_cons, held, levelsFrom, itemsOf, valuesOf, same]
      exact congrArg (_ :: ·) (ih (start + 1))

/-- **What a group has of the sequences that a loop reads**, at its positions of them, where each of
them has as many items as there are rounds: at each round what it holds of the items. -/
theorem Stands.reads (stands : Stands names reader joint masked) {count : Nat} :
    ∀ (over : List Nat) {read : List Nat} (start : Nat),
      (over.filter names.holds).mapM names.position = .ok read →
      (∀ position ∈ over, ∃ fields, joint[position]? = some (.sequence fields) ∧
        count ≤ fields.size) →
      ∃ sequences, valuesAt (valuesOf names.levels joint) read = some sequences ∧
        ∀ round, round < count → itemsAt sequences round =
          some (valuesOf (levelsFrom start (over.map names.holds)) (itemsOf joint over round))
  | [], _, _, found, _ => by
    cases found
    exact ⟨[], rfl, fun _ _ => rfl⟩
  | position :: rest, read, start, found, wide => by
    cases held : names.holds position with
    | false =>
      rw [List.filter_cons_of_neg (by simp [held])] at found
      obtain ⟨sequences, here, aligned⟩ := stands.reads rest start found
        fun other member => wide other (List.mem_cons_of_mem _ member)
      refine ⟨sequences, here, fun round below => ?_⟩
      simpa only [List.map_cons, held, levelsFrom, itemsOf, valuesOf] using aligned round below
    | true =>
      rw [List.filter_cons_of_pos held, List.mapM_cons] at found
      obtain ⟨first, at_first, found⟩ := Check.of_bind found
      obtain ⟨others, later, found⟩ := Check.of_bind found
      cases found
      obtain ⟨sequences, here, aligned⟩ := stands.reads rest (start + 1) later
        fun other member => wide other (List.mem_cons_of_mem _ member)
      obtain ⟨fields, stood, enough⟩ := wide position List.mem_cons_self
      have lives := (stands.lives position first at_first).trans stood
      refine ⟨.sequence fields :: sequences, by simp only [valuesAt, lives, here],
        fun round below => ?_⟩
      have item : fields[round]? = some fields[round] :=
        Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le below enough)
      have others := aligned round below
      unfold itemsAt at others ⊢
      simp only [List.mapM_cons, others, item, List.map_cons, held, levelsFrom, itemsOf, valuesOf,
        stood, Option.getD_some]
      rfl

end

/-- What the view of a loop is made of: the positions that its carried values start at, those of the
sequences that it reads and the group holds, and the view of its body from the levels of the items
and of the carried values. An item is held by who holds its sequence. -/
theorem view_reading {has : Nat → Bool} {bound : Size} {carried : List Carried} {over : List Nat}
    {text : Protocol} {binds : List Bound} {wire : List Ty} {nodes : List LayoutNode}
    {positions : List Nat} {names after : GroupLevels} {steps : List Local}
    (viewed : (LayoutNode.node (.loop bound carried over text) binds wire
      [.mk nodes positions]).view has names = .ok (steps, after)) :
    ∃ (shown : List (Ty × Nat)) (read : List Nat) (inner : List Local) (last : GroupLevels)
      (results : List Nat),
      steps = [.loop bound shown read (.mk inner results)] ∧
      after = names.bindAll has binds ∧
      names.marked (carried.map (·.holders.heldBy has)) (carried.map (·.initial)) =
        .ok (shown.map (·.2)) ∧
      (over.filter names.holds).mapM names.position = .ok read ∧
      LayoutNode.views has nodes ((carried.map (·.holders.heldBy has)).foldl GroupLevels.bind
        ((over.map names.holds).foldl GroupLevels.bind names)) = .ok (inner, last) ∧
      last.marked (carried.map (·.holders.heldBy has)) positions = .ok results ∧
      results.length = shown.length := by
  simp only [LayoutNode.view] at viewed
  obtain ⟨initial, starts, viewed⟩ := Check.of_bind viewed
  obtain ⟨read, reads, viewed⟩ := Check.of_bind viewed
  obtain ⟨body, inside, viewed⟩ := Check.of_bind viewed
  cases viewed
  rw [LayoutBlock.view] at inside
  obtain ⟨⟨inner, last⟩, stepped, inside⟩ := Check.of_bind inside
  obtain ⟨results, yielded, inside⟩ := Check.of_bind inside
  cases inside
  rw [← marked_filter] at starts
  have count := (Demonstrandum.Source.Round.marked_ok _ _ starts).1
  have counted := (Demonstrandum.Source.Round.marked_ok _ _ yielded).1
  have width : ((carried.filter (·.holders.heldBy has)).map (·.type)).length = initial.length := by
    rw [count, List.length_map, List.filter_map, List.length_map]
    rfl
  have second : (((carried.filter (·.holders.heldBy has)).map (·.type)).zip initial).map (·.2) =
      initial := List.map_snd_zip width.ge
  refine ⟨_, read, inner, last, results, rfl, rfl, ?_, reads, ?_, yielded, ?_⟩
  · rw [second]
    exact starts
  · rw [List.foldl_map (l := carried), List.foldl_map (l := over)]
    exact stepped
  · rw [counted, ← count, List.length_zip, width, Nat.min_self]

/-- Where the projection stands after a loop: after the values that it carries, and then the
sequence of its rounds. -/
theorem bindAll_looped {has : Nat → Bool} {carried : List Carried} {binds : List Bound}
    (binding : bindsLoop has carried binds = true) (names : GroupLevels) :
    names.bindAll has binds =
      ((carried.map (·.holders.heldBy has)).foldl GroupLevels.bind names).bind true := by
  have folded : names.bindAll has binds =
      (binds.map (·.holders.heldBy has)).foldr (fun held names => names.bind held) names := by
    rw [List.foldr_map]
    rfl
  rw [folded, beq_iff_eq.mp binding, List.foldr_cons, List.foldr_reverse]

/-- Where the projection stands after a call: after the wire and the output, and then the result of
each role. -/
theorem bindAll_called {has : Nat → Bool} {players : List Nat} {binds : List Bound}
    (binding : bindsCall has players binds = true) (names : GroupLevels) :
    names.bindAll has binds =
      (players.map has).foldl GroupLevels.bind ((names.bind true).bind true) := by
  have folded : names.bindAll has binds =
      (binds.map (·.holders.heldBy has)).foldr (fun held names => names.bind held) names := by
    rw [List.foldr_map]
    rfl
  rw [folded, beq_iff_eq.mp binding, List.foldr_append, List.foldr_reverse]
  rfl

/-- A computation in a group's positions means what it means at all values, where the group's place
has the environment and the naturals of the bench. -/
theorem placeAction_bench (place : LocalPlace I) (bench : Bench I) (indices : List Nat)
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals)
    {names : GroupLevels} {joint live : List (Val I.carrier)}
    (lives : Along names.position joint live) {action mine : Action}
    (found : action.local names = .ok mine) :
    place.action indices live mine = actionMeaning bench indices joint action := by
  rw [placeAction_local place indices lives found, environment, naturals]
  cases action <;> rfl

/-! ## What a group is owed at nodes -/

/-- **What answers the operations of a group's own**: some with a value and some with none, and
every sample with a value. -/
structure Answering (I : Interpretation v) where
  handler : QueryImpl (signature I) (OptionT ProbComp)
  samples : ∀ operation : Operation I, operation.declaration.key = Core.sample.key →
    none ∉ support (handler (.inl operation)).run

/-- **A group that speaks and what it is heard by**: a place at which it runs, the site of the
public verifiers with the protocols that are called there, which roles are in the group, and what
answers the operations of the group's own. -/
structure Talk (I : Interpretation v) where
  place : LocalPlace I
  site : Site I (Val I.carrier) (Val I.carrier) Unit
  children : Children I (Val I.carrier) Unit
  has : Nat → Bool
  answer : Answering I
  environment : place.environment = site.bench.environment
  naturals : place.naturals = site.bench.naturals

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **A run of steps passes a hearing**, at any tape and with no error: the hearing ends with its
checks held, the two sides stand at values that are as asked after, and the run gives what the group
holds of them and what the hearing has of the wire. -/
def Talk.Passes (talk : Talk I)
    (hearing : Hearing (Val I.carrier) (CoinTypeOf v) (CoinOf I) (Told I Unit)) (indices : List Nat)
    (steps : List Local) (held : List (Val I.carrier)) (last readerLast : GroupLevels)
    (after : List (Val I.carrier) → Prop) : Prop :=
  FailsAtMost talk.answer.handler uniformly hearing
    (simulateQ (classify I) (Local.runs talk.place steps indices held))
    (fun told out => told.holds ∧ ∃ final, after final ∧
      Stands last readerLast final told.scope.1 ∧ out = (valuesOf last.levels final, told.wire)) 0

/-- What a group is owed at one node, from values in scope to those after it. -/
def Talk.SpeaksNode (talk : Talk I) (indices : List Nat) (node : LayoutNode)
    (joint : List (Val I.carrier)) (after : List (Val I.carrier) → Prop) : Prop :=
  ∀ (names reader last readerLast : GroupLevels) (steps readerSteps : List Local)
    (masked : List (Val I.carrier)),
    node.view talk.has names = .ok (steps, last) →
    node.view (fun _ => false) reader = .ok (readerSteps, readerLast) →
    Stands names reader joint masked →
      talk.Passes (meaning talk.site talk.children node indices (masked, ())) indices steps
        (valuesOf names.levels joint) last readerLast after

/-- **What a group is owed at nodes in turn**: whatever the levels at which it stands, its view of
the nodes passes their meaning, and ends at values that are as asked after. -/
def Talk.Speaks (talk : Talk I) (indices : List Nat) (nodes : List LayoutNode)
    (joint : List (Val I.carrier)) (after : List (Val I.carrier) → Prop) : Prop :=
  ∀ (names reader last readerLast : GroupLevels) (steps readerSteps : List Local)
    (masked : List (Val I.carrier)),
    LayoutNode.views talk.has nodes names = .ok (steps, last) →
    LayoutNode.views (fun _ => false) nodes reader = .ok (readerSteps, readerLast) →
    Stands names reader joint masked →
      talk.Passes (meaningAll talk.site talk.children nodes indices (masked, ())) indices steps
        (valuesOf names.levels joint) last readerLast after

variable {talk : Talk I} {indices : List Nat} {node : LayoutNode} {rest : List LayoutNode}
  {joint : List (Val I.carrier)} {after : List (Val I.carrier) → Prop}

/-- **Nothing more**: what is asked after holds. -/
theorem Talk.Speaks.done (holds : after joint) : talk.Speaks indices [] joint after := by
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  cases mine
  cases theirs
  unfold Talk.Passes
  simp only [Local.runs, simulateQ_pure, meaningAll]
  exact FailsAtMost.pure ⟨trivial, joint, holds, stands, rfl⟩

/-- What is asked after may be weakened. -/
theorem Talk.Speaks.mono {nodes : List LayoutNode} {weaker : List (Val I.carrier) → Prop}
    (speaks : talk.Speaks indices nodes joint after) (weaken : ∀ last, after last → weaker last) :
    talk.Speaks indices nodes joint weaker := by
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  refine (speaks names reader last readerLast steps readerSteps masked mine theirs stands).mono
    ?_ le_rfl
  rintro - told out - ⟨holds, final, known, stands', same⟩
  exact ⟨holds, final, weaken _ known, stands', same⟩

/-- **A node and the nodes after it.** -/
theorem Talk.Speaks.cons {middle : List (Val I.carrier) → Prop}
    (first : talk.SpeaksNode indices node joint middle)
    (others : ∀ between, middle between → talk.Speaks indices rest between after) :
    talk.Speaks indices (node :: rest) joint after := by
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  obtain ⟨here, between, next, seen, later, rfl⟩ := views_cons mine
  obtain ⟨readerHere, readerBetween, readerNext, readerSeen, readerLater, rfl⟩ := views_cons theirs
  have former := first names reader between readerBetween here readerHere masked seen readerSeen
    stands
  unfold Talk.Passes at former ⊢
  rw [Local.runs_append, simulateQ_bind, meaningAll]
  refine (former.seq (later := fun told _ last' final => told.holds ∧ last'.holds ∧
    ∃ joint', after joint' ∧ Stands last readerLast joint' last'.scope.1 ∧
      final = (valuesOf last.levels joint', last'.wire)) (latter := 0) ?_).mono ?_ (by simp)
  · rintro path told out reached ⟨holds, joint', known, stands', rfl⟩
    rw [simulateQ_map]
    refine FailsAtMost.mapResult _ (((others joint' known between readerBetween last readerLast
      next readerNext told.scope.1 later readerLater stands').map _).mono ?_ le_rfl)
    rintro - _ out - ⟨told', rfl, holds', final, known', stands'', rfl⟩
    exact ⟨holds, ⟨holds, holds'⟩, final, known', stands'', rfl⟩
  · rintro - told out - ⟨-, told', -, -, -, -, holds, final, known, stands', rfl⟩
    exact ⟨holds, final, known, stands', rfl⟩

/-! ## The rounds of a loop -/

omit [∀ type, SampleableType (CoinOf I type)] in
/-- The rounds that the rule of a loop is said of are in step with the rounds of the whole, and at
related ends they have one last state, one list of fields and one acceptance: `rounds_inStep` with
nothing asked of the widths of the states. -/
theorem rounds_told {Message Kept : Type} (body : Nat → Whole I Message Kept) (over : List Nat)
    (scope : Scope I Kept) (nextOf : Scope I Kept → List (Val I.carrier)) :
    ∀ (rounds first : Nat) (state : Scope I Kept),
    Hearing.InStep (fun (transcript : Rounds (Told I Kept) rounds)
        (last : Scope I Kept × Prop × List (Val I.carrier)) =>
        Interaction.iterateOutput (loopOutput roundNext (roundKeep scope nextOf)) rounds first
          (scope, state) transcript = (scope, last.1) ∧
        roundItems roundFields (loopOutput roundNext (roundKeep scope nextOf)) rounds first
          (scope, state) transcript = last.2.2 ∧
        ((Interaction.iterate (fun round => (roundPart body over round).observed (roundNext round)
            (roundKeep scope nextOf)) (loopOutput roundNext (roundKeep scope nextOf)) rounds
            first).accepts (scope, state) transcript
          (Interaction.iterateOutput (loopOutput roundNext (roundKeep scope nextOf)) rounds first
            (scope, state) transcript) ↔ last.2.1))
      ((Interaction.iterate (fun round => (roundPart body over round).observed (roundNext round)
        (roundKeep scope nextOf)) (loopOutput roundNext (roundKeep scope nextOf)) rounds
        first).hearing (scope, state))
      (Whole.roundsFrom body (fun round => (itemsOf scope.1 over round).reverse ++ scope.1) nextOf
        rounds first state)
  | 0, _, _ => .done ⟨rfl, rfl, by simp [Interaction.iterate, Interaction.identity,
      Interaction.iterateOutput]⟩
  | rounds + 1, first, state => by
    refine Hearing.InStep.bind
      (hearing := body first
        (state.1.reverse ++ ((itemsOf scope.1 over first).reverse ++ scope.1), state.2))
      (other := body first
        (state.1.reverse ++ ((itemsOf scope.1 over first).reverse ++ scope.1), state.2))
      (Hearing.InStep.refl _) ?_
    rintro told _ rfl
    refine (rounds_told body over scope nextOf rounds (first + 1)
      (nextOf told.scope, told.scope.2)).map ?_
    rintro later rest ⟨output, items, accepts⟩
    refine ⟨output, congrArg (Val.tuple told.wire :: ·) items, ?_⟩
    constructor
    · rintro ⟨⟨⟨_, holds⟩, _⟩, others⟩
      exact ⟨holds, accepts.mp others⟩
    · rintro ⟨holds, others⟩
      exact ⟨⟨⟨rfl, holds⟩, rfl⟩, accepts.mpr others⟩

omit [∀ type, SampleableType (CoinOf I type)] in
/-- **A bound against the rounds that the rule of a loop is said of is one against the rounds of the
whole.** At a passing end the checks of every round hold and the wire is the sequence of the rounds'
fields. -/
theorem rounds_passed {α : Type} {answer : QueryImpl (signature I) (OptionT ProbComp)}
    {source : (type : CoinTypeOf v) → OptionT ProbComp (CoinOf I type)}
    {body : Nat → Whole I (Val I.carrier) Unit}
    {startOf nextOf : Scope I Unit → List (Val I.carrier)}
    {count : Nat} {over : List Nat} {scope : Scope I Unit}
    {speaker : Speaking (signature I) (Val I.carrier) (CoinOf I) α}
    {invariant : Scope I Unit × Scope I Unit → Val I.carrier → α → Prop} {error : ENNReal}
    (passed : FailsAtMost answer source ((loopPart (roundPart body over) roundNext roundFields
        (roundKeep scope nextOf) (fun scope => (startOf scope, scope.2)) count).hearing scope)
      speaker
      (fun transcript out => (loopPart (roundPart body over) roundNext roundFields
          (roundKeep scope nextOf) (fun scope => (startOf scope, scope.2)) count).accepts scope
            transcript (loopNext roundNext roundFields (roundKeep scope nextOf)
              (fun scope => (startOf scope, scope.2)) count scope transcript) ∧
        invariant (Interaction.iterateOutput (loopOutput roundNext (roundKeep scope nextOf)) count 0
            (scope, (startOf scope, scope.2)) transcript)
          (loopWire roundFields roundNext (roundKeep scope nextOf)
            (fun scope => (startOf scope, scope.2)) count scope transcript) out) error) :
    FailsAtMost answer source (Whole.rounds body count over startOf nextOf scope) speaker
      (fun told out => told.holds ∧ ∃ last fields,
        told.scope = (.sequence fields :: last.1.reverse ++ scope.1, last.2) ∧
        told.wire = [.sequence fields] ∧ invariant (scope, last) (.sequence fields) out) error := by
  refine ((FailsAtMost.inStep
    (rounds_told body over scope nextOf count 0 (startOf scope, scope.2)) passed).map _).mono ?_
      le_rfl
  rintro - _ out - ⟨last, rfl, transcript, ⟨ends, items, accepts⟩, ⟨final, accepted, same⟩, known⟩
  obtain rfl := (Prod.mk.inj same).1
  have wired : loopWire roundFields roundNext (roundKeep scope nextOf)
      (fun scope => (startOf scope, scope.2)) count scope transcript =
        .sequence last.2.2.toArray :=
    congrArg (fun fields : List (Val I.carrier) => Val.sequence fields.toArray) items
  rw [ends, wired] at known
  exact ⟨accepts.mp accepted, last.1, last.2.2.toArray, rfl, rfl, known⟩

/-! ## The rules -/

variable {binds : List Bound} {bound : Ty} {wire : List Ty} {blocks : List LayoutBlock}

/-- **A computation of everyone** gives a value. -/
theorem Talk.Speaks.shared {action : Action} {value : Val I.carrier}
    (shape : node = .node (.shared action) [⟨.everyone, bound⟩] wire blocks)
    (gives : actionMeaning talk.site.bench indices joint action = pure value)
    (later : talk.Speaks indices rest (value :: joint) after) :
    talk.Speaks indices (node :: rest) joint after := by
  subst shape
  refine Talk.Speaks.cons (middle := (· = value :: joint)) ?_ fun _ same => same ▸ later
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  simp only [LayoutNode.view] at mine theirs
  obtain ⟨here, found, mine⟩ := Check.of_bind mine
  obtain ⟨readerHere, readerFound, theirs⟩ := Check.of_bind theirs
  cases mine
  cases theirs
  have runs : Local.runs talk.place [.shared here] indices (valuesOf names.levels joint) =
      pure (value :: valuesOf names.levels joint, []) := by
    rw [Local.runs_single]
    simp only [Local.run]
    rw [placeAction_bench talk.place talk.site.bench indices talk.environment talk.naturals
      stands.lives found, gives]
    rfl
  have means : meaning talk.site talk.children (.node (.shared action) [⟨.everyone, bound⟩] wire
      blocks) indices (masked, ()) = .done ⟨(value :: masked, ()), True, []⟩ := by
    simp only [meaning, sharedWhole, stands.action _ _ readerFound, gives, judgedBy_pure]
    rfl
  unfold Talk.Passes
  rw [runs, means, simulateQ_pure]
  exact FailsAtMost.pure ⟨trivial, _, rfl, stands.everyone value, rfl⟩

/-- **A computation of a role of the group** gives a value, which the role alone holds. -/
theorem Talk.Speaks.own {role : Nat} {action : Action} {value : Val I.carrier}
    (shape : node = .node (.own role action) [⟨.roles [role], bound⟩] wire blocks)
    (among : talk.has role = true)
    (gives : actionMeaning talk.site.bench indices joint action = pure value)
    (later : talk.Speaks indices rest (value :: joint) after) :
    talk.Speaks indices (node :: rest) joint after := by
  subst shape
  refine Talk.Speaks.cons (middle := (· = value :: joint)) ?_ fun _ same => same ▸ later
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  simp only [LayoutNode.view, among, ↓reduceIte, Bool.false_eq_true] at mine theirs
  obtain ⟨here, found, mine⟩ := Check.of_bind mine
  cases mine
  cases theirs
  have runs : Local.runs talk.place [.own here] indices (valuesOf names.levels joint) =
      pure (value :: valuesOf names.levels joint, []) := by
    rw [Local.runs_single]
    simp only [Local.run]
    rw [placeAction_bench talk.place talk.site.bench indices talk.environment talk.naturals
      stands.lives found, gives]
    rfl
  have binding : ∀ has : Nat → Bool, ∀ names : GroupLevels,
      names.bindAll has [⟨.roles [role], bound⟩] = names.bind (has role) := fun has names => by
    simp [GroupLevels.bindAll, Holders.heldBy]
  unfold Talk.Passes
  rw [runs, simulateQ_pure, binding, binding, among]
  exact FailsAtMost.pure ⟨trivial, _, rfl, stands.hidden true value (.tuple []), rfl⟩

/-- **A computation of a role outside the group** is none of the group's. -/
theorem Talk.Speaks.other {role : Nat} {action : Action}
    (shape : node = .node (.own role action) [⟨.roles [role], bound⟩] wire blocks)
    (outside : talk.has role = false)
    (later : talk.Speaks indices rest (.tuple [] :: joint) after) :
    talk.Speaks indices (node :: rest) joint after := by
  subst shape
  refine Talk.Speaks.cons (middle := (· = .tuple [] :: joint)) ?_ fun _ same => same ▸ later
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  simp only [LayoutNode.view, outside, ↓reduceIte, Bool.false_eq_true] at mine theirs
  cases mine
  cases theirs
  have binding : ∀ has : Nat → Bool, ∀ names : GroupLevels,
      names.bindAll has [⟨.roles [role], bound⟩] = names.bind (has role) := fun has names => by
    simp [GroupLevels.bindAll, Holders.heldBy]
  unfold Talk.Passes
  rw [binding, binding, outside]
  simp only [Local.runs, simulateQ_pure]
  exact FailsAtMost.pure ⟨trivial, _, rfl, stands.hidden false (.tuple []) (.tuple []), rfl⟩

/-- **A told check** passes. -/
theorem Talk.Speaks.tell {check : Nat} {naturals : List Size} {arguments : List Nat}
    (shape : node = .node (.tell check naturals arguments) [] wire blocks)
    (passes : judgedBy I (talk.site.keeping.answers ()) (callMeaning talk.site.bench.environment
      talk.site.bench.naturals indices joint check naturals arguments >>= checked) = pure ())
    (later : talk.Speaks indices rest joint after) :
    talk.Speaks indices (node :: rest) joint after := by
  subst shape
  refine Talk.Speaks.cons (middle := (· = joint)) ?_ fun _ same => same ▸ later
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  simp only [LayoutNode.view] at mine theirs
  obtain ⟨here, found, mine⟩ := Check.of_bind mine
  obtain ⟨readerHere, readerFound, theirs⟩ := Check.of_bind theirs
  cases mine
  cases theirs
  have runs : Local.runs talk.place [.check check naturals here] indices
      (valuesOf names.levels joint) = pure (valuesOf names.levels joint, []) := by
    rw [Local.runs_single]
    simp only [Local.run]
  unfold Talk.Passes
  rw [runs, simulateQ_pure]
  refine FailsAtMost.pure ⟨?_, _, rfl, stands, rfl⟩
  dsimp only
  rw [stands.told _ _ _ _ _ readerFound]
  exact passes

/-- **A loop**: an invariant of the values that it carries, which holds where it starts and which
each round keeps, of the values that its body yields. A round finds the items of the sequences that
the loop reads, the last first, behind the carried values, and each sequence is to have an item at
every round. -/
theorem Talk.Speaks.loop {size : Size} {carried : List Carried} {over : List Nat}
    {inner : Protocol} {nodes : List LayoutNode} {positions : List Nat} {count : Nat}
    {initial : List (Val I.carrier)}
    (shape : node = .node (.loop size carried over inner) binds wire [.mk nodes positions])
    (binding : bindsLoop talk.has carried binds = true)
    (readerBinding : bindsLoop (fun _ => false) carried binds = true)
    (counted : sized talk.site.bench.naturals indices size = .ok count)
    (state : Nat → List (Val I.carrier) → Prop)
    (found : valuesAt joint (carried.map (·.initial)) = some initial) (starts : state 0 initial)
    (wide : ∀ position ∈ over, ∃ fields, joint[position]? = some (.sequence fields) ∧
      count ≤ fields.size)
    (each : ∀ round current, round < count → state round current →
      talk.Speaks (round :: (count - round - 1) :: indices) nodes
        (current.reverse ++ ((itemsOf joint over round).reverse ++ joint))
        fun last => ∃ next, valuesAt last positions = some next ∧ state (round + 1) next)
    (later : ∀ fields finals, state count finals →
      talk.Speaks indices rest (.sequence fields :: finals.reverse ++ joint) after) :
    talk.Speaks indices (node :: rest) joint after := by
  subst shape
  refine Talk.Speaks.cons (middle := fun last => ∃ fields finals, state count finals ∧
    last = .sequence fields :: finals.reverse ++ joint) ?_ (by
      rintro _ ⟨fields, finals, known, rfl⟩
      exact later fields finals known)
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  obtain ⟨shown, read, body, bodyLast, results, rfl, rfl, startsLive, reads, stepped, given,
    width⟩ := view_reading mine
  obtain ⟨readerShown, readerRead, readerBody, readerBodyLast, readerResults, rfl, rfl,
    startsShown, -, readerStepped, readerGiven, -⟩ := view_reading theirs
  obtain ⟨startLong, live, hiddenLong, hides⟩ :=
    stands.yielded names.depth reader.depth found startsLive startsShown
  rw [List.length_map] at startLong
  obtain ⟨sequences, held, aligned⟩ := stands.reads over names.depth reads wide
  -- What the rounds are said of: the state is what the masked values have of the carried ones.
  let scope : Scope I Unit := (masked, ())
  let nextOf : Scope I Unit → List (Val I.carrier) := fun last =>
    (valuesAt last.1 positions).getD []
  let bodyOf : Nat → Whole I (Val I.carrier) Unit := fun round =>
    meaningAll talk.site talk.children nodes (round :: (count - round - 1) :: indices)
  let marks := carried.map (·.holders.heldBy talk.has)
  let readerMarks := carried.map (·.holders.heldBy fun _ => false)
  let holds : Nat → Scope I Unit × Scope I Unit → List (Val I.carrier) → Prop :=
    fun round claim held => claim.1 = scope ∧ ∃ current, state round current ∧
      current.length = carried.length ∧ claim.2.1.length = current.length ∧
      valuesOf (levelsFrom reader.depth readerMarks) claim.2.1 =
        valuesOf (levelsFrom reader.depth readerMarks) current ∧
      held = valuesOf (levelsFrom names.depth marks) current
  have rounds := speaks_loop (answer := talk.answer.handler) (source := uniformly) talk.place
    indices (valuesOf names.levels joint) size shown read body results count
    (roundPart bodyOf over) roundNext roundFields (roundKeep scope nextOf)
    (fun scope => ((valuesAt scope.1 (carried.map (·.initial))).getD [], scope.2)) scope holds _ _
    (fun round => valuesOf (levelsFrom names.depth (over.map names.holds))
      (itemsOf joint over round)) 0
    (by rw [talk.naturals]; exact counted) live held aligned
    ⟨rfl, initial, starts, startLong, hiddenLong, hides, rfl⟩
    (by
      rintro round claim _ ⟨-, current, -, long, -, -, rfl⟩
      rw [valuesOf_lengths _ current initial (long.trans startLong.symm)]
      exact (valuesAt_length _ _ _ live).trans (List.length_map ..))
    ?_
  · rw [mul_zero] at rounds
    have means : meaning talk.site talk.children (.node (.loop size carried over inner) binds wire
        [.mk nodes positions]) indices = Whole.rounds bodyOf count over
          (fun scope => (valuesAt scope.1 (carried.map (·.initial))).getD []) nextOf := by
      unfold meaning
      simp only [counted, meaningBlock, yields]
      rfl
    unfold Talk.Passes
    rw [means]
    refine (rounds_passed (invariant := fun claim fields out => ∃ finals,
      holds count claim finals ∧ out = (fields :: finals.reverse ++ valuesOf names.levels joint,
        [fields])) rounds).mono ?_ le_rfl
    rintro - ⟨_, held, _⟩ _ - ⟨accepted, last, fields, rfl, rfl, _,
      ⟨-, current, known, long, hiddenLong, hides, rfl⟩, rfl⟩
    have long' : marks.length = current.length := (List.length_map ..).trans long.symm
    refine ⟨accepted, _, ⟨fields, current, known, rfl⟩, ?_, ?_⟩
    · rw [bindAll_looped binding, bindAll_looped readerBinding]
      exact (stands.carried marks readerMarks long' ((List.length_map ..).trans long.symm)
        hiddenLong hides).everyone (.sequence fields)
    · rw [bindAll_looped binding]
      exact congrArg (fun held => (Val.sequence fields :: held, [Val.sequence fields]))
        (valuesOf_bound names marks long').symm
  · rintro round ⟨_, hidden, ⟨⟩⟩ _ below ⟨rfl, current, known, long, hiddenLong, hides, rfl⟩
    have long' : marks.length = current.length := (List.length_map ..).trans long.symm
    have passed := each round current below known (marks.foldl GroupLevels.bind
        ((over.map names.holds).foldl GroupLevels.bind names))
      (readerMarks.foldl GroupLevels.bind ((over.map reader.holds).foldl GroupLevels.bind reader))
      bodyLast readerBodyLast body readerBody _ stepped readerStepped
      ((stands.items over round).carried marks readerMarks long'
        ((List.length_map ..).trans long.symm) hiddenLong
          (((valuesOf_levelsFrom readerMarks hidden _ _).trans hides).trans
            (valuesOf_levelsFrom readerMarks current _ _)))
    unfold Talk.Passes at passed
    rw [valuesOf_bound _ marks long', valuesOf_bound names (over.map names.holds)
      (by simp [itemsOf_length]), valuesOf_levelsFrom marks current _ names.depth,
      ← List.append_assoc (valuesOf (levelsFrom names.depth marks) current).reverse] at passed
    refine passed.mono ?_ le_rfl
    rintro - told out - ⟨held, final, ⟨next, yielded, invariant⟩, after, rfl⟩
    obtain ⟨nextLong, lives, hiddenLong, hides⟩ :=
      after.yielded names.depth reader.depth yielded given readerGiven
    exact ⟨⟨rfl, held⟩, ⟨_, lives, rfl, next, invariant, nextLong.trans (List.length_map ..),
      hiddenLong, hides, rfl⟩, rfl⟩

/-- **A call**: the run of the protocol that is called, by the roles of it that the group plays,
passes its hearing, and what it returns is as an author states of it. -/
theorem Talk.Speaks.invoke {protocol : Nat} {naturals : List Size} {players : List Nat}
    {claimAt : Nat} {witnesses : List Nat} {output : Ty} {results : List Ty} {transcript : Ty}
    {given : List Nat} {child : Child I (Val I.carrier) Unit} {played : List Bool}
    {filler : Meaning I} {addresses : List Nat} {claim : Val I.carrier}
    {named : List (Val I.carrier)} {good : Val I.carrier → List (Val I.carrier) → Prop}
    (shape : node = .node (.invoke protocol naturals players claimAt witnesses output results
      transcript) binds wire blocks)
    (covered : calls talk.has (.node (.invoke protocol naturals players claimAt witnesses output
      results transcript) binds wire blocks) = true)
    (sizes : naturals.mapM (sized talk.site.bench.naturals indices) = .ok given)
    (found : talk.children protocol given = some (child, played))
    (roles : played.length = players.length)
    (filled : talk.place.child protocol players = some filler)
    (addressed : players.mapM (talk.place.addresses[·]?) = some addresses)
    (claims : joint[claimAt]? = some claim)
    (names : namedBy (.tuple []) talk.has players witnesses joint = named)
    (passes : FailsAtMost talk.answer.handler uniformly (child.hearing (claim, ()))
      (simulateQ (classify I) (filler (given ++ addresses) (claim :: named)))
      (fun packet mine => (∃ result, child.accepts (claim, ()) packet result) ∧
        ∃ kept, mine = .tuple [wireOf packet.1, outputOf packet.1, .tuple kept] ∧
          kept.length = (players.map talk.has).count true ∧ good (outputOf packet.1) kept) 0)
    (later : ∀ fields output kept, good output kept →
      talk.Speaks indices rest ((spread (.tuple []) (players.map talk.has) kept).reverse ++
        output :: fields :: joint) after) :
    talk.Speaks indices (node :: rest) joint after := by
  subst shape names
  refine Talk.Speaks.cons (middle := fun last => ∃ fields output kept, good output kept ∧
    last = (spread (.tuple []) (players.map talk.has) kept).reverse ++ output :: fields :: joint)
    ?_ (by
      rintro _ ⟨fields, output, kept, known, rfl⟩
      exact later fields output kept known)
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  simp only [calls, Bool.and_eq_true, decide_eq_true_eq] at covered
  obtain ⟨⟨⟨-, enough⟩, binding⟩, readerBinding⟩ := covered
  obtain ⟨here, chosen, claimed, marked, rfl, rfl⟩ := view_call mine
  obtain ⟨shown, readerChosen, readerClaimed, -, rfl, rfl⟩ := view_call theirs
  have counts := played_length (players.map talk.has) results (by simpa using enough)
  have means : meaning talk.site talk.children (.node (.invoke protocol naturals players claimAt
      witnesses output results transcript) binds wire blocks) indices (masked, ()) =
        (child.hearing (claim, ())).map fun packet =>
          ⟨((spread (.tuple []) played (resultsAt (played.count true) packet.1)).reverse ++
              outputOf packet.1 :: wireOf packet.1 :: masked, packet.2),
            ∃ output, child.accepts (claim, ()) packet output, [wireOf packet.1]⟩ := by
    unfold meaning
    simp only [sizes, found, Whole.called, stands.same readerClaimed, claims]
  have called := speaks_call (answer := talk.answer.handler) (source := uniformly) talk.place
    indices (valuesOf names.levels joint) protocol naturals players here chosen
    (players.map talk.has) output transcript _ filler given addresses _ (child.hearing (claim, ()))
    (fun packet fields returned kept => (∃ result, child.accepts (claim, ()) packet result) ∧
      fields = wireOf packet.1 ∧ returned = outputOf packet.1 ∧
      kept.length = (players.map talk.has).count true ∧ good returned kept) 0 filled
    (by rw [talk.naturals]; exact sizes) addressed
    (by
      have atClaim := (stands.lives claimAt here claimed).trans claims
      simp only [valuesAt, atClaim,
        marked_named (.tuple []) stands.numbered stands.long _ _ marked]
      rfl)
    (passes.mono (by
      rintro - packet _ - ⟨accepted, kept, rfl, long, known⟩
      exact ⟨_, _, kept, rfl, long.trans counts.symm, accepted, rfl, rfl, long, known⟩) le_rfl)
  unfold Talk.Passes
  rw [means]
  refine (called.map _).mono ?_ le_rfl
  rintro - _ _ - ⟨packet, rfl, _, _, kept, ⟨accepted, rfl, rfl, long, known⟩, rfl⟩
  have idle : ∀ mark ∈ players.map fun _ => false, mark = false := by simp
  have after := ((stands.everyone (wireOf packet.1)).everyone (outputOf packet.1)).carried
    (players.map talk.has) (players.map fun _ => false)
    (current := spread (.tuple []) (players.map talk.has) kept)
    (hidden := spread (.tuple []) played (resultsAt (played.count true) packet.1))
    (spread_length ..).symm (by simp [spread_length]) (by simp [spread_length, roles])
    ((valuesOf_none _ _ (levelsFrom_none idle _) (by
      simp [levelsFrom_length, spread_length, roles])).trans (valuesOf_none _ _
        (levelsFrom_none idle _) (by simp [levelsFrom_length, spread_length])).symm)
  refine ⟨accepted, _, ⟨wireOf packet.1, _, kept, known, rfl⟩, ?_, ?_⟩
  · rw [bindAll_called binding, bindAll_called readerBinding]
    exact after
  · rw [bindAll_called binding, valuesOf_bound _ _ (spread_length ..).symm,
      valuesOf_spread _ _ _ kept (levelsFrom_isSome _ _) long]
    rfl

end

end

end Demonstrandum.Source.Law
