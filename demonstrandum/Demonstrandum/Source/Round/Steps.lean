module

public import Demonstrandum.Source.Round.Callable
public import Demonstrandum.Source.Round.Reads

/-!
# The code of a round, step by step

That the code of a description is its round (`Round.Code`) is three facts, each by one induction
over the steps of the description, for every round of the class:

- the run of the verifiers is in step with the hearing of the round (`Round.runs_of_steps`), on
  the pairing of the view of the verifiers with the view of no role (`Round.runs_view`);
- the decision of the code is the decision of the round (`Round.decides_of_steps`), on the steps of
  the view of no role (`Round.decides_view`);
- at a claim of its type the round gives an output claim of its type (`Round.typed_of_steps`), on
  the same pairing (`Round.reads_view`).

This module puts them together (`Round.Code.of_cases`). What the two steps that are not plain owe
is a premise:

- of a committed message (`Round.CommittedStands`), that the step which hears it stands at a node
  whose reply is a handle of its label;
- of a row of challenges (`Round.RowFollows`), that the run of the loop draws the row and keeps the
  group in step with what everyone holds, that the decision takes the row as one entry, and that
  the type which the check gave the sequence of the loop is the type of the row.

A round that commits to nothing and has no row owes neither: the premises speak of steps that it
does not have (`Demonstrandum.Source.Round.Plain`). Of a round that has them they are premises, and
no module proves them of the whole class.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary}

/-! ## What the steps that are not plain owe -/

/-- **What a committed message owes.** The step that hears a message committed at a kind stands,
at the sizes of the run, at a node that hears a value, and the reply of the node is a handle of
the label of the message (`Round.HandlesStand`). -/
def CommittedStands (I : Interpretation v) (root : ResolvedDescription) (sizes : List Nat) :
    Prop :=
  HandlesStand I (benchOf I root sizes) (scaleOf root sizes) (publicView root).body.steps

/-- **What a row of challenges owes**, at each loop of the description that the view of no role
has as a row.

- `runs`: the run of the loop in the view of the verifiers, from values that hold what everyone
  holds, draws the row. It puts the row on the wire as one entry, and after it the verifiers hold
  what everyone holds with the row (`Round.RowRuns`).
- `decides`: the decision takes the row as one entry and holds it. It asks nothing.
- `typed`: the type that the check gives the sequence of the loop is, at the sizes of the run, the
  type of the row (`Round.RowTyped`).
- `coins`: each challenge of the row is of a coin type, in every round. -/
structure RowFollows (I : Interpretation v) (root : ResolvedDescription) (sizes : List Nat) :
    Prop where
  runs : ∀ (count : Size) (body : List Local),
    .loop count [] [] (.mk body []) ∈ (publicView root).body.steps →
    isRow (.loop count [] [] (.mk body [])) = true →
    RowRuns I root.source root.source.signature.verifiers.contains
      (placeOf I root root.source.signature.verifiers
        (sizes ++ List.range root.source.signature.roles.length))
      (scaleOf root sizes) count body
  decides : ∀ (count : Size) (body : List Local),
    .loop count [] [] (.mk body []) ∈ (publicView root).body.steps →
    isRow (.loop count [] [] (.mk body [])) = true →
    ∀ (before after held : List (Val I.carrier))
      (row : (round : Fin ((scaleOf root sizes).size count)) →
        ElAll I.carrier (rowTypes (scaleOf root sizes) count body round)),
    Local.decides (benchOf I root sizes) (.loop count [] [] (.mk body [])) []
        (.tuple (before ++ [encode I.carrier (rowType _ _) row] ++ after)) before.length held =
      pure (before.length + 1, encode I.carrier (rowType _ _) row :: held)
  typed : ∀ (count : Size) (body : List Local),
    .loop count [] [] (.mk body []) ∈ (publicView root).body.steps →
    isRow (.loop count [] [] (.mk body [])) = true →
    RowTyped root.source (scaleOf root sizes) count body
  coins : ∀ (count : Size) (body : List Local),
    .loop count [] [] (.mk body []) ∈ (publicView root).body.steps →
    isRow (.loop count [] [] (.mk body [])) = true →
    ∀ round, ∀ type ∈ rowTypes (scaleOf root sizes) count body round,
      GroundTy.isCoin v.coinType type = true

/-- The messages that steps commit to, in order: the kind of each and its static arguments. -/
def commitments : List Local → List (Key × StaticArgs)
  | [] => []
  | .hearHandle kind statics :: rest => (kind, statics) :: commitments rest
  | _ :: rest => commitments rest

end

public section

variable {v : Vocabulary} {I : Interpretation v}

/-! ## The class, taken apart -/

/-- A plain step is a step of a round. -/
theorem isStep_of_isPlainStep {step : Local} (plain : isPlainStep step = true) :
    isStep step = true := by
  cases step <;> simp_all [isStep, isPlainStep]

/-- **A round that commits to nothing and has no row is a round.** -/
theorem isRound_of_isPlain {root : ResolvedDescription} (plain : isPlain root = true) :
    isRound root = true := by
  unfold isPlain at plain
  unfold isRound
  cases viewed : root.source.view [] with
  | error _ => rw [viewed] at plain; cases plain
  | ok view =>
    rw [viewed] at plain
    simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at plain ⊢
    obtain ⟨⟨steps, keys⟩, parameters⟩ := plain
    exact ⟨⟨fun step member => isStep_of_isPlainStep (steps step member),
      fun key member => by rw [keys] at member; cases member⟩, parameters⟩

/-- The steps of a round that commits to nothing and has no row are plain. -/
theorem plain_of_isPlain {root : ResolvedDescription} (plain : isPlain root = true) :
    ∀ step ∈ (publicView root).body.steps, isPlainStep step = true := by
  unfold isPlain at plain
  unfold publicView
  cases viewed : root.source.view [] with
  | error _ => rw [viewed] at plain; cases plain
  | ok view =>
    rw [viewed] at plain
    simp only [Bool.and_eq_true, List.all_eq_true] at plain
    exact plain.1.1

/-- The decision of a round that commits to nothing and has no row may perform nothing. -/
theorem silent_of_isPlain {root : ResolvedDescription} (plain : isPlain root = true) :
    root.source.signature.decisionInterface = ⟨[], []⟩ := by
  unfold isPlain at plain
  cases viewed : root.source.view [] with
  | error _ => rw [viewed] at plain; cases plain
  | ok view =>
    rw [viewed] at plain
    simp only [Bool.and_eq_true, List.isEmpty_iff] at plain
    obtain ⟨⟨-, keys⟩, parameters⟩ := plain
    generalize root.source.signature.decisionInterface = interface at keys parameters
    obtain ⟨_, _⟩ := interface
    cases keys
    cases parameters
    rfl

/-! ## The two cases at a description -/

theorem mem_commitments {kind : Key} {statics : StaticArgs} : {steps : List Local} →
    .hearHandle kind statics ∈ steps → (kind, statics) ∈ commitments steps
  | step :: rest, member => by
    rcases List.mem_cons.mp member with rfl | later
    · exact .head _
    · have inner := mem_commitments later
      cases step <;> first | exact inner | exact .tail _ inner

/-- **The case of a committed message, of each message that the description commits to.** At a
description these are a list that computation gives. -/
theorem committedStands_of_each {root : ResolvedDescription} {sizes : List Nat}
    (each : ∀ message ∈ commitments (publicView root).body.steps, ∃ operation : Operation I,
      nodeAt (I := I) (benchOf I root sizes).environment.families (benchOf I root sizes).naturals
        [] (.ofKind message.1 .receive) message.2 = some operation ∧
      operation.reply = handleOf ((scaleOf root sizes).label message.1 message.2) ∧
      Core.hearsValue operation.declaration.key = true) :
    CommittedStands I root sizes :=
  fun kind statics member => each (kind, statics) (mem_commitments member)

/-- **A round with no row of challenges owes nothing for one.** At a description the premise is a
computation. -/
theorem rows_of_none {root : ResolvedDescription} {sizes : List Nat}
    (none : (publicView root).body.steps.all (fun step => !isRow step) = true) :
    RowFollows I root sizes where
  runs _ _ member row := absurd row (by simpa using List.all_eq_true.mp none _ member)
  decides _ _ member row := absurd row (by simpa using List.all_eq_true.mp none _ member)
  typed _ _ member row := absurd row (by simpa using List.all_eq_true.mp none _ member)
  coins _ _ member row := absurd row (by simpa using List.all_eq_true.mp none _ member)

/-! ## The decision -/

/-- **On the entries of a wire the decision fold of the steps of a round is what the round
settles**, whatever answers its queries, wherever the entries stand in a transcript. -/
theorem decidesAll_settles (known : Known I) (bench : Bench I) (scale : Scale) :
    (steps : List Local) → steps.all isStep = true →
    (∀ count body, .loop count [] [] (.mk body []) ∈ steps →
      isRow (.loop count [] [] (.mk body [])) = true →
      ∀ (before after held : List (Val I.carrier))
        (row : (round : Fin (scale.size count)) →
          ElAll I.carrier (rowTypes scale count body round)),
      Local.decides bench (.loop count [] [] (.mk body [])) []
          (.tuple (before ++ [encode I.carrier (rowType _ _) row] ++ after)) before.length held =
        pure (before.length + 1, encode I.carrier (rowType _ _) row :: held)) →
    ∀ (handles : Handles OracleLabel (Name OracleLabel))
      (values : Values I (Name OracleLabel) (wireOf scale steps))
      (before after held : List (Val I.carrier)),
    judgedBy I known (Local.decidesAll bench steps []
        (.tuple (before ++ fields byName _ handles values ++ after)) before.length held) =
      settles known bench steps held (fields byName _ handles values) >>= fun last =>
        pure ((before ++ fields byName _ handles values).length, last)
  | [], _, _, _, _, before, after, held => by
    simp [Local.decidesAll, fields, settles, wireOf]
  | step :: rest, inClass, rows, handles, values, before, after, held => by
    have split : isStep step = true ∧ rest.all isStep = true := by simpa using inClass
    have others : rest.all isStep = true := split.2
    have later := decidesAll_settles known bench scale rest others fun count body member =>
      rows count body (List.mem_cons_of_mem _ member)
    have entry (value : Val I.carrier) (more : List (Val I.carrier)) :
        entryAt (I := I) (.tuple (before ++ value :: more ++ after)) before.length =
          pure value := by
      have := entryAt_slice (I := I) before (more ++ after) value
      simpa using this
    rcases step_cases split.1 with ⟨type, rfl⟩ | ⟨type, rfl⟩ | ⟨action, rfl⟩ |
      ⟨slot, naturals, arguments, rfl⟩ | ⟨kind, statics, rfl⟩ | row
    · have taken := later handles values.2 (before ++ [encode I.carrier _ values.1]) after
        (encode I.carrier _ values.1 :: held)
      simp only [Local.decidesAll, Local.decides, fields, wireOf, settles]
      rw [entry]
      simpa using taken
    · have taken := later handles values.2 (before ++ [encode I.carrier _ values.1]) after
        (encode I.carrier _ values.1 :: held)
      simp only [Local.decidesAll, Local.decides, fields, wireOf, settles]
      rw [entry]
      simpa using taken
    · simp only [Local.decidesAll, Local.decides, wireOf, settles, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, Function.comp_apply, judgedBy_bind]
      exact bind_congr fun value => later handles values before after (value :: held)
    · simp only [Local.decidesAll, Local.decides, wireOf, settles, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, Function.comp_apply, judgedBy_bind]
      exact bind_congr fun _ => bind_congr fun _ => later handles values before after held
    · have taken := later (handles ++ [⟨scale.label kind statics, values.1⟩]) values.2
        (before ++ [handleAt (scale.label kind statics) values.1]) after
        (handleAt (scale.label kind statics) values.1 :: held)
      simp only [Local.decidesAll, Local.decides, fields, wireOf, settles]
      rw [entry]
      simpa using taken
    · obtain ⟨count, type, body, rfl, -⟩ := eq_row row
      have taken := later handles values.2 (before ++ [encode I.carrier (rowType _ _) values.1])
        after (encode I.carrier (rowType _ _) values.1 :: held)
      have read := rows count (.given type :: body) (List.mem_cons_self) row before
        (fields byName _ handles values.2 ++ after) held values.1
      simp only [Local.decidesAll, fields, wireOf, settles]
      rw [show before ++ encode I.carrier (rowType _ _) values.1 ::
          fields byName _ handles values.2 ++ after =
        before ++ [encode I.carrier (rowType _ _) values.1] ++
          (fields byName _ handles values.2 ++ after) by simp, read]
      simpa using taken

/-- The decision of a view is the decision of its steps and then the output claim among what
they leave. -/
theorem decides_view (bench : Bench I) (view : View) (claim transcript : Val I.carrier) :
    View.decides bench view claim transcript =
      Local.decidesAll bench view.body.steps [] transcript 0 [claim] >>= fun after =>
        match view.body.results with
        | output :: _ => orEnd (inScope after.2[output]?)
        | [] => exit .fault := by
  obtain ⟨start, ⟨steps, results⟩⟩ := view
  rfl

/-- **The decision of a description of the class is its round's**, on the entries of its wire,
whatever answers its queries: the second fact of `Round.Code`. A row of challenges is taken as
the case of a row says. -/
theorem decides_of_steps {root : ResolvedDescription} {sizes : List Nat}
    (sized : sizes.length = naturalsOf root) (inClass : isRound root = true)
    (rows : RowFollows I root sizes) (known : Known I) (claim : Val I.carrier)
    (values : Values I (Name OracleLabel) (wire root sizes)) :
    judgedBy I known (linkedDecision I root sizes claim (.tuple (fields byName _ [] values))) =
      outputAt I known root sizes claim (fields byName _ [] values) := by
  obtain ⟨view, viewed, shown, steps⟩ := view_of_isRound inClass
  subst shown
  rw [linkedDecision_of_view root sizes claim _ viewed sized, decides_view]
  have taken := decidesAll_settles (I := I) known (benchOf I root sizes) (scaleOf root sizes) _
    steps (fun count body member row => rows.decides count body member row) [] values [] []
    [claim]
  simp only [List.nil_append, List.append_nil, List.length_nil] at taken
  unfold outputAt
  rw [judgedBy_bind]
  refine (congrArg (· >>= _) taken).trans ?_
  rw [bind_assoc]
  refine bind_congr fun last => ?_
  rw [pure_bind]
  cases (publicView root).body.results with
  | nil => exact judgedBy_exit _
  | cons output _ =>
    cases found : last[output]? with
    | none =>
      simp only [found, inScope, orEnd, judgedBy_exit]
      rfl
    | some value =>
      simp only [found, inScope, orEnd, judgedBy_pure]
      rfl

/-! ## The run, and the type of the output claim -/

/-- The scale of a linked description at the sizes of a run is that of its bench. -/
theorem scale_bench (root : ResolvedDescription) (sizes : List Nat) :
    scaleOf root sizes =
      ⟨(benchOf I root sizes).naturals, (benchOf I root sizes).environment.families⟩ := by
  cases root
  rfl

/-- A checked description runs for its public verifiers at its sizes and an address of each role,
with the claim and no witness. -/
theorem runsAt_verifiers {root : ResolvedDescription} (typed : typedTree v root = true)
    {sizes : List Nat} (sized : sizes.length = naturalsOf root) (claim : Val I.carrier) :
    runsAt v root root.source.signature.verifiers
      (sizes ++ List.range root.source.signature.roles.length).length
      (claim :: root.source.signature.verifiers.map fun _ => (.tuple [] : Val I.carrier)).length =
        true := by
  obtain ⟨d, own, families, bindings, slots, packages, protocols⟩ := root
  have counted : sizes.length = own + d.signature.naturals := sized
  simp only [typedTree, Bool.and_eq_true] at typed
  have holds := typed.1.1.1.1.1.1.1
  show runsAt v (.mk d own families bindings slots packages protocols) d.signature.verifiers
    (sizes ++ List.range d.signature.roles.length).length
    (claim :: d.signature.verifiers.map fun _ => (.tuple [] : Val I.carrier)).length = true
  simp only [runsAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_append,
    List.length_range, List.length_cons, List.length_map]
  exact ⟨⟨⟨by omega, holds⟩, by omega⟩, by rw [RoleSet.inside_verifiers]⟩

/-- **The run of the public verifiers of a description of the class is in step with its round's
hearing**, the first fact of `Round.Code`: the two views of the description are paired from its
start (`Round.paired_root`), and the run of paired steps is in step with the hearing
(`Round.runs_view`). A committed message and a row of challenges are taken as their cases say. -/
theorem runs_of_steps (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true)
    (committed : CommittedStands I exported.description sizes)
    (rows : RowFollows I exported.description sizes) {Message : Type} (read : Reader I Message)
    (claim : Val I.carrier) :
    Hearing.InStep (fun packet values => ∃ output kept,
        packet = .tuple [.tuple (fields byName _ [] values), output, .tuple kept] ∧
        kept.length = exported.description.source.signature.verifiers.length ∧
        ∀ known result, outputAt I known exported.description sizes claim
          (fields byName _ [] values) = pure result → output = result)
      (hearingOfBy I read (exported.verifiersRun I sizes claim))
      (hears (Reading.names read) byName (benchOf I exported.description sizes)
        (scaleOf exported.description sizes) (publicView exported.description).body.steps []
        [claim]) := by
  obtain ⟨mine, last, after, later, joint, own, shown, results, kept, others, viewed, paired,
    resultsMine, positionMine, keptMine, resultsTheirs, positionTheirs, -⟩ :=
    paired_root exported.supported inClass
  obtain ⟨bindings, fits⟩ := fits_root (I := I) exported.supported.1 sized
  obtain ⟨environment, naturals⟩ := place_bench (I := I) sized
    exported.description.source.signature.verifiers
    (List.range exported.description.source.signature.roles.length)
  have view := runs_view environment naturals (scale_bench exported.description sizes) fits
    (fun _ _ found silent _ filled => quiet_slot exported.supported.1 sizes found silent filled)
    read paired resultsMine positionMine keptMine positionTheirs
    (passive_root exported.supported viewed) committed
    (fun count body member row => rows.runs count body member row) claim
  show Hearing.InStep _ (hearingOfBy I read (exported.description.run I _ _ _)) _
  rw [run_of_view exported.description _ _ _ viewed
    (runsAt_verifiers exported.supported.1 sized claim)]
  refine view.weaken fun packet values ends => ?_
  obtain ⟨output, found, shape, counted, decided⟩ := ends
  refine ⟨output, found, shape, counted, fun known result given => decided known result ?_⟩
  unfold outputAt at given
  rw [resultsTheirs] at given
  exact given

/-- **At a claim of its type a description of the class gives an output claim of its type**, the
third fact of `Round.Code`: what everyone holds reads at the types that the check gave it, step by
step (`Round.reads_view`). A row of challenges is of the type that its case says. -/
theorem typed_of_steps (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true)
    (rows : RowFollows I exported.description sizes) (known : Known I)
    (claim : El I.carrier (claimType exported.description sizes))
    (values : Values I (Name OracleLabel) (wire exported.description sizes))
    (output : Val I.carrier)
    (given : outputAt I known exported.description sizes (encode I.carrier _ claim)
      (fields byName _ [] values) = pure output) :
    ∃ result, output = encode I.carrier (outputType exported.description sizes) result := by
  obtain ⟨mine, last, after, later, joint, own, shown, results, kept, others, -, paired, -, -, -,
    resultsTheirs, positionTheirs, matched⟩ := paired_root exported.supported inClass
  obtain ⟨bindings, fits⟩ := fits_root (I := I) exported.supported.1 sized
  unfold outputAt at given
  rw [resultsTheirs] at given
  exact reads_view (scale_bench exported.description sizes) fits
    (fun _ _ found silent _ filled => quiet_slot exported.supported.1 sizes found silent filled)
    known paired positionTheirs matched
    (fun count body member row => rows.typed count body member row) claim values output given

/-- **The code of a description of the class is its round**, where a committed message and a row
of challenges are as their cases say. -/
theorem Code.of_cases (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true)
    (committed : CommittedStands I exported.description sizes)
    (rows : RowFollows I exported.description sizes) : Code I exported sizes where
  runs read claim := runs_of_steps exported sized inClass committed rows read claim
  decides := decides_of_steps sized inClass rows
  typed := typed_of_steps exported sized inClass rows

/-! ## What a caller asks -/

/-- **How the round of a description of the class starts**: as its first steps say. -/
theorem opens_of_cases (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true)
    (rows : RowFollows I exported.description sizes) {Message : Type} (read : Reader I Message)
    (claim : Val I.carrier) :
    Opens (scaleOf exported.description sizes) (publicView exported.description).body.steps
      (hears (Reading.names read) byName (benchOf I exported.description sizes)
        (scaleOf exported.description sizes) (publicView exported.description).body.steps []
        [claim]) := by
  obtain ⟨view, viewed, shown, steps⟩ := view_of_isRound inClass
  refine opens_hears _ (shown ▸ steps) (fun _ member => isCoin_of_given I exported sized member)
    (fun count body member => rows.coins count body member ?_) [] [claim]
  have step := List.all_eq_true.mp (shown ▸ steps) _ member
  simpa [isStep, isPlainStep] using step

/-- **What a caller asks of a description of the class at a claim**, at a keeping of the run that
a reader of the round has: where a committed message and a row of challenges are as their cases
say, and the decision of the round asks nothing that what stands behind its handles does not
answer. -/
theorem callableAt_of_cases {At : OracleLabel → Type} {Message Inner Kept : Type}
    (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true)
    (handles : CommittedStands I exported.description sizes)
    (rows : RowFollows I exported.description sizes) {read : Reader I Inner}
    {keeping : Keeping I Inner Message Kept} {reading : Reading I Message At}
    {behind : Behind I At} {stands : Kept → Handles OracleLabel At → Prop}
    (keeps : Keeps read keeping reading behind stands) {claim : Val I.carrier × Kept}
    {before : Handles OracleLabel At} (stood : stands claim.2 before)
    (settles : ∀ values : Values I At (wire exported.description sizes),
      Settled (outputAt I (behind.answers (committed _ before values)) exported.description sizes
        claim.1 (fields behind.name _ before values))) :
    exported.CallableAt I read keeping sizes claim :=
  (Code.of_cases exported sized inClass handles rows).callableAt_keeping sized keeps stood
    (opens_of_cases exported sized inClass rows read claim.1) settles

end

end Demonstrandum.Source.Round
