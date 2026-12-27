module

public import Demonstrandum.Source.Round.Callable
public import Demonstrandum.Source.Round.Reads

/-!
# The code of a round, step by step

**The code of a description of the class is its round** (`Round.Code.of_round`), at every size and
with no other premise. That is three facts, each by an induction over the steps of the description
in which a row of challenges is one step:

- the run of the verifiers is in step with the hearing of the round (`Round.runs_of_steps`), on
  the pairing of the view of the verifiers with the view of no role (`Round.runs_view`);
- the decision of the code is the decision of the round (`Round.decides_of_steps`), on the steps of
  the view of no role (`Round.decides_view`);
- at a claim of its type the round gives an output claim of its type (`Round.typed_of_steps`), on
  the same pairing (`Round.reads_view`).

What the steps that are not plain need, the check of the description gives. A committed message is
heard at a node whose reply is a handle of its label, since the check passed the statement that
sends it (`nodeAt_of_sent`). A row of challenges comes apart into its rounds, which the pairing
takes like the steps of the description (`Demonstrandum.Source.Round.Row`).

What a caller asks of such a description follows (`Round.callableAt_of_round`), at a keeping of the
run that a reader of the round has (`Round.Keeps`): how its round starts (`Round.opens_of_round`)
follows from the class, and that its decision asks nothing that is not kept is what the caller says
of the claim and of its keeping.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v}

/-! ## The class, taken apart -/

/-- A plain step is a step of a round. -/
theorem isStep_of_isPlainStep {step : Local} (plain : isPlainStep step = true) :
    isStep step = true := by
  cases step <;> simp_all [isStep, isPlainStep]

/-- **A round that commits to nothing and has no row is a round.** Its verifiers read no sequence:
they would do so in a loop, and no view of the description has one. -/
theorem isRound_of_isPlain {root : ResolvedDescription} (plain : isPlain root = true) :
    isRound root = true := by
  unfold isPlain at plain
  unfold isRound
  cases viewed : root.source.view [] with
  | error _ => rw [viewed] at plain; cases plain
  | ok view =>
    rw [viewed] at plain
    simp only [Bool.and_eq_true, List.isEmpty_iff] at plain ⊢
    obtain ⟨⟨steps, keys⟩, parameters⟩ := plain
    have steps := List.all_eq_true.mp steps
    refine ⟨⟨⟨List.all_eq_true.mpr fun step member => isStep_of_isPlainStep (steps step member),
      by rw [keys]; rfl⟩, parameters⟩, ?_⟩
    unfold verifiersView
    cases viewedMine : root.source.view root.source.signature.verifiers with
    | error _ => rfl
    | ok mine =>
      exact readsNothing_of_loopless viewedMine viewed fun _ _ _ _ member =>
        nomatch steps _ member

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

/-! ## The decision -/

/-- The scale of a linked description at the sizes of a run is that of its bench. -/
theorem scale_bench (root : ResolvedDescription) (sizes : List Nat) :
    scaleOf root sizes =
      ⟨(benchOf I root sizes).naturals, (benchOf I root sizes).environment.families⟩ := by
  cases root
  rfl

/-- **On the entries of a wire the decision fold of the steps of a round is what the round
settles**, whatever answers its queries, wherever the entries stand in a transcript, where the
count of every row is in scope. -/
theorem decidesAll_settles (known : Known I) (bench : Bench I) (scale : Scale) :
    (steps : List Local) → steps.all isStep = true →
    (∀ count body, .loop count [] [] (.mk body []) ∈ steps →
      sized bench.naturals [] count = .ok (scale.size count)) →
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
      have read := decides_row known (rows count (.given type :: body) List.mem_cons_self)
        (challenges_of_row row) before (fields byName _ handles values.2 ++ after) held values.1
      simp only [Local.decidesAll, fields, wireOf, settles, judgedBy_bind]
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
whatever answers its queries: the second fact of `Round.Code`. -/
theorem decides_of_steps {root : ResolvedDescription} (typed : typedTree v root = true)
    {sizes : List Nat} (sized : sizes.length = naturalsOf root) (inClass : isRound root = true)
    (known : Known I) (claim : Val I.carrier)
    (values : Values I (Name OracleLabel) (wire root sizes)) :
    judgedBy I known (linkedDecision I root sizes claim (.tuple (fields byName _ [] values))) =
      outputAt I known root sizes claim (fields byName _ [] values) := by
  obtain ⟨view, viewed, shown, steps⟩ := view_of_isRound inClass
  subst shown
  rw [linkedDecision_of_view root sizes claim _ viewed sized, decides_view]
  have taken := decidesAll_settles (I := I) known (benchOf I root sizes) (scaleOf root sizes) _
    steps (fun count body member => by
      rw [scale_bench (I := I)]
      exact (loops_stand (I := I) typed viewed sized member).1) [] values [] [] [claim]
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
(`Round.runs_view`). -/
theorem runs_of_steps (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true) {Message : Type} (read : Reader I Message)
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
    (passive_root exported.supported viewed) (readsNothing_of_isRound inClass viewed) claim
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
step (`Round.reads_view`). -/
theorem typed_of_steps (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true) (known : Known I)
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
    known paired positionTheirs matched claim values output given

/-- **The code of a description of the class is its round**, at every size. -/
theorem Code.of_round (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true) : Code I exported sizes where
  runs read claim := runs_of_steps exported sized inClass read claim
  decides := decides_of_steps exported.supported.1 sized inClass
  typed := typed_of_steps exported sized inClass

/-! ## What a caller asks -/

/-- **How the round of a description of the class starts**: as its first steps say. -/
theorem opens_of_round (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true) {Message : Type} (read : Reader I Message)
    (claim : Val I.carrier) :
    Opens (scaleOf exported.description sizes) (publicView exported.description).body.steps
      (hears (Reading.names read) byName (benchOf I exported.description sizes)
        (scaleOf exported.description sizes) (publicView exported.description).body.steps []
        [claim]) := by
  obtain ⟨view, viewed, shown, steps⟩ := view_of_isRound inClass
  exact opens_hears _ (shown ▸ steps) (fun _ member => isCoin_of_given I exported sized member)
    (fun _ _ member => isCoin_of_row I exported sized member) [] [claim]

/-- **What a caller asks of a description of the class at a claim**, at a keeping of the run that
a reader of the round has: where the decision of the round asks nothing that what stands behind its
handles does not answer. -/
theorem callableAt_of_round {At : OracleLabel → Type} {Message Inner Kept : Type}
    (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true) {read : Reader I Inner}
    {keeping : Keeping I Inner Message Kept} {reading : Reading I Message At}
    {behind : Behind I At} {stands : Kept → Handles OracleLabel At → Prop}
    (keeps : Keeps read keeping reading behind stands) {claim : Val I.carrier × Kept}
    {before : Handles OracleLabel At} (stood : stands claim.2 before)
    (settles : ∀ values : Values I At (wire exported.description sizes),
      Settled (outputAt I (behind.answers (committed _ before values)) exported.description sizes
        claim.1 (fields behind.name _ before values))) :
    exported.CallableAt I read keeping sizes claim :=
  (Code.of_round exported sized inClass).callableAt_keeping sized keeps stood
    (opens_of_round exported sized inClass read claim.1) settles

end

end Demonstrandum.Source.Round
