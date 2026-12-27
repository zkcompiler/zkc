module

public import Demonstrandum.Source.Round.Prover
public import Demonstrandum.Source.Round.Says
import Demonstrandum.Bridge.Line.Sampled

/-!
# The speaking roles of a round are its prover

The speaking roles of a round, where what they do is of the class (`Round.isSpoken`), are the prover
of the round at every size (`Round.Prover.of_round`): where the round completes, their run passes
the round, at every writing that writes the entries of the wire, at every tape of samples, at every
list of addresses as long as the roles and whatever answers an operation of the group's own; and a
group that asks no sample is itself at every tape. So an author of a round says that it completes,
and nothing of the program that the description gives of its prover.

**The author's part** follows the steps of the speaking roles (`Round.completesFrom`), and **the
round** is read off the view of no role. `Round.says_paired` carries the one to the other, by one
induction on the pairing of the two views (`Round.Paired`):

- a value said is heard, a challenge awaited is given, a row of them is given round by round, and a
  computation of everyone gives where the round computes it the value that the author says;
- a message committed is heard as the handle that the group holds after it, since the writing gives
  the group the name under which the round reads the message;
- a step of a role's own puts nothing on the wire, and the round has no step there;
- at a told check the run of the group does nothing. What the author says of the check is said of
  the payloads committed before it, and the decision of the round, which is taken at the end, finds
  the same with all that is committed (`Round.Writing.grows`).

The induction carries that the group holds what everyone holds (`Round.Aligned`), and that what
the group holds reads at the types that the check of the description gave it. At the start the
group holds the claim and a witness of each of its roles. At the end the output claim that the
author names is the one that the decision of the round settles on, since the two views yield it at
their positions of one value of the joint environment.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary}

/-- **What the run of the steps of a group that speaks ends with, beside the values of the
round.** The wire of the run is the entries of the values, and what the author says of the end holds
of what the group holds there. The decision of the round, with its queries answered by all that is
committed at the end, settles on values that the group holds. -/
def SaysEnds {I : Interpretation v} {Message : Type} {At : OracleLabel → Type}
    (writing : Writing I Message At) (bench : Bench I) (scale : Scale) (steps : List Local)
    (before : Handles OracleLabel At) (shown : List (Val I.carrier)) (after later : GroupLevels)
    (ends : List (Val I.carrier) → Prop) (values : Values I At (wireOf scale steps))
    (ended : Held I) : Prop :=
  ended.2 = fields writing.behind.name _ before values ∧ ends ended.1 ∧
    ∃ final, Aligned after ended.1 later final ∧
      settles (writing.behind.answers (committed _ before values)) bench steps shown
        (fields writing.behind.name _ before values) = pure final

end

public section

variable {v : Vocabulary} {I : Interpretation v}

/-! ## The decision at a computation and at a told check -/

/-- The fold of a decision goes on at the value of a computation of everyone. -/
theorem settles_shared {known : Known I} {bench : Bench I} {action : Action} {rest : List Local}
    {held entries : List (Val I.carrier)} {value : Val I.carrier}
    (gives : actionMeaning bench [] held action = pure value) :
    settles known bench (.shared action :: rest) held entries =
      settles known bench rest (value :: held) entries := by
  have unfolded : settles known bench (.shared action :: rest) held entries =
      judgedBy I known (actionMeaning bench [] held action) >>= fun value =>
        settles known bench rest (value :: held) entries := by
    cases entries <;> rfl
  rw [unfolded, gives, judgedBy_pure, pure_bind]

/-- The fold of a decision goes on after a told check that gives true. -/
theorem settles_told {known : Known I} {bench : Bench I} {slot : Nat} {naturals : List Size}
    {arguments : List Nat} {rest : List Local} {held entries : List (Val I.carrier)}
    (gives : valueOf I known (callMeaning bench.environment bench.naturals [] held slot naturals
      arguments) = some (.bool true)) :
    settles known bench (.check slot naturals arguments :: rest) held entries =
      settles known bench rest held entries := by
  have unfolded : settles known bench (.check slot naturals arguments :: rest) held entries =
      judgedBy I known (callMeaning bench.environment bench.naturals [] held slot naturals
        arguments >>= checked) >>= fun _ => settles known bench rest held entries := by
    cases entries <;> rfl
  rw [unfolded, judgedBy_bind, valueOf_eq_some.mp gives, pure_bind,
    show checked (.bool true : Val I.carrier) = (pure () : Process I Unit) from rfl,
    judgedBy_pure, pure_bind]

/-- What a process gives where queries are answered it gives where more of them are. -/
theorem valueOf_grown {known more : Known I} (grows : known.Grows more)
    {process : Process I (Val I.carrier)} {value : Val I.carrier}
    (gives : valueOf I known process = some value) : valueOf I more process = some value := by
  rw [valueOf_eq_some] at gives ⊢
  rw [judgedBy_mono grows (by rw [gives]; exact nofun), gives]

/-! ## The author's part at a step -/

/-- What the author owes of a computation or a call, of everyone or of a role's own: a value, and
what the steps after it owe with that value held. -/
theorem completes_acted {bench : Bench I} {scale : Scale} {own : Action} {rest : List Local}
    {kept : Handles OracleLabel (PayloadOf I)} {held : List (Val I.carrier)}
    {ends : List (Val I.carrier) → Prop}
    (owed : completesFrom I bench scale (.own own :: rest) kept held ends) :
    ∃ value, valueOf I (nothingKnown I) (acted bench held own) = some value ∧
      completesFrom I bench scale rest kept (value :: held) ends := by
  cases own with
  | compute type value =>
    simp only [completesFrom] at owed
    split at owed
    · rename_i computed found
      refine ⟨computed, ?_, owed⟩
      show valueOf I _ (orEnd (evalExpression I bench.environment bench.naturals [] held value)) = _
      rw [found]
      exact valueOf_pure _ _
    · exact owed.elim
  | call type slot naturals arguments => exact owed

/-- A computation of everyone owes what one of a role's own does. -/
theorem completes_shared {bench : Bench I} {scale : Scale} {own : Action} {rest : List Local}
    {kept : Handles OracleLabel (PayloadOf I)} {held : List (Val I.carrier)}
    {ends : List (Val I.carrier) → Prop} :
    completesFrom I bench scale (.shared own :: rest) kept held ends =
      completesFrom I bench scale (.own own :: rest) kept held ends := by
  cases own <;> rfl

/-- **An action of a role's own, in the class, performs nothing**: it is a value or an end, at all
that the roles may hold. A call is of a slot that performs nothing. -/
theorem own_quiet {bench : Bench I} {slots : List Signature}
    (quiet : ∀ (slot : Nat) (declared : Signature), slots[slot]? = some declared →
      declared.interface = ⟨[], []⟩ → ∀ filler, bench.environment.slots[slot]? = some filler →
      ∀ sizes values, ∃ outcome, filler sizes values = orEnd outcome) {own : Action}
    (spoken : isSpokenStep slots (.own own) = true) (held : List (Val I.carrier)) :
    ∃ outcome, actionMeaning bench [] held own = orEnd outcome := by
  cases own with
  | compute type value => exact ⟨_, rfl⟩
  | call type slot sizes arguments =>
    simp only [isSpokenStep] at spoken
    cases found : slots[slot]? with
    | none => simp [found] at spoken
    | some declared =>
      have silent : declared.interface = ⟨[], []⟩ := by
        simp only [found, Option.map_some, Option.getD_some, Bool.and_eq_true,
          List.isEmpty_iff] at spoken
        obtain ⟨keys, parameters⟩ := spoken
        cases which : declared.interface
        simp_all
      exact quiet_call (quiet slot declared found silent) _ _ _ _ _

/-! ## A change of what a run returns -/

variable [∀ type, SampleableType (CoinOf I type)] {Message : Type} {At : OracleLabel → Type}

/-- A bound on a run at a writing through a change of what the run returns. -/
theorem says_map (writing : Writing I Message At) {α β Transcript : Type}
    {answer : QueryImpl (signature I) (OptionT ProbComp)}
    {hearing : Hearing Message (CoinTypeOf v) (CoinOf I) Transcript} {tape : Tape I} {count : Nat}
    {process : Process I α} {change : α → β} {good : Transcript → β → Prop} {error : ENNReal}
    (bound : FailsAtMost answer uniformly hearing (writing.run tape process count)
      (fun transcript ended => good transcript (change ended.1)) error) :
    FailsAtMost answer uniformly hearing (writing.run tape (change <$> process) count)
      (fun transcript ended => good transcript ended.1) error := by
  rw [writing.run_map]
  exact bound.mapResult fun ended : α × Nat => (change ended.1, ended.2)

/-! ## The induction -/

/-- **The run of the steps of a group that speaks passes the round**, over paired steps, at every
writing that writes the entries of the wire and at every tape: from where the author's part owes
them (`Round.completesFrom`), after the messages committed before, with what the group holds aligned
with what everyone holds and read at the types of the joint environment. -/
theorem says_paired {d : Description} {speaking : Nat → Bool} {place : LocalPlace I}
    {bench : Bench I} {scale : Scale} (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals)
    (scaled : scale = ⟨bench.naturals, bench.environment.families⟩)
    {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    (quiet : ∀ (slot : Nat) (declared : Signature), d.slots[slot]? = some declared →
      declared.interface = ⟨[], []⟩ → ∀ filler, bench.environment.slots[slot]? = some filler →
      ∀ sizes values, ∃ outcome, filler sizes values = orEnd outcome)
    (writing : Writing I Message At) (answer : QueryImpl (signature I) (OptionT ProbComp))
    {ends : List (Val I.carrier) → Prop} {context last : List Bound}
    {names everyone after later : GroupLevels} {mine theirs : List Local}
    (paired : Paired d speaking 0 context names everyone mine theirs last after later) :
    mine.all (isSpokenStep d.slots) = true → theirs.all isStep = true →
    (∀ entry ∈ wireOf scale theirs, writing.Writes entry) →
    ∀ (types : List Ty) (held shown : List (Val I.carrier)) (before : Handles OracleLabel At)
      (tape : Tape I),
    Aligned names held everyone shown →
    Aligned (wholeLevels (context.map (·.type)).length) (context.map (·.type)) names types →
    ReadsAll I (groundAll bench.naturals bench.environment.families [] types) held →
    completesFrom I bench scale mine (writing.payloads before) held ends →
    FailsAtMost answer uniformly
      (hears writing.reading writing.behind.name bench scale theirs before shown)
      (writing.run tape (Local.runs place mine [] held) (writing.payloads before).length)
      (fun values ended =>
        SaysEnds writing bench scale theirs before shown after later ends values ended.1) 0 := by
  subst scaled
  induction paired with
  | done =>
    intro _ _ _ types held shown before tape aligned _ _ owed
    rw [show Local.runs place [] [] held = pure (held, []) from rfl, writing.run_pure]
    exact speaks_done ⟨rfl, owed, shown, aligned, rfl⟩
  | hidden binds unheld unseen _ ih =>
    intro spoken inClass writes types held shown before tape aligned typed reads owed
    refine ih spoken inClass writes types held shown before tape
      (aligned.skipAll _ binds unheld unseen) ?_ reads owed
    rw [List.map_append]
    exact typed.wholeSkip _ (·.type) binds unheld
  | said => intro _ _ _ _ _ _ _ _ _ _ _ owed; exact owed.elim
  | committed => intro _ _ _ _ _ _ _ _ _ _ _ owed; exact owed.elim
  | drawn => intro _ _ _ _ _ _ _ _ _ _ _ owed; exact owed.elim
  | @computed context last names everyone after later mine theirs task own shownAs type typedHere
      viewed shownView _ ih =>
    intro spoken inClass writes types held shown before tape aligned typed reads owed
    simp only [List.all_cons, Bool.and_eq_true] at spoken inClass
    obtain ⟨value, gives, owed⟩ := completes_acted (completes_shared ▸ owed)
    obtain ⟨outcome, quietly⟩ : ∃ outcome, actionMeaning bench [] held own = orEnd outcome := by
      cases own with
      | compute type value => exact ⟨_, rfl⟩
      | call type slot sizes arguments =>
        obtain ⟨declared, found, silent⟩ := shared_reads (has := speaking) task typedHere viewed
        exact quiet_call (quiet slot declared found silent) _ _ _ _ _
    have here := pure_of_quiet quietly gives
    have there : actionMeaning bench [] shown shownAs = pure value :=
      (actionMeaning_renamed bench [] (fun _ _ _ => aligned.position) task viewed
        shownView).symm.trans here
    rw [shared_run environment naturals here]
    refine speaks_shared (by rw [← actionMeaning_eq, there]; exact valueOf_pure _ _) ?_
    refine says_map writing ((ih spoken.2 inClass.2 writes (type :: types) (value :: held)
      (value :: shown) before tape (aligned.push value) (typed.wholePush type)
      ((readsAll_cons I).mpr ⟨acted_reads fits typedHere viewed typed reads here, reads⟩)
      owed).mono ?_ le_rfl)
    rintro path values ended - ⟨wire, ended', final, alignedFinal, settled⟩
    exact ⟨wire, ended', final, alignedFinal, (settles_shared there).trans settled⟩
  | @told context last names everyone after later mine theirs check sizes joint own shownAs
      viewed shownView _ ih =>
    intro spoken inClass writes types held shown before tape aligned typed reads owed
    simp only [List.all_cons, Bool.and_eq_true] at spoken inClass
    obtain ⟨gives, owed⟩ := owed
    have there : valueOf I (writing.behind.answers before) (callMeaning bench.environment
        bench.naturals [] shown check sizes shownAs) = some (.bool true) := by
      rw [writing.answers, ← callMeaning_renamed bench.environment bench.naturals []
        (fun _ _ _ => aligned.position) check sizes viewed shownView, callMeaning_eq]
      exact gives
    have run : Local.runs place (.check check sizes own :: mine) [] held =
        (fun others : Held I => (others.1, others.2)) <$> Local.runs place mine [] held := by
      show pure (held, []) >>= _ = _
      rw [pure_bind]
      rfl
    rw [run]
    refine speaks_check (says_map writing ((ih spoken.2 inClass.2 writes types held shown before
      tape aligned typed reads owed).mono ?_ le_rfl))
    rintro path values ended - ⟨wire, ended', final, alignedFinal, settled⟩
    exact ⟨wire, ended', final, alignedFinal,
      (settles_told (valueOf_grown (writing.grows _ before values) there)).trans settled⟩
  | @row context last names everyone after later mine theirs step node loop count body middle
      between typedHere viewed shownAs isRowHere _ ih =>
    intro spoken inClass writes types held shown before tape aligned typed reads owed
    simp only [List.all_cons, Bool.and_eq_true] at spoken inClass
    obtain ⟨rfl, grounded, apart⟩ := rounds_of_given typedHere viewed shownAs isRowHere
      fun _ _ _ _ same => by
        subst same
        simpa [isSpokenStep, isSample] using spoken.1
    obtain ⟨carried, binds, stand⟩ := row_binds typedHere shownAs isRowHere
    obtain ⟨unheld, stands⟩ := stand viewed
    rw [hears_row]
    refine row_awaited writing answer tape _ environment naturals rfl fits apart.sized
      (challenges_of_row isRowHere) grounded mine held fun row => ?_
    refine says_map writing (((ih spoken.2 inClass.2
      (fun entry member => writes entry (.tail _ member))
      (.sequence (.tuple (Local.wires body)) count :: types)
      (encode I.carrier (rowType _ _) row :: held) (encode I.carrier (rowType _ _) row :: shown)
      before tape (apart.after aligned _ [] rfl) ?_ ((readsAll_cons I).mpr ⟨?_, reads⟩)
      (owed row)).map fun values => (row, values)).mono ?_ le_rfl)
    · rw [binds, stands, List.cons_append, List.map_cons, List.map_append]
      exact (typed.wholeSkip _ (·.type) carried unheld).wholePush _
    · show Demonstrandum.Reads I ((⟨bench.naturals, bench.environment.families⟩ :
        Scale).type [] (.sequence (.tuple (Local.wires body)) count)) _
      rw [type_row _ _ (challenges_of_row isRowHere)]
      exact reads_encode I (rowType _ _) row
    · rintro path _ ended - ⟨values, rfl, wire, ended', final, alignedFinal, settled⟩
      exact ⟨congrArg (_ :: ·) wire, ended', final, alignedFinal, settled⟩
  | @spoken context last names everyone after later mine theirs type allowed joint position
      checked viewed _ ih =>
    intro spoken inClass writes types held shown before tape aligned typed reads owed
    simp only [List.all_cons, Bool.and_eq_true] at spoken inClass
    obtain ⟨value, there, run⟩ := said_run environment naturals fits checked viewed typed reads
      (writes _ (.head _))
    simp only [completesFrom, there] at owed
    obtain ⟨message, read, same⟩ := run mine tape (writing.payloads before).length
    rw [same]
    refine speaks_hear read (says_map writing ((ih spoken.2 inClass.2
      (fun entry member => writes entry (.tail _ member)) (type :: types)
      (encode I.carrier _ value :: held) (encode I.carrier _ value :: shown) before tape
      (aligned.push _) (typed.wholePush type)
      ((readsAll_cons I).mpr ⟨reads_encode I _ value, reads⟩) owed).mono ?_ le_rfl))
    rintro path values ended - ⟨wire, ended', final, alignedFinal, settled⟩
    exact ⟨congrArg (_ :: ·) wire, ended', final, alignedFinal, settled⟩
  | @pledged context last names everyone after later mine theirs kind statics allowed joint position
      checked viewed _ ih =>
    intro spoken inClass writes types held shown before tape aligned typed reads owed
    simp only [List.all_cons, Bool.and_eq_true] at spoken inClass
    obtain ⟨payload, there, owed⟩ := owed
    obtain ⟨message, stood, heard, named, more, run⟩ := pledged_run environment naturals rfl fits
      checked viewed typed reads there (writes _ (.head _)) before
    rw [← named, ← more] at owed
    rw [run mine tape]
    have handled : ReadsAll I (groundAll bench.naturals bench.environment.families []
        (.handle kind statics.naturals statics.families :: types))
        (handleAt ((⟨bench.naturals, bench.environment.families⟩ : Scale).label kind statics)
          (writing.behind.name before _ stood) :: held) :=
      (readsAll_cons I).mpr ⟨(reads_handle I).mpr ⟨_, rfl⟩, reads⟩
    refine speaks_hearHandle heard ?_
    refine says_map writing ((ih spoken.2 inClass.2
      (fun entry member => writes entry (.tail _ member)) _ _ _ _ tape (aligned.push _)
      (typed.wholePush _) handled owed).mono ?_ le_rfl)
    rintro path values ended - ⟨wire, ended', final, alignedFinal, settled⟩
    exact ⟨congrArg (_ :: ·) wire, ended', final, alignedFinal, settled⟩
  | @given context last names everyone after later mine theirs type grounded _ ih =>
    intro spoken inClass writes types held shown before tape aligned typed reads owed
    simp only [List.all_cons, Bool.and_eq_true] at spoken inClass
    obtain ⟨coin, run⟩ := given_run environment naturals fits [] grounded held
    have gives := run writing mine pure tape (writing.payloads before).length
    simp only [bind_pure] at gives
    rw [gives]
    refine speaks_given coin fun value => ?_
    refine says_map writing
      ((ih spoken.2 inClass.2 (fun entry member => writes entry (.tail _ member)) (type :: types)
      (encode I.carrier _ value :: held) (encode I.carrier _ value :: shown) before tape
      (aligned.push _) (typed.wholePush type)
      ((readsAll_cons I).mpr ⟨reads_encode I _ value, reads⟩) (owed value)).mono ?_ le_rfl)
    rintro path values ended - ⟨wire, ended', final, alignedFinal, settled⟩
    exact ⟨congrArg (_ :: ·) wire, ended', final, alignedFinal, settled⟩
  | @kept context last names everyone after later mine theirs role effects task own type typedHere
      viewed _ ih =>
    intro spoken inClass writes types held shown before tape aligned typed reads owed
    simp only [List.all_cons, Bool.and_eq_true] at spoken
    obtain ⟨value, gives, owed⟩ := completes_acted owed
    obtain ⟨outcome, quietly⟩ := own_quiet quiet spoken.1 held
    have here := pure_of_quiet quietly gives
    rw [own_run environment naturals here]
    exact says_map writing (ih spoken.2 inClass writes (type :: types) (value :: held) shown before
      tape (aligned.keep value) (typed.wholePush type) ((readsAll_cons I).mpr
        ⟨acted_reads fits typedHere viewed typed reads here, reads⟩) owed)
  | @performed context last names everyone after later mine theirs role allowed type key statics
      joint own checked viewed _ ih =>
    intro spoken inClass writes types held shown before tape aligned typed reads owed
    simp only [List.all_cons, Bool.and_eq_true] at spoken
    have isKey : key = Core.sample.key := by
      have inside := spoken.1
      simp only [isSpokenStep, isSample, isRow, Bool.or_false, beq_iff_eq] at inside
      exact inside
    subst isKey
    obtain ⟨value, run⟩ := sampled_run environment naturals fits checked viewed typed reads tape
    rw [run writing mine]
    exact says_map writing (ih spoken.2 inClass writes (type :: types)
      (encode I.carrier _ value :: held) shown before tape.rest (aligned.keep _)
      (typed.wholePush type) ((readsAll_cons I).mpr ⟨reads_encode I _ value, reads⟩) (owed value))

end

public section

variable {v : Vocabulary} {I : Interpretation v}

/-! ## The speaking roles of a description -/

/-- The pairing takes the steps of the speaking roles. -/
theorem taken_of_spoken {slots : List Signature} {steps : List Local}
    (spoken : steps.all (isSpokenStep slots) = true) : steps.all isTaken = true := by
  simp only [List.all_eq_true] at spoken ⊢
  intro step member
  have here := spoken step member
  cases step with
  | sendTo | receiveFrom | pass | branch => cases here
  | _ => rfl

/-- The speaking roles of the class have a view, whose steps are of the class. -/
theorem view_of_isSpoken {root : ResolvedDescription} (spoken : isSpoken root = true) :
    ∃ view, root.source.view (speakers root) = .ok view ∧ speakingView root = view ∧
      view.body.steps.all (isSpokenStep root.source.slots) = true := by
  unfold isSpoken at spoken
  unfold speakingView
  cases viewed : root.source.view (speakers root) with
  | error _ => rw [viewed] at spoken; cases spoken
  | ok view =>
    rw [viewed] at spoken
    exact ⟨view, rfl, rfl, spoken⟩

/-- The records of a signature at the positions of the speaking roles are the roles that speak. -/
theorem speaking_records (root : ResolvedDescription) :
    (root.source.signature.roles.zipIdx.filter fun entry =>
      (speakers root).contains entry.2).map (·.1) = speakingRoles root := by
  have same : ∀ entry ∈ root.source.signature.roles.zipIdx,
      (speakers root).contains entry.2 = !entry.1.publicVerifier := by
    rintro ⟨record, role⟩ member
    obtain ⟨within, same⟩ :=
      List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp member)
    simp [speakers, within, show root.source.signature.roles[role] = record from same]
  rw [List.filter_congr same]
  unfold speakingRoles
  conv_rhs => rw [← List.zipIdx_map_fst 0 root.source.signature.roles, List.filter_map]
  rfl

/-- The roles inside a group of a signature are its records at the positions of the group. -/
theorem inside_records (signature : DescriptionSignature) (group : List Nat) :
    (RoleSet.of signature group).inside signature =
      (signature.roles.zipIdx.filter fun entry => group.contains entry.2).map (·.1) := by
  simp only [RoleSet.inside, RoleSet.records, List.filter_map, List.map_map]
  refine congrArg (List.map _) (List.filter_congr ?_)
  rintro ⟨record, role⟩ member
  have within : role < signature.roles.length :=
    (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp member)).1
  simp [RoleSet.has, RoleSet.of, within]

/-- A checked description runs for its speaking roles at its sizes and an address of each role,
with the claim and a witness of each speaking role. -/
theorem runsAt_speakers {root : ResolvedDescription} (typed : typedTree v root = true)
    {sizes addresses : List Nat} (sized : sizes.length = naturalsOf root)
    (counted : addresses.length = root.source.signature.roles.length)
    {witnesses : List (Val I.carrier)} (claim : Val I.carrier)
    (witnessed : witnesses.length = (speakingRoles root).length) :
    runsAt v root (speakers root) (sizes ++ addresses).length (claim :: witnesses).length =
      true := by
  have inside : ((RoleSet.of root.source.signature (speakers root)).inside
      root.source.signature).length = witnesses.length := by
    rw [inside_records, speaking_records, witnessed]
  obtain ⟨d, own, families, bindings, slots, packages, protocols⟩ := root
  have sizedAs : sizes.length = own + d.signature.naturals := sized
  have countedAs : addresses.length = d.signature.roles.length := counted
  simp only [typedTree, Bool.and_eq_true] at typed
  have holds := typed.1.1.1.1.1.1.1
  simp only [runsAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_append,
    List.length_cons]
  exact ⟨⟨⟨by omega, holds⟩, by omega⟩,
    congrArg (· + 1) inside.symm⟩

/-! ## What the speaking roles ask -/

/-- **The steps of the speaking roles without a sample ask no operation but a send, the commitment
to a message and the draw of a challenge**, at all that the roles may hold: a computation of
everyone performs nothing, and nor does a call of a role's own, as its slot is one that performs
nothing. -/
theorem runs_only {place : LocalPlace I} {bench : Bench I}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals) {slots : List Signature}
    (quiet : ∀ (slot : Nat) (declared : Signature), slots[slot]? = some declared →
      declared.interface = ⟨[], []⟩ → ∀ filler, bench.environment.slots[slot]? = some filler →
      ∀ sizes values, ∃ outcome, filler sizes values = orEnd outcome) {keys : List OperationKey}
    (sends : Core.send.key ∈ keys) (awaits : Core.getCoin.key ∈ keys) :
    (steps : List Local) → steps.all (isSpokenStep slots) = true →
    steps.any isSample = false →
    (∀ kind statics payload, .sayHandle kind statics payload ∈ steps → .ofKind kind .send ∈ keys) →
    (∀ action, .shared action ∈ steps → ∀ held,
      ∃ outcome, actionMeaning bench [] held action = orEnd outcome) →
    ∀ held, Effects.Only keys (Local.runs place steps [] held)
  | [], _, _, _, _, _ => .done
  | step :: rest, spoken, unsampled, commits, shares, held => by
    simp only [List.all_cons, List.any_cons, Bool.and_eq_true, Bool.or_eq_false_iff]
      at spoken unsampled
    have others := runs_only environment naturals quiet sends awaits rest spoken.2 unsampled.2
      (fun kind statics payload member =>
        commits kind statics payload (List.mem_cons_of_mem _ member))
      fun action member => shares action (List.mem_cons_of_mem _ member)
    refine Effects.Only.bind ?_ fun first => (others first.1).map _
    have inside := spoken.1
    have apart := unsampled.1
    cases step with
    | say type value =>
      exact (Effects.Only.operation sends).bind fun _ => Effects.Only.orEnd.map _
    | sayHandle kind statics payload =>
      exact (Effects.Only.operation (commits kind statics payload (.head _))).map _
    | given type => exact (Effects.Only.operation awaits).map _
    | shared action =>
      obtain ⟨outcome, same⟩ := shares action (.head _) held
      refine Effects.Only.map ?_ _
      rw [action_bench environment naturals, same]
      exact .orEnd
    | own action =>
      obtain ⟨outcome, same⟩ := own_quiet quiet inside held
      refine Effects.Only.map ?_ _
      rw [action_bench environment naturals, same]
      exact .orEnd
    | loop count own over block =>
      obtain ⟨_, type, more, same, -⟩ :=
        eq_row (by simpa [isSpokenStep, isSample] using inside : isRow _ = true)
      cases same
      exact Effects.Only.orEnd.bind fun _ => (Effects.Only.loop fun _ _ _ _ =>
        Effects.Only.orEnd.bind fun _ => (challenges_only awaits _ (challenges_of_row
          (by simpa [isSpokenStep, isSample] using inside)) _ _).bind fun _ =>
            Effects.Only.orEnd.map _).bind fun _ => .orEnd
    | perform role key statics arguments =>
      simp only [isSpokenStep, isRow, Bool.or_false] at inside
      exact absurd inside (by rw [apart]; exact nofun)
    | check slot sizes arguments => exact .done
    | _ => cases inside
where
  /-- The steps of a round of a row ask the draw of a challenge alone. -/
  challenges_only {place : LocalPlace I} {keys : List OperationKey}
      (awaits : Core.getCoin.key ∈ keys) : (steps : List Local) →
      steps.all isChallenge = true → ∀ (indices : List Nat) (held : List (Val I.carrier)),
      Effects.Only keys (Local.runs place steps indices held)
    | [], _, _, _ => .done
    | step :: rest, given, indices, held => by
      simp only [List.all_cons, Bool.and_eq_true] at given
      refine Effects.Only.bind ?_ fun first =>
        (challenges_only awaits rest given.2 indices first.1).map _
      cases step with
      | given type => exact (Effects.Only.operation awaits).map _
      | _ => exact nomatch given.1

/-- A description asks for a group what its view of the group does: where it does not run the view
it is a fault. -/
theorem run_only {keys : List OperationKey} {root : ResolvedDescription} {group given : List Nat}
    {values : List (Val I.carrier)} {view : View} (viewed : root.source.view group = .ok view)
    (only : Effects.Only keys (view.run (placeOf I root group given) values)) :
    Effects.Only keys (root.run I group given values) := by
  obtain ⟨d, own, families, bindings, slots, packages, protocols⟩ := root
  have viewed : d.view group = .ok view := viewed
  simp only [ResolvedDescription.run, viewed]
  split
  · split
    · exact only
    · exact .exit
  · exact .exit

/-! ## The theorem -/

/-- A run at a writing, and then what asks no sample. -/
private theorem run_untaken {Message : Type} {At : OracleLabel → Type}
    (writing : Writing I Message At) {α β : Type} (first : Process I α) {rest : α → Process I β}
    (untaken : ∀ value, Untaken (rest value)) (tape : Tape I) (count : Nat) :
    writing.run tape (first >>= rest) count = writing.run tape first count >>= fun ended =>
      (simulateQ writing.speak (rest ended.1)).run ended.2 := by
  unfold Writing.run
  rw [resolved_then first untaken tape, simulateQ_bind, StateT.run_bind]

variable [∀ type, SampleableType (CoinOf I type)]

/-- **The speaking roles of a round pass it, from the author's part**: at every writing that writes
the entries of the wire, at every list of addresses as long as the roles, at every tape of samples
and whatever answers an operation of the group's own. -/
theorem passes_of_completes {exported : Exported v} {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true) (spoken : isSpoken exported.description = true)
    {claim : El I.carrier (claimType exported.description sizes)}
    {witnesses : ElAll I.carrier (witnessTypes exported.description sizes)}
    {holds : El I.carrier (outputType exported.description sizes) →
      ElAll I.carrier (resultTypes exported.description sizes) → Prop}
    (completes : Completes I exported sizes claim witnesses holds) {Message : Type}
    {At : OracleLabel → Type} (writing : Writing I Message At)
    (writes : ∀ entry ∈ wire exported.description sizes, writing.Writes entry)
    {addresses : List Nat}
    (counted : addresses.length = exported.description.source.signature.roles.length)
    (answer : QueryImpl (signature I) (OptionT ProbComp)) (tape : Tape I) :
    Passes writing exported sizes addresses answer tape claim witnesses holds := by
  obtain ⟨mine, viewed, speaks, spokenSteps⟩ := view_of_isSpoken spoken
  obtain ⟨_, shownAs, rfl, steps⟩ := view_of_isRound inClass
  have owed := completes.owed
  rw [speaks] at owed
  obtain ⟨last, after, later, joint, own, shown, results, kept, others, paired, resultsMine,
    positionMine, -, resultsTheirs, positionTheirs, -⟩ :=
    paired_group viewed shownAs (taken_of_spoken spokenSteps) steps
  obtain ⟨bindings, fits⟩ := fits_root (I := I) exported.supported.1 sized
  obtain ⟨environment, naturals⟩ := place_bench (I := I) sized (speakers exported.description)
    addresses
  have witnessed : (encodeAll I.carrier _ witnesses).length =
      (speakingRoles exported.description).length := by
    rw [(readsAll_encodeAll I _ witnesses).length_eq, witnessTypes, List.length_map]
  have records := speaking_records exported.description
  have start := aligned_start exported.description.source.signature
    (speakers exported.description).contains (encode I.carrier _ claim)
    (encodeAll I.carrier _ witnesses) (by rw [witnessed, ← records, List.length_map])
  have types := aligned_types exported.description.source.signature
    (speakers exported.description).contains
  have reads := ((readsAll_cons I).mpr
    ⟨reads_encode I _ claim, readsAll_encodeAll I _ witnesses⟩).reverse
  have bound := says_paired environment naturals (scale_bench exported.description sizes) fits
    (fun _ _ found silent _ filled => quiet_slot exported.supported.1 sizes found silent filled)
    writing answer paired spokenSteps steps writes _ _ _ [] tape start types
    (by
      rw [records]
      convert reads using 1
      simp [groundAll, claimType, witnessTypes, scale_bench (I := I), Scale.type,
        Function.comp_def]) (writing.payloads_nil.symm ▸ owed)
  rw [writing.payloads_nil] at bound
  unfold Passes
  rw [run_of_view _ _ _ _ viewed (runsAt_speakers exported.supported.1 sized counted _ witnessed)]
  unfold View.run
  refine FailsAtMost.mapResult _ ?_
  rw [run_untaken writing _ (fun ended => ?_) tape, resultsMine]
  · refine bound.andThen fun path values ended reached good => ?_
    obtain ⟨said, ⟨output, found, here, there, related⟩, final, alignedFinal, settled⟩ := good
    rw [resultsMine] at here there
    have here : ended.1.1[own]? = some (encode I.carrier _ output) := here
    have there : valuesAt ended.1.1 kept = some (encodeAll I.carrier _ found) := there
    refine ⟨(.tuple [.tuple ended.1.2, encode I.carrier _ output,
        .tuple (encodeAll I.carrier _ found)], ended.2), ?_, output, found, by rw [said], ?_,
      related⟩
    · dsimp only
      rw [here, there]
      rfl
    · have shownAt := (alignedFinal.position positionMine positionTheirs).symm.trans here
      have settles : outputAt I (writing.behind.answers (committed _ [] values))
          exported.description sizes (encode I.carrier _ claim)
          (fields writing.behind.name (wire exported.description sizes) [] values) =
          pure (encode I.carrier _ output) := by
        unfold outputAt
        rw [resultsTheirs]
        refine (congrArg (· >>= _) settled).trans ((pure_bind _ _).trans ?_)
        dsimp only
        rw [shownAt]
        rfl
      show (outputAt I (writing.behind.answers (committed _ [] values)) exported.description sizes
        (encode I.carrier _ claim) (fields writing.behind.name (wire exported.description sizes) []
          values)).run.join.bind _ = _
      rw [settles]
      exact decode_encode I.carrier _ output
  · refine Untaken.of_only (keys := []) (by simp) ?_
    split
    · exact .exit
    · exact .orEnd

/-- **The speaking roles of a round, where what they do is of the class, are its prover**, at every
size: from the author's part their run passes the round at every writing that writes the entries of
the wire (`Round.passes_of_completes`), and where they ask no sample it is itself at every tape. -/
theorem Prover.of_round (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (inClass : isRound exported.description = true)
    (spoken : isSpoken exported.description = true) : Prover I exported sizes where
  passes completes _ _ writing writes _ counted answer tape :=
    passes_of_completes sized inClass spoken completes writing writes counted answer tape
  untaken unsampled addresses values tape := by
    obtain ⟨mine, viewed, speaks, spokenSteps⟩ := view_of_isSpoken spoken
    obtain ⟨environment, naturals⟩ := place_bench (I := I) sized (speakers exported.description)
      addresses
    let sends : Local → Option OperationKey
      | .sayHandle kind _ _ => some (.ofKind kind .send)
      | _ => none
    refine resolved_of_only
      (keys := Core.send.key :: Core.getCoin.key :: mine.body.steps.filterMap sends) ?_ ?_ tape
    · intro member
      rcases List.mem_cons.mp member with same | member
      · exact absurd same (by decide)
      rcases List.mem_cons.mp member with same | member
      · exact absurd same (by decide)
      obtain ⟨step, -, same⟩ := List.mem_filterMap.mp member
      cases step <;> cases same
    refine run_only viewed ((runs_only environment naturals
      (fun _ _ found silent _ filled => quiet_slot exported.supported.1 sizes found silent filled)
      (.head _) (.tail _ (.head _)) mine.body.steps spokenSteps (speaks ▸ unsampled)
      (fun _ _ _ member => .tail _ (.tail _ (List.mem_filterMap.mpr ⟨_, member, rfl⟩)))
      (fun _ member => shared_quiet exported.supported.1 viewed sizes member) _).bind
        fun ended => ?_)
    split
    · exact .exit
    · exact .orEnd

/-- **The speaking roles of a plain round, where what they do is of the class, are its prover**, at
every size (`Round.Prover.of_round`). -/
theorem Prover.of_spoken (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true)
    (spoken : isSpoken exported.description = true) : Prover I exported sizes :=
  .of_round exported sized (isRound_of_isPlain plain) spoken

end

end Demonstrandum.Source.Round
