module

public import Demonstrandum.Source.Round.Row
public import Demonstrandum.Source.Round.Renamed
public import Demonstrandum.Source.Round.Quiet
import Demonstrandum.Bridge.Line.HeardValues

/-!
# The run of the verifiers is the hearing of the round

The first fact of `Round.Code`: the run of the public verifiers of a description of the class is in
step with the hearing of its round. It is one induction on the pairing of the two views
(`Round.Paired`), which carries that the verifiers hold what everyone holds (`Round.Aligned`).

At each step the two sides are compared where they stand:

- a value said and a challenge are a node of the core at the type of the step, which the rules of
  the check give at every size (`nodeAt_of_grounded`);
- a computation of everyone is the same value in both views, because the two write the same
  expression in their own positions (`Round.actionMeaning_renamed`), and it performs nothing;
- a told check is not run by the verifiers, and the round does not hear it;
- a committed message is heard at a node whose reply is a handle of its label, since the check
  passed the statement that sends it (`nodeAt_of_sent`);
- a row of challenges is drawn round by round (`Round.runs_row`).

The induction ends with what the round needs of the run (`Round.RunEnds`): the wire of the run is
the entries of the round's values, and whatever the decision of the round settles on is what the
verifiers hold. `Round.runs_view` adds the two ends of a view: where it starts, with the claim and
no witness, and the packet that it returns. That a group holds what everyone holds where it starts
is stated of any group (`Round.aligned_start`), with a witness of each of its roles.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **What the run of steps ends with, beside the values of the round.** The wire of the run is
the entries of the values, the verifiers hold what everyone holds, and whatever the decision of
the round settles on at these entries is that. -/
def RunEnds (bench : Bench I) (scale : Scale) (steps : List Local)
    (before : Handles OracleLabel (Name OracleLabel)) (shown : List (Val I.carrier))
    (after later : GroupLevels) (ended : Held I)
    (values : Values I (Name OracleLabel) (wireOf scale steps)) : Prop :=
  ended.2 = fields byName _ before values ∧
    ∃ final, Aligned after ended.1 later final ∧
      ∀ known last, settles known bench steps shown (fields byName _ before values) = pure last →
        last = final

end

public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

/-! ## Readings that give a value -/

/-- A reading gives one value. -/
theorem pure_inj {α : Type} {value other : α}
    (same : (pure value : OptionT Option α) = pure other) : value = other :=
  Option.some.inj (Option.some.inj (congrArg OptionT.run same))

/-- A reading and then another give a value where the first gives one and the second gives it
there. -/
theorem pure_of_bind {α β : Type} {first : OptionT Option α} {next : α → OptionT Option β}
    {value : β} (given : first >>= next = pure value) :
    ∃ middle, first = pure middle ∧ next middle = pure value := by
  rcases first with _ | _ | middle
  · exact nomatch congrArg OptionT.run given
  · exact nomatch congrArg OptionT.run given
  · exact ⟨middle, rfl, given⟩

/-- A change of the transcripts of one of two hearings in step keeps them in step, where it keeps
related ends related. -/
theorem inStep_mapLeft {CoinType : Type} {Coin : CoinType → Type} {Transcript Later Third : Type}
    {related : Transcript → Later → Prop} {joined : Third → Later → Prop}
    {hearing : Hearing Message CoinType Coin Transcript}
    {other : Hearing Message CoinType Coin Later} (inStep : Hearing.InStep related hearing other)
    {change : Transcript → Third}
    (keeps : ∀ transcript later, related transcript later → joined (change transcript) later) :
    Hearing.InStep joined (hearing.map change) other := by
  induction inStep with
  | done holds => exact .done (keeps _ _ holds)
  | reject => exact .reject
  | hear _ inner => exact .hear inner
  | coin type _ inner => exact .coin type inner

/-! ## The induction -/

/-- Steps of which none reads a sequence, after the first. -/
theorem readsNothing_tail {step : Local} {rest : List Local}
    (reads : (step :: rest).all readsNothing = true) : rest.all readsNothing = true :=
  (Bool.and_eq_true_iff.mp reads).2

/-- **The run of the verifiers is in step with the hearing of the round**, over paired steps of a
group that only hears and reads no sequence, from values of the verifiers that hold what everyone
holds. Where both end, the run ends as `Round.RunEnds` says. -/
theorem runs_paired {d : Description} {verifiers : Nat → Bool}
    {protocols : List DescriptionSignature} {place : LocalPlace I}
    {bench : Bench I} {scale : Scale} (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals)
    (scaled : scale = ⟨bench.naturals, bench.environment.families⟩)
    {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    (quiet : ∀ (slot : Nat) (declared : Signature), d.slots[slot]? = some declared →
      declared.interface = ⟨[], []⟩ → ∀ filler, bench.environment.slots[slot]? = some filler →
      ∀ sizes values, ∃ outcome, filler sizes values = orEnd outcome)
    (read : Reader I Message) {context last : List Bound}
    {names everyone after later : GroupLevels} {mine theirs : List Local}
    (paired : Paired d verifiers 0 context names everyone mine theirs last after later) :
    Local.allPassive protocols mine = .ok () → mine.all readsNothing = true →
    ∀ (held shown : List (Val I.carrier)) (before : Handles OracleLabel (Name OracleLabel)),
    Aligned names held everyone shown →
    Hearing.InStep (RunEnds bench scale theirs before shown after later)
      (hearingOfBy I read (Local.runs place mine [] held))
      (hears (Reading.names read) byName bench scale theirs before shown) := by
  subst scaled
  induction paired with
  | done =>
    intro _ _ held shown before aligned
    exact .done ⟨rfl, shown, aligned, fun _ _ given => (pure_inj given).symm⟩
  | hidden binds unheld unseen _ ih =>
    intro passive reads held shown before aligned
    exact ih passive reads held shown before (aligned.skipAll _ binds unheld unseen)
  | @said context last names everyone after later mine theirs type grounded _ ih =>
    intro passive reads held shown before aligned
    obtain ⟨admitted, node⟩ :=
      nodeAt_of_grounded fits [] (declaration := Core.receive) rfl rfl rfl grounded
    rw [runs_operation environment naturals mine [] held rfl, hearing_node, node, hears_hear]
    dsimp only
    rw [hearingAtBy_hears read _ _ rfl]
    refine .hear fun message => ?_
    have same : read (coreNode (I := I) Core.receive rfl
        (type.eval bench.naturals bench.environment.families []) admitted).reply message =
      read (type.eval bench.naturals bench.environment.families []) message := rfl
    have also : (Reading.names read).said ((⟨bench.naturals, bench.environment.families⟩ :
        Scale).type [] type) message =
      read (type.eval bench.naturals bench.environment.families []) message := rfl
    rw [same, also]
    cases read (type.eval bench.naturals bench.environment.families []) message with
    | none => exact .reject
    | some value =>
      dsimp only [Option.elim]
      rw [hearingOfBy_map]
      refine (ih (allPassive_append [_] passive).2 (readsNothing_tail reads)
        (encode I.carrier _ value :: held) (encode I.carrier _ value :: shown) before
        (aligned.push _)).map fun ended values kept => ?_
      obtain ⟨wire, final, alignedFinal, decided⟩ := kept
      exact ⟨congrArg (encode I.carrier _ value :: ·) wire, final, alignedFinal, decided⟩
  | @committed context last names everyone after later mine theirs kind statics allowed payload
      sent _ ih =>
    intro passive reads held shown before aligned
    obtain ⟨operation, node, key, replies⟩ := nodeAt_of_sent fits [] sent
    rw [runs_operation environment naturals mine [] held rfl, hearing_node, node, hears_hearHandle]
    dsimp only
    rw [hearingAtBy_hears read _ _ (by rw [key]; rfl)]
    refine .hear fun message => ?_
    have also : (Reading.names read).committed before
        ((⟨bench.naturals, bench.environment.families⟩ : Scale).label kind statics) message =
      (read (handleOf ((⟨bench.naturals, bench.environment.families⟩ : Scale).label kind
        statics)) message).map fun handle => (show Handle _ _ _ from handle).name := rfl
    rw [also]
    have named : ∀ type,
        type = handleOf ((⟨bench.naturals, bench.environment.families⟩ : Scale).label kind
          statics) →
        ∀ value : El I.carrier type, read type message = some value →
        ∃ handle : El I.carrier (handleOf ((⟨bench.naturals, bench.environment.families⟩ :
            Scale).label kind statics)),
          read (handleOf ((⟨bench.naturals, bench.environment.families⟩ : Scale).label kind
            statics)) message = some handle ∧
          encode I.carrier type value =
            handleAt ((⟨bench.naturals, bench.environment.families⟩ : Scale).label kind statics)
              (show Handle _ _ _ from handle).name := by
      rintro _ rfl value found
      exact ⟨value, found, rfl⟩
    have unnamed : ∀ type,
        type = handleOf ((⟨bench.naturals, bench.environment.families⟩ : Scale).label kind
          statics) →
        read type message = none →
        read (handleOf ((⟨bench.naturals, bench.environment.families⟩ : Scale).label kind
          statics)) message = none := by
      rintro _ rfl found
      exact found
    cases found : read operation.reply message with
    | none =>
      rw [unnamed _ replies found]
      exact .reject
    | some value =>
      obtain ⟨handle, heard, encoded⟩ := named _ replies value found
      rw [heard]
      dsimp only [Option.map, Option.elim]
      rw [encoded, hearingOfBy_map]
      refine (ih (allPassive_append [_] passive).2 (readsNothing_tail reads)
        (handleAt _ (show Handle _ _ _ from handle).name :: held) _ _ (aligned.push _)).map
          fun ended values kept => ?_
      obtain ⟨wire, final, alignedFinal, decided⟩ := kept
      exact ⟨congrArg (handleAt _ (show Handle _ _ _ from handle).name :: ·) wire, final,
        alignedFinal, decided⟩
  | @drawn context last names everyone after later mine theirs type grounded _ ih =>
    intro passive reads held shown before aligned
    obtain ⟨admitted, node⟩ :=
      nodeAt_of_grounded fits [] (declaration := Core.coin) rfl rfl rfl grounded
    obtain ⟨coin, draws⟩ := hearingAtBy_coin read (coreNode (I := I) Core.coin rfl
      (type.eval bench.naturals bench.environment.families []) admitted)
      (fun reply => hearingOfBy I read ((fun value =>
        (fun others : Held I => (others.1, value :: others.2)) <$>
          Local.runs place mine [] (value :: held)) (encode I.carrier _ reply))) rfl
    rw [runs_operation environment naturals mine [] held rfl, hearing_node, node, hears_given]
    dsimp only
    rw [draws, challenge_bind
      (type := (⟨bench.naturals, bench.environment.families⟩ : Scale).type [] type) coin]
    refine .coin _ fun value => ?_
    rw [hearingOfBy_map]
    refine (ih (allPassive_append [_] passive).2 (readsNothing_tail reads)
      (encode I.carrier _ value :: held) (encode I.carrier _ value :: shown) before
      (aligned.push _)).map fun ended values kept => ?_
    obtain ⟨wire, final, alignedFinal, decided⟩ := kept
    exact ⟨congrArg (encode I.carrier _ value :: ·) wire, final, alignedFinal, decided⟩
  | @computed context last names everyone after later mine theirs task own shownAs type typed
      viewed shownView _ ih =>
    intro passive reads held shown before aligned
    have same : actionMeaning bench [] held own = actionMeaning bench [] shown shownAs :=
      actionMeaning_renamed bench [] (fun _ _ _ first second => aligned.position first second)
        task viewed shownView
    obtain ⟨outcome, quietly⟩ :
        ∃ outcome, actionMeaning bench [] shown shownAs = orEnd outcome := by
      cases shownAs with
      | compute type value => exact ⟨_, rfl⟩
      | call type slot sizes arguments =>
        obtain ⟨declared, found, silent⟩ :=
          shared_reads (has := verifiers) task typed shownView
        exact quiet_call (quiet slot declared found silent) _ _ _ _ _
    have run : Local.runs place (.shared own :: mine) [] held =
        orEnd outcome >>= fun value =>
          (fun others : Held I => (others.1, others.2)) <$>
            Local.runs place mine [] (value :: held) := by
      show ((fun value => (value :: held, [])) <$> place.action [] held own) >>= _ = _
      rw [action_bench environment naturals, same, quietly, bind_map_left]
      rfl
    rw [run, hears_shared, quietly, valueOf_orEnd]
    cases outcome with
    | error which =>
      rw [show (orEnd (.error which) : Process I (Val I.carrier)) = exit which from rfl,
        hearingOfBy_bind, hearingOfBy_exit]
      exact .reject
    | ok value =>
      rw [show (orEnd (.ok value) : Process I (Val I.carrier)) = pure value from rfl, pure_bind,
        hearingOfBy_map]
      refine inStep_mapLeft (ih (allPassive_append [_] passive).2 (readsNothing_tail reads)
        (value :: held) (value :: shown) before (aligned.push value)) fun ended values kept => ?_
      obtain ⟨wire, final, alignedFinal, decided⟩ := kept
      refine ⟨wire, final, alignedFinal, fun known last given => decided known last ?_⟩
      have unfolded : (judgedBy I known (actionMeaning bench [] shown shownAs) >>= fun value =>
          settles known bench theirs (value :: shown) (fields byName _ before values)) =
            pure last := given
      rw [quietly, show (orEnd (.ok value) : Process I (Val I.carrier)) = pure value from rfl,
        judgedBy_pure, pure_bind] at unfolded
      exact unfolded
  | @told context last names everyone after later mine theirs check sizes joint own shownAs
      viewed shownView _ ih =>
    intro passive reads held shown before aligned
    have run : Local.runs place (.check check sizes own :: mine) [] held =
        (fun others : Held I => (others.1, others.2)) <$> Local.runs place mine [] held := by
      show (pure (held, []) : Process I (Held I)) >>= _ = _
      rw [pure_bind]
      rfl
    rw [run, hearingOfBy_map, hears_check]
    refine inStep_mapLeft (ih (allPassive_append [_] passive).2 (readsNothing_tail reads)
      held shown before aligned) fun ended values kept => ?_
    obtain ⟨wire, final, alignedFinal, decided⟩ := kept
    refine ⟨wire, final, alignedFinal, fun known last given => decided known last ?_⟩
    have unfolded : (judgedBy I known (callMeaning bench.environment bench.naturals [] shown check
        sizes shownAs >>= checked) >>= fun _ =>
          settles known bench theirs shown (fields byName _ before values)) = pure last := given
    obtain ⟨_, _, later⟩ := pure_of_bind unfolded
    exact later
  | @row context last names everyone after later mine theirs step node loop count body middle
      between typed viewed shownAs isRow _ ih =>
    intro passive reads held shown before aligned
    obtain ⟨own, round, yields, rfl, passiveRound, apart⟩ := rounds_of_passive typed viewed
      shownAs isRow (allPassive_append [_] passive).1 (Bool.and_eq_true_iff.mp reads).1
    have drawn := runs_row environment naturals rfl fits read apart (challenges_of_row isRow)
      passiveRound aligned
    rw [show Local.runs place (_ :: mine) [] held = Local.run place _ [] held >>= fun first =>
        (fun others : Held I => (others.1, first.2 ++ others.2)) <$>
          Local.runs place mine [] first.1 from rfl, hearingOfBy_bind, hears_row]
    refine drawn.bind fun ended row kept => ?_
    obtain ⟨wire, alignedRow⟩ := kept
    rw [hearingOfBy_map]
    refine (ih (allPassive_append [_] passive).2 (readsNothing_tail reads)
      ended.1 _ before alignedRow).map fun last values kept => ?_
    obtain ⟨wireRest, final, alignedFinal, decided⟩ := kept
    refine ⟨?_, final, alignedFinal, decided⟩
    show ended.2 ++ last.2 = _
    rw [wire, wireRest]
    rfl
  | spoken type allowed joint position checked viewed _ _ =>
    intro passive
    have here := (allPassive_append [_] passive).1
    simp only [Local.allPassive, Local.passive] at here
    cases here
  | pledged kind statics allowed payload position checked viewed _ _ =>
    intro passive
    have here := (allPassive_append [_] passive).1
    simp only [Local.allPassive, Local.passive] at here
    cases here
  | given type grounded _ _ =>
    intro passive
    have here := (allPassive_append [_] passive).1
    simp only [Local.allPassive, Local.passive] at here
    cases here
  | kept role effects task own type typed viewed _ _ =>
    intro passive
    have here := (allPassive_append [_] passive).1
    simp only [Local.allPassive, Local.passive] at here
    cases here
  | performed role allowed type key statics joint own checked viewed _ _ =>
    intro passive
    have here := (allPassive_append [_] passive).1
    simp only [Local.allPassive, Local.passive] at here
    cases here

/-! ## The two ends of a view -/

/-- Where a projection stands at the start of a description: after the claim, and then the
witness of each role. -/
theorem bindAll_startOf (has : Nat → Bool) (signature : DescriptionSignature) :
    GroupLevels.bindAll ⟨[], 0⟩ has (startOf signature) =
      GroupLevels.bindAll (GroupLevels.bind ⟨[], 0⟩ true) has
        (signature.roles.zipIdx.map fun (entry, role) =>
          (⟨.roles [role], entry.witness⟩ : Bound)).reverse := by
  simp only [startOf, GroupLevels.bindAll, List.foldr_append]
  rfl

/-- **Where a group starts it holds what everyone holds**: the claim, under a witness of each of its
roles, which no one else holds. -/
theorem aligned_start {α : Type} (signature : DescriptionSignature) (has : Nat → Bool) (claim : α)
    (witnesses : List α)
    (counted : witnesses.length = (signature.roles.zipIdx.filter (has ·.2)).length) :
    Aligned (GroupLevels.bindAll ⟨[], 0⟩ has (startOf signature)) (claim :: witnesses).reverse
      (GroupLevels.bindAll ⟨[], 0⟩ ([] : List Nat).contains (startOf signature)) [claim] := by
  have unseen : ∀ bound ∈ (signature.roles.zipIdx.map fun (entry, role) =>
      (⟨.roles [role], entry.witness⟩ : Bound)).reverse,
      bound.holders.heldBy ([] : List Nat).contains = false := by
    intro bound member
    obtain ⟨entry, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
    rfl
  rw [bindAll_startOf, bindAll_startOf, List.reverse_cons]
  refine ((Aligned.nil (α := α)).push claim).keepEach has _ witnesses.reverse ?_ unseen
  rw [List.length_reverse, counted, List.filter_reverse, List.length_reverse, List.filter_map,
    List.length_map]
  refine congrArg List.length (List.filter_congr fun entry _ => ?_)
  simp [Holders.heldBy]

/-- The verifiers start with a witness of each. -/
theorem aligned_verifiers {α : Type} (signature : DescriptionSignature) (claim witness : α) :
    Aligned (GroupLevels.bindAll ⟨[], 0⟩ signature.verifiers.contains (startOf signature))
      (claim :: signature.verifiers.map fun _ => witness).reverse
      (GroupLevels.bindAll ⟨[], 0⟩ ([] : List Nat).contains (startOf signature)) [claim] := by
  refine aligned_start signature _ claim _ ?_
  have each := zipIdx_filter_length (signature.verifiers.contains ·) signature.roles 0
  rw [← List.range_eq_range', filter_verifiers] at each
  rw [List.length_map, each]

/-- **The run of the view of the verifiers is in step with the hearing of the round**, where the
steps of the two views are paired from the start of the description. The run returns the entries
of the wire, an output claim and a result of each verifier, and the output claim is the one that
the decision of the round settles on, wherever it settles. -/
theorem runs_view {d : Description} {protocols : List DescriptionSignature}
    {place : LocalPlace I} {bench : Bench I} {scale : Scale}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals)
    (scaled : scale = ⟨bench.naturals, bench.environment.families⟩)
    {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    (quiet : ∀ (slot : Nat) (declared : Signature), d.slots[slot]? = some declared →
      declared.interface = ⟨[], []⟩ → ∀ filler, bench.environment.slots[slot]? = some filler →
      ∀ sizes values, ∃ outcome, filler sizes values = orEnd outcome)
    (read : Reader I Message) {mine theirs : View} {last : List Bound}
    {after later : GroupLevels} {joint own shown : Nat} {results kept : List Nat}
    (paired : Paired d d.signature.verifiers.contains 0 (startOf d.signature)
      (GroupLevels.bindAll ⟨[], 0⟩ d.signature.verifiers.contains (startOf d.signature))
      (GroupLevels.bindAll ⟨[], 0⟩ ([] : List Nat).contains (startOf d.signature))
      mine.body.steps theirs.body.steps last after later)
    (resultsMine : mine.body.results = own :: kept)
    (positionMine : after.position joint = .ok own)
    (keptMine : after.marked ((List.range d.signature.roles.length).map
      d.signature.verifiers.contains) results = .ok kept)
    (positionTheirs : later.position joint = .ok shown)
    (passive : Local.allPassive protocols mine.body.steps = .ok ())
    (reads : mine.body.steps.all readsNothing = true) (claim : Val I.carrier) :
    Hearing.InStep (fun packet values => ∃ output found,
        packet = .tuple [.tuple (fields byName _ [] values), output, .tuple found] ∧
        found.length = d.signature.verifiers.length ∧
        ∀ known result,
          (settles known bench theirs.body.steps [claim] (fields byName _ [] values) >>=
            fun held => (OptionT.mk (some held[shown]?) : OptionT Option (Val I.carrier))) =
              pure result → output = result)
      (hearingOfBy I read (mine.run place (claim :: d.signature.verifiers.map fun _ => .tuple [])))
      (hears (Reading.names read) byName bench scale theirs.body.steps [] [claim]) := by
  unfold View.run
  rw [hearingOfBy_bind, resultsMine, ← Hearing.bind_done (hears _ _ _ _ _ _ _)]
  refine (runs_paired environment naturals scaled fits quiet read paired passive reads _ _ []
    (aligned_verifiers d.signature claim (.tuple []))).bind fun ended values ends => ?_
  obtain ⟨wire, final, alignedFinal, decided⟩ := ends
  have ownInside := alignedFinal.found positionMine
  obtain ⟨counted, each⟩ := marked_ok _ _ keptMine
  obtain ⟨found, keptFound⟩ := valuesAt_inside (values := ended.1) kept fun position member => by
    obtain ⟨_, there⟩ := each position member
    exact alignedFinal.found there
  have ownFound := List.getElem?_eq_getElem ownInside
  have packet : (orEnd (do
      let kept ← inScope (valuesAt ended.1 kept)
      let output ← inScope ended.1[own]?
      pure (Val.tuple [.tuple ended.2, output, .tuple kept])) : Process I (Val I.carrier)) =
      pure (.tuple [.tuple ended.2, ended.1[own], .tuple found]) := by
    rw [keptFound, ownFound]
    rfl
  dsimp only
  rw [packet]
  refine .done ⟨ended.1[own], found, by rw [wire], ?_, fun known result given => ?_⟩
  · rw [valuesAt_length _ _ _ keptFound, counted, List.filter_map, List.length_map]
    exact congrArg List.length (filter_verifiers d.signature)
  · obtain ⟨settled, here, output⟩ := pure_of_bind given
    rw [decided known settled here] at output
    have same := alignedFinal.position positionMine positionTheirs
    rw [ownFound, Option.some.inj (congrArg OptionT.run output)] at same
    exact Option.some.inj same

end

end Demonstrandum.Source.Round
