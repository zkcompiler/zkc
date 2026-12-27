module

public import Demonstrandum.Source.Round.Reads
public import Demonstrandum.Source.Round.Speaks
public import Demonstrandum.Bridge.Program.Samples
public import Demonstrandum.Bridge.Program.Speaking

/-!
# The steps of a group that speaks

The roles that speak say values that they hold, are given the challenges, sample, and compute.
Each of these steps is taken here as the induction on the pairing takes it (`Round.Paired`): the
run of the steps that begin with it, at a tape of samples and read at the wire, is the leaf of a
speaker and then the run of the steps after it, with one value more that the group holds.

What makes each step stand is the type of what the group holds. The check of a description types
its steps in the joint environment, and the group holds the values of it that its roles hold, so
the types of the joint environment are the types of what the group holds (`Round.Aligned` at
`Round.wholeLevels`), and a value that the check found at a type reads at that type.

- A checked operation, at values that read at the types in scope, is its node performed, and the
  node holds the values at its arguments (`Round.operation_stands`). It holds in the positions of
  a group (`Round.operation_checked`).
- **A value said** is a value of the type of the step, and the step says it
  (`Round.said_run`).
- **A challenge awaited** is a coin of the type of the step (`Round.given_run`).
- **A sample** is the value of the tape at its first place, of the type of the step, and the tape
  goes on after that place (`Round.sampled_run`).
- **A computation and a call**, of everyone or of a role's own, that gives a value where it
  stands, gives a value of its type (`Round.acted_reads`) and puts nothing on the wire
  (`Round.shared_run`, `Round.own_run`).
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v}

/-! ## The types of what a group holds -/

/-- Values of the joint environment of which a group comes to hold none. -/
theorem Aligned.wholeSkip {α : Type} {context : List α} {names : GroupLevels} {held : List α}
    (aligned : Aligned (wholeLevels context.length) context names held) (has : Nat → Bool)
    (read : Bound → α) : (bounds : List Bound) →
    (∀ bound ∈ bounds, bound.holders.heldBy has = false) →
    Aligned (wholeLevels (bounds.map read ++ context).length) (bounds.map read ++ context)
      (names.bindAll has bounds) held
  | [], _ => aligned
  | bound :: rest, unheld => by
    have others := Aligned.wholeSkip aligned has read rest
      (fun other member => unheld other (List.mem_cons_of_mem _ member))
    change Aligned (wholeLevels (read bound :: (rest.map read ++ context)).length)
      (read bound :: (rest.map read ++ context))
      ((names.bindAll has rest).bind (bound.holders.heldBy has)) held
    rw [unheld bound (.head _), List.length_cons, ← wholeLevels_bind]
    exact others.keep (read bound)

/-- A value of a type is a value of an equal type, written the same. -/
theorem encode_cast {first second : GroundTy} (same : first = second)
    (value : El I.carrier first) :
    ∃ other : El I.carrier second,
      encode I.carrier first value = encode I.carrier second other := by
  subst same
  exact ⟨value, rfl⟩

/-! ## A checked operation -/

/-- **The check of an operation holds in the positions of a group** that holds its arguments, at
the types of what the group holds: the check of the description read the joint environment. -/
theorem operation_checked {place : Place} {allowed : Interface} {indices : Nat}
    {context types : List Ty} {type : Ty} {key : OperationKey} {statics : StaticArgs}
    {joint own : List Nat} {names : GroupLevels}
    (checked : place.checkStatement allowed indices context (.op type key statics joint) = .ok ())
    (same : ∀ position mine, names.position position = .ok mine →
      context[position]? = types[mine]?)
    (viewed : joint.mapM names.position = .ok own) :
    place.checkStatement allowed indices types (.op type key statics own) = .ok () := by
  have renamed (position first second : Nat)
      (here : (fun position => (.ok position : Except Unit Nat)) position = .ok first)
      (there : names.position position = .ok second) : context[first]? = types[second]? := by
    cases here
    exact same position second there
  simp only [Place.checkStatement, typesAt_eq] at checked ⊢
  rw [← valuesAt_renamed renamed joint (mapM_ok joint) viewed]
  exact checked

/-- The node of a key in scope, at static values that are admitted and at values that read as
arguments there, is the node of those arguments. -/
theorem ofValues_decoded {key : OperationKey} {declaration : OperationDecl}
    {naturals : List Nat} {types : List GroundTy} {values : List (Val I.carrier)}
    (found : v.operationInScope? key = some declaration)
    (admitted : admits v declaration naturals types = true)
    {arguments : Arguments I.carrier (Statics.ofTypes naturals types) declaration.parameters}
    (decoded : decodeAll I.carrier _ values = some arguments) :
    Operation.ofValues I key naturals types values =
      .ok ⟨declaration, naturals, types, admitted, arguments⟩ := by
  unfold Operation.ofValues
  simp only [found]
  rw [dite_eq_left_of_eq_true (eq_true admitted), decoded]

/-- **A checked operation is its node performed**, at values that read at the types in scope:
the node of the declaration of its key at the static arguments of the statement, with a reply of
the type of the statement, and its arguments are what the values at the positions read as. -/
theorem operation_stands {place : Place} {bindings : List (List OperationKey)}
    {environment : Environment I} {naturals : List Nat}
    (fits : Fits I place bindings environment naturals) {allowed : Interface}
    (indices : List Nat) {context : List Ty} {values : List (Val I.carrier)} {type : Ty}
    {key : OperationKey} {statics : StaticArgs} {arguments : List Nat}
    (checked : place.checkStatement allowed indices.length context
      (.op type key statics arguments) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    ∃ (declaration : OperationDecl)
      (admitted : admits v declaration (statics.naturals.map (·.eval naturals indices))
        (statics.families.map (·.eval naturals environment.families indices)) = true)
      (given : Arguments I.carrier
        (Statics.ofTypes (statics.naturals.map (·.eval naturals indices))
          (statics.families.map (·.eval naturals environment.families indices)))
        declaration.parameters)
      (found : List (Val I.carrier)),
      v.operationInScope? key = some declaration ∧
      evalOperation I environment naturals indices values key statics arguments =
        encode I.carrier _ <$> perform (⟨declaration, _, _, admitted, given⟩ : Operation I) ∧
      (⟨declaration, _, _, admitted, given⟩ : Operation I).reply =
        type.eval naturals environment.families indices ∧
      valuesAt values arguments = some found ∧
      decodeAll I.carrier _ found = some given := by
  obtain ⟨declaration, whole, admitted⟩ := admits_of_check I fits checked
  simp only [Place.checkStatement] at checked
  split at checked
  · exact nomatch checked
  rename_i inPlace lookup
  have same : declaration = inPlace := by
    rw [Vocabulary.operationInScope?_of_holds fits.holds lookup] at whole
    exact (Option.some.inj whole).symm
  subst same
  have rules := holds_of_firstRefused _ checked
  simp only [Place.staticRules, OperationStatics.signature, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_map,
    beq_iff_eq] at rules
  obtain ⟨-, naturalCount, staticsFormed, familyCount, -, argumentRule, replyRule⟩ := rules
  subst replyRule
  have written := operationInScope?_wellScoped I.checked whole
  rw [← naturalCount, List.all_cons, Bool.and_eq_true] at written
  have staticsScoped := Place.wellScoped_of_sizesAll staticsFormed
  rw [← fits.naturals] at staticsScoped
  have sizesAre := mapM_sized_of_wellScoped _ _ statics.naturals staticsScoped
  obtain ⟨found, located, foundReads⟩ := typed.valuesAt I arguments _ argumentRule
  rw [groundAll_instantiate_node _ statics declaration.statics.types written.2 familyCount]
    at foundReads
  obtain ⟨given, decoded⟩ := Option.isSome_iff_exists.mp foundReads
  refine ⟨declaration, admitted, given, found, whole, ?_, ?_, located, decoded⟩
  · unfold evalOperation
    simp only [sizesAre, bind, Except.bind, located, inScope]
    rw [ofValues_decoded whole admitted decoded]
  · exact (eval_instantiate_node _ statics declaration.statics.types written.1 familyCount
      naturals environment.families indices).symm

/-- An operation of no argument is its node performed, where the node stands. -/
theorem operation_node {environment : Environment I} {naturals indices : List Nat}
    (values : List (Val I.carrier)) {key : OperationKey} {statics : StaticArgs}
    {operation : Operation I}
    (node : nodeAt (I := I) environment.families naturals indices key statics = some operation) :
    evalOperation I environment naturals indices values key statics [] =
      encode I.carrier _ <$> perform operation := by
  unfold evalOperation
  unfold nodeAt at node
  have same : ∀ (sizes : Except Ending (List Nat))
      (built : List Nat → List (Val I.carrier) → Except Ending (Operation I)),
      (do let given ← sizes; let found ← inScope (valuesAt values []); built given found) =
        (do let given ← sizes; built given []) := by
    intro sizes built
    cases sizes <;> rfl
  simp only [same]
  generalize (do
      let sizes ← statics.naturals.mapM (sized naturals indices)
      Operation.ofValues I key sizes
        (statics.families.map (·.eval naturals environment.families indices)) [] :
      Except Ending (Operation I)) = outcome at node
  cases outcome with
  | ok found =>
    cases node
    rfl
  | error which => cases node

/-! ## A tape and the wire, through a change of the result -/

/-- A program whose result goes through a function, at a tape. -/
theorem resolved_map {α β : Type} (tape : Tape I) (change : α → β) (process : Process I α) :
    resolved I tape (change <$> process) = change <$> resolved I tape process := by
  unfold resolved
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **A send at a tape, read at the wire**: the value said, and then what follows the reply. -/
theorem send_wire (operation : Operation I) (sends : operation.declaration.key = Core.send.key)
    {value : Val I.carrier} {reply : El I.carrier operation.reply}
    (sent : sentValue I operation = some value)
    (replied : decode I.carrier operation.reply (.tuple []) = some reply) {α : Type}
    (next : (signature I).Range (.inl operation) → Process I α) (tape : Tape I) :
    simulateQ (classify I)
        (resolved I tape (liftM ((signature I).query (.inl operation)) >>= next)) =
      ((liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query (.inl (.say value))) :
        LineSpeaking I Unit) >>= fun _ =>
          simulateQ (classify I) (resolved I tape (next reply))) := by
  have other : operation.declaration.key ≠ Core.sample.key := by
    rw [sends]
    decide
  have wire : simulateQ (classify I) (liftM ((signature I).query (.inl operation))) =
      ((liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query (.inl (.say value))) :
        LineSpeaking I Unit) >>= fun _ => pure reply) :=
    (simulateQ_query (classify I) ((signature I).query (.inl operation))).trans
      ((id_map _).trans (classify_send operation sends sent replied))
  rw [resolved_other operation other, simulateQ_bind, wire]
  exact (bind_assoc _ _ _).trans (bind_congr fun _ => pure_bind _ _)

/-- **A coin awaited at a tape, read at the wire**: the coin of the type of the reply, and then
what follows it. -/
theorem getCoin_wire (operation : Operation I)
    (hears : operation.declaration.key = Core.getCoin.key)
    (coin : GroundTy.isCoin v.coinType operation.reply = true) {α : Type}
    (next : (signature I).Range (.inl operation) → Process I α) (tape : Tape I) :
    simulateQ (classify I)
        (resolved I tape (liftM ((signature I).query (.inl operation)) >>= next)) =
      ((liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inl (.coin ⟨operation.reply, coin⟩))) : LineSpeaking I _) >>= fun value =>
          simulateQ (classify I) (resolved I tape (next value))) := by
  have other : operation.declaration.key ≠ Core.sample.key := by
    rw [hears]
    decide
  have wire : simulateQ (classify I) (liftM ((signature I).query (.inl operation))) =
      (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inl (.coin ⟨operation.reply, coin⟩))) : LineSpeaking I _) :=
    (simulateQ_query (classify I) ((signature I).query (.inl operation))).trans
      ((id_map _).trans (classify_getCoin operation hears coin))
  rw [resolved_other operation other, simulateQ_bind, wire]
  rfl

/-! ## A value said -/

/-- **A value said** is a value of the type of the step, which the group holds at the position of
the step, and the run of the steps that begin with the step says it and goes on with it held. -/
theorem said_run {d : Description} {place : LocalPlace I} {bench : Bench I}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals) {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    {context : List Bound} {names : GroupLevels} {types : List Ty} {held : List (Val I.carrier)}
    {type : Ty} {allowed : Interface} {joint position : Nat}
    (checked : d.place.checkStatement allowed 0 (context.map (·.type))
      (.op Core.unit Core.send.key ⟨[], [type]⟩ [joint]) = .ok ())
    (viewed : names.position joint = .ok position)
    (aligned : Aligned (wholeLevels (context.map (·.type)).length) (context.map (·.type)) names
      types)
    (reads : ReadsAll I (groundAll bench.naturals bench.environment.families [] types) held) :
    ∃ value : El I.carrier (type.eval bench.naturals bench.environment.families []),
      held[position]? = some (encode I.carrier _ value) ∧
      ∀ (rest : List Local) (tape : Tape I),
        simulateQ (classify I) (resolved I tape
            (Local.runs place (.say type position :: rest) [] held)) =
          ((liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
            (.inl (.say (encode I.carrier _ value)))) : LineSpeaking I Unit) >>= fun _ =>
              simulateQ (classify I) (resolved I tape
                ((fun others : Held I => (others.1, encode I.carrier _ value :: others.2)) <$>
                  Local.runs place rest [] (encode I.carrier _ value :: held)))) := by
  have renamed := operation_checked (names := names) (own := [position]) checked
    (fun _ _ found => aligned.wholePosition found) (by rw [List.mapM_cons, viewed]; rfl)
  obtain ⟨declaration, admitted, given, found, declared, run, -, located, decoded⟩ :=
    operation_stands fits [] renamed reads
  have isSend : Core.send = declaration := Option.some.inj declared
  subst isSend
  cases present : held[position]? with
  | none => simp [valuesAt, present] at located
  | some said =>
    have foundIs : [said] = found := by
      simp only [valuesAt, present] at located
      exact Option.some.inj located
    subst foundIs
    cases read : decode I.carrier (type.eval bench.naturals bench.environment.families []) said with
    | none =>
      have absent : decodeAll I.carrier [type.eval bench.naturals bench.environment.families []]
          [said] = none := by
        rw [decodeAll, read]
      exact nomatch absent.symm.trans decoded
    | some value =>
      have present' : decodeAll I.carrier [type.eval bench.naturals bench.environment.families []]
          [said] = some (value, ()) := by
        rw [decodeAll, read]
        rfl
      have givenIs : (value, ()) = given := Option.some.inj (present'.symm.trans decoded)
      subst givenIs
      have written := encode_of_decode I.carrier _ said value read
      subst written
      refine ⟨value, rfl, fun rest tape => ?_⟩
      have step : Local.runs place (.say type position :: rest) [] held =
          liftM ((signature I).query (.inl ⟨Core.send, _, _, admitted, (value, ())⟩)) >>= fun _ =>
            (fun others : Held I => (others.1, encode I.carrier _ value :: others.2)) <$>
              Local.runs place rest [] (encode I.carrier _ value :: held) := by
        show (place.operation [] held Core.send.key ⟨[], [type]⟩ [position] >>= fun _ =>
            (fun said => (said :: held, [said])) <$> orEnd (inScope held[position]?)) >>= _ = _
        rw [show place.operation [] held Core.send.key ⟨[], [type]⟩ [position] =
          evalOperation I bench.environment bench.naturals [] held Core.send.key ⟨[], [type]⟩
            [position] from by rw [← environment, ← naturals]; rfl, run, present]
        simp only [perform, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        rfl
      rw [step]
      exact send_wire ⟨Core.send, _, _, admitted, (value, ())⟩ rfl rfl rfl _ tape

/-! ## A challenge awaited -/

/-- **A challenge awaited** is a coin of the type of the step, and the run of the steps that
begin with the step awaits it and goes on with it held. -/
theorem given_run {d : Description} {place : LocalPlace I} {bench : Bench I}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals) {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals) {type : Ty}
    (grounded : TypeGrounded d.place 0 Core.coin.statics type) (held : List (Val I.carrier)) :
    ∃ coin : GroundTy.isCoin v.coinType
        (type.eval bench.naturals bench.environment.families []) = true,
      ∀ (rest : List Local) (tape : Tape I),
        simulateQ (classify I) (resolved I tape
            (Local.runs place (.given type :: rest) [] held)) =
          ((liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
            (.inl (.coin ⟨type.eval bench.naturals bench.environment.families [], coin⟩))) :
              LineSpeaking I _) >>= fun value =>
            simulateQ (classify I) (resolved I tape
              ((fun others : Held I => (others.1, encode I.carrier _ value :: others.2)) <$>
                Local.runs place rest [] (encode I.carrier _ value :: held)))) := by
  obtain ⟨admitted, node⟩ :=
    nodeAt_of_grounded fits [] (declaration := Core.getCoin) rfl rfl rfl grounded
  have coin : GroundTy.isCoin v.coinType
      (type.eval bench.naturals bench.environment.families []) = true :=
    isCoin_coinOf Core.getCoin [] [_] rfl admitted
  refine ⟨coin, fun rest tape => ?_⟩
  rw [runs_operation environment naturals rest held rfl, operation_node held node, perform,
    bind_map_left]
  exact getCoin_wire (coreNode Core.getCoin rfl _ admitted) rfl coin _ tape

/-! ## A sample -/

/-- **A sample** is the value of the tape at its first place, a value of the type of the step,
and the run of the steps that begin with the step goes on with it held, at the tape after that
place. -/
theorem sampled_run {d : Description} {place : LocalPlace I} {bench : Bench I}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals) {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    {context : List Bound} {names : GroupLevels} {types : List Ty} {held : List (Val I.carrier)}
    {type : Ty} {allowed : Interface} {statics : StaticArgs} {joint own : List Nat}
    (checked : d.place.checkStatement allowed 0 (context.map (·.type))
      (.op type Core.sample.key statics joint) = .ok ())
    (viewed : joint.mapM names.position = .ok own)
    (aligned : Aligned (wholeLevels (context.map (·.type)).length) (context.map (·.type)) names
      types)
    (reads : ReadsAll I (groundAll bench.naturals bench.environment.families [] types) held)
    (rest : List Local) (tape : Tape I) :
    ∃ value : El I.carrier (type.eval bench.naturals bench.environment.families []),
      resolved I tape
          (Local.runs place (.perform type Core.sample.key statics own :: rest) [] held) =
        resolved I tape.rest ((fun others : Held I => (others.1, others.2)) <$>
          Local.runs place rest [] (encode I.carrier _ value :: held)) := by
  have renamed := operation_checked checked (fun _ _ found => aligned.wholePosition found) viewed
  obtain ⟨declaration, admitted, given, found, declared, run, replies, -, -⟩ :=
    operation_stands fits [] renamed reads
  have isSample : Core.sample = declaration := Option.some.inj declared
  subst isSample
  have coin := sample_isCoin (I := I) ⟨Core.sample, _, _, admitted, given⟩ rfl
  obtain ⟨value, written⟩ := encode_cast replies (tape 0 ⟨_, coin⟩)
  refine ⟨value, ?_⟩
  have step : Local.runs place (.perform type Core.sample.key statics own :: rest) [] held =
      liftM ((signature I).query (.inl ⟨Core.sample, _, _, admitted, given⟩)) >>= fun reply =>
        (fun others : Held I => (others.1, others.2)) <$>
          Local.runs place rest [] (encode I.carrier _ reply :: held) := by
    show ((fun value => (value :: held, [])) <$>
      place.operation [] held Core.sample.key statics own) >>= _ = _
    rw [show place.operation [] held Core.sample.key statics own =
      evalOperation I bench.environment bench.naturals [] held Core.sample.key statics own from by
        rw [← environment, ← naturals]; rfl, run]
    simp only [perform, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl
  rw [step, resolved_sample _ rfl coin, written]

/-! ## A computation and a call -/

/-- **What an action gives where it stands is a value of its type**, for the group that holds
what the action reads: an action of everyone and one of a role's own alike. -/
theorem acted_reads {d : Description} {bench : Bench I} {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    {context : List Bound} {readers : Holders} {effects : Interface} {task own : Action}
    {type : Ty}
    (typed : Joint.action d 0 context readers effects task = .ok (⟨readers, type⟩ :: context))
    {names : GroupLevels} (viewed : task.local names = .ok own) {types : List Ty}
    {held : List (Val I.carrier)}
    (aligned : Aligned (wholeLevels (context.map (·.type)).length) (context.map (·.type)) names
      types)
    (reads : ReadsAll I (groundAll bench.naturals bench.environment.families [] types) held)
    {value : Val I.carrier} (gives : actionMeaning bench [] held own = pure value) :
    Demonstrandum.Reads I (type.eval bench.naturals bench.environment.families []) value := by
  obtain ⟨same, checked⟩ :=
    action_checked typed (fun _ _ found => aligned.wholePosition found) viewed
  have typeEq : type = (statementOf own).type := by
    injection same with head _
    injection head
  have safe := checkStatement_safe (I := I) d.place bindings bench.environment bench.naturals
    fits (statementOf own) effects [] types held checked reads
  rw [evalStatement_statementOf, gives] at safe
  exact typeEq ▸ safe

/-- An action that performs nothing gives, where it stands, the value that an author says it
gives. -/
theorem pure_of_quiet {bench : Bench I} {held : List (Val I.carrier)} {own : Action}
    {value : Val I.carrier} {outcome : Except Ending (Val I.carrier)}
    (quietly : actionMeaning bench [] held own = orEnd outcome)
    (gives : valueOf I (nothingKnown I) (acted bench held own) = some value) :
    actionMeaning bench [] held own = pure value := by
  rw [← actionMeaning_eq, quietly, valueOf_orEnd] at gives
  cases outcome with
  | error which => cases gives
  | ok found =>
    cases gives
    exact quietly

/-- The run of steps after an action of a role's own that gives a value: nothing on the wire, and
the value held. -/
theorem own_run {place : LocalPlace I} {bench : Bench I}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals) {held : List (Val I.carrier)} {own : Action}
    {value : Val I.carrier} (gives : actionMeaning bench [] held own = pure value)
    (rest : List Local) :
    Local.runs place (.own own :: rest) [] held =
      (fun others : Held I => (others.1, others.2)) <$>
        Local.runs place rest [] (value :: held) := by
  show ((fun value => (value :: held, [])) <$> place.action [] held own) >>= _ = _
  rw [action_bench environment naturals, gives, map_pure, pure_bind]
  rfl

/-- The run of steps after an action of everyone that gives a value: nothing on the wire, and the
value held. -/
theorem shared_run {place : LocalPlace I} {bench : Bench I}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals) {held : List (Val I.carrier)} {own : Action}
    {value : Val I.carrier} (gives : actionMeaning bench [] held own = pure value)
    (rest : List Local) :
    Local.runs place (.shared own :: rest) [] held =
      (fun others : Held I => (others.1, others.2)) <$>
        Local.runs place rest [] (value :: held) := by
  show ((fun value => (value :: held, [])) <$> place.action [] held own) >>= _ = _
  rw [action_bench environment naturals, gives, map_pure, pure_bind]
  rfl

end

end Demonstrandum.Source.Round
