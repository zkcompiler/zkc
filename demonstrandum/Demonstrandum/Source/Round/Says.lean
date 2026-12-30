module

public import Demonstrandum.Source.Round.Speaks
public import Demonstrandum.Source.Round.Writing

/-!
# The steps of a group that speaks

The roles that speak say values that they hold, commit to messages, are given the challenges,
sample, and compute. Each of these steps is taken here as the induction on the pairing takes it
(`Round.Paired`): the run of the steps that begin with it, at a writing (`Round.Writing.run`), is
the leaf of a speaker and then the run of the steps after it, with one value more that the group
holds.

What makes each step stand is the type of what the group holds. The check of a description types
its steps in the joint environment, and the group holds the values of it that its roles hold, so
the types of the joint environment are the types of what the group holds (`Round.Aligned` at
`Round.wholeLevels`), and a value that the check found at a type reads at that type.

- A checked operation, at values that read at the types in scope, is its node performed, and the
  node holds the values at its arguments (`Round.operation_stands`). It holds in the positions of
  a group (`Round.operation_checked`).
- **A value said** is a value of the type of the step, and the step says it as the message that the
  writing gives (`Round.said_run`).
- **A message committed** is a payload of the label of the step, where the group holds one: the step
  says it as the message that the writing gives, and the group holds its handle
  (`Round.pledged_run`).
- **A challenge awaited** is a coin of the type of the step (`Round.given_run`), under any number of
  public naturals.
- **A row of challenges awaited** is the challenges of its rounds, one round after the other, and
  the group holds the sequence of them (`Round.row_awaited`). It is stated as what the speaker
  passes, since a row has as many leaves as its rounds have challenges.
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

/-! ## A value said -/

/-- **A value said** is a value of the type of the step, which the group holds at the position of
the step. The run of the steps that begin with the step says it as a message that reads back as it,
and goes on with it held. -/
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
    (reads : ReadsAll I (groundAll bench.naturals bench.environment.families [] types) held)
    {Message : Type} {At : OracleLabel → Type} {writing : Writing I Message At}
    (writes : writing.Writes (.said (type.eval bench.naturals bench.environment.families []))) :
    ∃ value : El I.carrier (type.eval bench.naturals bench.environment.families []),
      held[position]? = some (encode I.carrier _ value) ∧
      ∀ (rest : List Local) (tape : Tape I) (count : Nat), ∃ message,
        writing.reading.said (type.eval bench.naturals bench.environment.families []) message =
          some value ∧
        writing.run tape (Local.runs place (.say type position :: rest) [] held) count =
          (Speaking.say message >>= fun _ => writing.run tape
            ((fun others : Held I => (others.1, encode I.carrier _ value :: others.2)) <$>
              Local.runs place rest [] (encode I.carrier _ value :: held)) count) := by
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
      refine ⟨value, rfl, fun rest tape count => ?_⟩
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
      obtain ⟨message, reply, spoken, heard⟩ :=
        writes (isData_coinOf Core.send [] [_] rfl admitted) value
          ⟨Core.send, _, _, admitted, (value, ())⟩ rfl rfl count
      refine ⟨message, heard, ?_⟩
      rw [step]
      exact writing.run_say tape (show Core.send.key ≠ Core.sample.key by decide) spoken _

/-! ## A message committed -/

/-- **A message committed**, where the group holds a payload of the label of the step at the
position of the step. The run of the steps that begin with the step says it as a message behind
which that payload stands, after the messages committed before it. It goes on with one payload more
committed and with the handle held, whose name is the number of the payloads before. -/
theorem pledged_run {d : Description} {place : LocalPlace I} {bench : Bench I} {scale : Scale}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals)
    (scaled : scale = ⟨bench.naturals, bench.environment.families⟩)
    {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    {context : List Bound} {names : GroupLevels} {types : List Ty} {held : List (Val I.carrier)}
    {kind : Key} {statics : StaticArgs} {allowed : Interface} {joint position : Nat}
    (checked : d.place.checkStatement allowed 0 (context.map (·.type))
      (.op (.handle kind statics.naturals statics.families) (.ofKind kind .send) statics
        [joint]) = .ok ())
    (viewed : names.position joint = .ok position)
    (aligned : Aligned (wholeLevels (context.map (·.type)).length) (context.map (·.type)) names
      types)
    (reads : ReadsAll I (groundAll bench.naturals bench.environment.families [] types) held)
    {payload : PayloadOf I (scale.label kind statics)}
    (present : held[position]? = some (encode I.carrier _ payload))
    {Message : Type} {At : OracleLabel → Type} {writing : Writing I Message At}
    (writes : writing.Writes (.committed (scale.label kind statics)))
    (before : Handles OracleLabel At) :
    ∃ message stood,
      writing.reading.committed before (scale.label kind statics) message = some stood ∧
      writing.behind.name before (scale.label kind statics) stood =
        (writing.payloads before).length ∧
      writing.payloads (before ++ [⟨scale.label kind statics, stood⟩]) =
        writing.payloads before ++ [⟨scale.label kind statics, payload⟩] ∧
      ∀ (rest : List Local) (tape : Tape I),
        writing.run tape (Local.runs place (.sayHandle kind statics position :: rest) [] held)
            (writing.payloads before).length =
          (Speaking.say message >>= fun _ => writing.run tape
            ((fun others : Held I => (others.1,
                handleAt (scale.label kind statics) (writing.behind.name before _ stood) ::
                  others.2)) <$>
              Local.runs place rest []
                (handleAt (scale.label kind statics) (writing.behind.name before _ stood) ::
                  held))
            (writing.payloads (before ++ [⟨scale.label kind statics, stood⟩])).length) := by
  subst scaled
  have renamed := operation_checked (names := names) (own := [position]) checked
    (fun _ _ found => aligned.wholePosition found) (by rw [List.mapM_cons, viewed]; rfl)
  obtain ⟨declaration, admitted, given, found, declared, run, -, located, decoded⟩ :=
    operation_stands fits [] renamed reads
  have foundIs : [encode I.carrier _ payload] = found := by
    simp only [valuesAt, present] at located
    exact Option.some.inj located
  subst foundIs
  let operation : Operation I := ⟨declaration, _, _, admitted, given⟩
  have key : operation.declaration.key = .ofKind kind .send :=
    Vocabulary.operationInScope?_key declared
  have labelled : operation.label kind =
      (⟨bench.naturals, bench.environment.families⟩ : Scale).label kind statics := by
    unfold Scale.label
    rw [Ty.evalAll_eq_map]
  obtain ⟨message, reply, stood, spoken, replied, heard, named, stands⟩ :=
    writes kind operation key labelled payload (encodeAll_of_decodeAll I.carrier _ _ _ decoded)
      before
  have more := (writing.append before _).trans (congrArg (writing.payloads before ++ ·) stands)
  refine ⟨message, stood, heard, named, more, fun rest tape => ?_⟩
  have step : Local.runs place (.sayHandle kind statics position :: rest) [] held =
      liftM ((signature I).query (.inl operation)) >>= fun reply =>
        (fun others : Held I => (others.1, encode I.carrier _ reply :: others.2)) <$>
          Local.runs place rest [] (encode I.carrier _ reply :: held) := by
    show ((fun handle => (handle :: held, [handle])) <$>
      place.operation [] held (.ofKind kind .send) statics [position]) >>= _ = _
    rw [show place.operation [] held (.ofKind kind .send) statics [position] =
      evalOperation I bench.environment bench.naturals [] held (.ofKind kind .send) statics
        [position] from by rw [← environment, ← naturals]; rfl, run]
    simp only [perform, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl
  rw [step, writing.run_say tape (by rw [key]; exact nofun) spoken, replied, named, more,
    List.length_append]
  rfl

/-! ## A challenge awaited -/

/-- **A challenge awaited** is a coin of the type of the step, under any public naturals. The run of
the steps that begin with the step awaits it and goes on with it held, whatever follows the
steps. -/
theorem given_run {d : Description} {place : LocalPlace I} {bench : Bench I}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals) {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals) (indices : List Nat)
    {type : Ty} (grounded : TypeGrounded d.place indices.length Core.coin.statics type)
    (held : List (Val I.carrier)) :
    ∃ coin : GroundTy.isCoin v.coinType
        (type.eval bench.naturals bench.environment.families indices) = true,
      ∀ {Message : Type} {At : OracleLabel → Type} (writing : Writing I Message At) {α : Type}
        (rest : List Local) (next : Held I → Process I α) (tape : Tape I) (count : Nat),
        writing.run tape (Local.runs place (.given type :: rest) indices held >>= next) count =
          (Speaking.await ⟨type.eval bench.naturals bench.environment.families indices, coin⟩ >>=
            fun value : El I.carrier
                (type.eval bench.naturals bench.environment.families indices) =>
              writing.run tape
                (((fun others : Held I => (others.1, encode I.carrier _ value :: others.2)) <$>
                  Local.runs place rest indices (encode I.carrier _ value :: held)) >>= next)
                count) := by
  obtain ⟨admitted, node⟩ :=
    nodeAt_of_grounded fits indices (declaration := Core.getCoin) rfl rfl rfl grounded
  have coin : GroundTy.isCoin v.coinType
      (type.eval bench.naturals bench.environment.families indices) = true :=
    isCoin_coinOf Core.getCoin [] [_] rfl admitted
  refine ⟨coin, fun writing _ rest next tape count => ?_⟩
  rw [runs_operation environment naturals rest indices held rfl, operation_node held node, perform,
    bind_map_left, bind_assoc]
  exact writing.run_coin tape (operation := coreNode Core.getCoin rfl _ admitted) rfl coin _ count

/-! ## A row of challenges -/

section Awaited

variable [∀ type, SampleableType (CoinOf I type)] {d : Description} {place : LocalPlace I}
  {bench : Bench I} {scale : Scale} {Message : Type} {At : OracleLabel → Type}
  (writing : Writing I Message At) (answer : QueryImpl (signature I) (OptionT ProbComp))
  (tape : Tape I) (kept : Nat) {α Transcript : Type} {good : Transcript → α × Nat → Prop}
  {error : ENNReal}

/-- **The challenges of a round awaited**: where what follows them passes what the round hears after
each values of them, the steps that are given them and then what follows pass the challenges and
then the rest. -/
theorem challenges_awaited (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals)
    (scaled : scale = ⟨bench.naturals, bench.environment.families⟩)
    {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals) {indices : List Nat} :
    (steps : List Local) → steps.all isChallenge = true →
    (∀ type, .given type ∈ steps →
      TypeGrounded d.place indices.length Core.coin.statics type) →
    ∀ (held : List (Val I.carrier))
      {after : ElAll I.carrier (challengeTypes scale indices steps) →
        Hearing Message (CoinTypeOf v) (CoinOf I) Transcript} {next : Held I → Process I α},
    (∀ values ended, ended.2 = encodeAll I.carrier _ values →
      FailsAtMost answer uniformly (after values) (writing.run tape (next ended) kept) good
        error) →
    FailsAtMost answer uniformly ((challenges I (challengeTypes scale indices steps)).bind after)
      (writing.run tape (Local.runs place steps indices held >>= next) kept) good error := by
  subst scaled
  intro steps
  induction steps with
  | nil => exact fun _ _ held _ _ each => each () (held, []) rfl
  | cons step rest ih =>
    intro given grounded held after next each
    cases step with
    | given type =>
      obtain ⟨coin, run⟩ :=
        given_run environment naturals fits indices (grounded type (.head _)) held
      have first : (challenges I (challengeTypes ⟨bench.naturals, bench.environment.families⟩
          indices (.given type :: rest))).bind after =
          .coin ⟨type.eval bench.naturals bench.environment.families indices, coin⟩
            fun value => (challenges I (challengeTypes _ indices rest)).bind fun others =>
              after (value, others) :=
        (Hearing.bind_assoc _ _ _).trans ((challenge_bind coin _).trans
          (congrArg _ (funext fun value => Hearing.bind_map (value, ·) after _)))
      rw [run writing rest next tape kept, first]
      refine FailsAtMost.coin fun value => ?_
      rw [bind_map_left]
      exact ih (Bool.and_eq_true_iff.mp given).2
        (fun other member => grounded other (.tail _ member)) _
        fun values ended shaped => each (value, values) _ (congrArg (_ :: ·) shaped)
    | _ => exact nomatch given

/-- **Rounds that each await the challenges of their types await a row**, where the state of the
rounds stays as it is. -/
theorem rounds_awaited {State : Type} (state : State)
    (body : Nat → State → Process I (State × Val I.carrier)) :
    (count first : Nat) → (types : Fin count → List GroundTy) →
    (∀ (round : Fin count)
      {after : ElAll I.carrier (types round) →
        Hearing Message (CoinTypeOf v) (CoinOf I) Transcript}
      {next : State × Val I.carrier → Process I α},
      (∀ values, FailsAtMost answer uniformly (after values)
        (writing.run tape (next (state, .tuple (encodeAll I.carrier _ values))) kept) good
          error) →
      FailsAtMost answer uniformly ((challenges I (types round)).bind after)
        (writing.run tape (body (first + round) state >>= next) kept) good error) →
    ∀ {after : ((round : Fin count) → ElAll I.carrier (types round)) →
        Hearing Message (CoinTypeOf v) (CoinOf I) Transcript}
      {next : State × List (Val I.carrier) → Process I α},
    (∀ row, FailsAtMost answer uniformly (after row)
      (writing.run tape (next (state, List.ofFn fun round =>
        .tuple (encodeAll I.carrier (types round) (row round)))) kept) good error) →
    FailsAtMost answer uniformly ((challengeRow I count types).bind after)
      (writing.run tape (roundsFrom body count first state >>= next) kept) good error
  | 0, _, _, _, _, _, ends => ends fun round => round.elim0
  | count + 1, first, types, each, after, next, ends => by
    have later : ∀ (round : Fin count)
        {after : ElAll I.carrier (types round.succ) →
          Hearing Message (CoinTypeOf v) (CoinOf I) Transcript}
        {next : State × Val I.carrier → Process I α},
        (∀ values, FailsAtMost answer uniformly (after values)
          (writing.run tape (next (state, .tuple (encodeAll I.carrier _ values))) kept) good
            error) →
        FailsAtMost answer uniformly ((challenges I (types round.succ)).bind after)
          (writing.run tape (body (first + 1 + round) state >>= next) kept) good error := by
      intro round after next owed
      have here := each round.succ owed
      rwa [show first + (round.succ : Fin (count + 1)).val = first + 1 + round.val by
        rw [Fin.val_succ]; omega] at here
    simp only [roundsFrom, bind_assoc, challengeRow, Hearing.bind_assoc]
    refine each 0 fun values => ?_
    rw [Hearing.bind_map, bind_map_left]
    refine rounds_awaited state body count (first + 1) (fun round => types round.succ) later
      fun row => ?_
    have whole := ends (Fin.cons values row)
    rw [List.ofFn_succ] at whole
    exact whole

/-- **A row of challenges awaited**: the run of the steps that begin with the loop of a row passes
the row and then what the steps after it pass, with the sequence of its rounds held. -/
theorem row_awaited (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals)
    (scaled : scale = ⟨bench.naturals, bench.environment.families⟩)
    {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals) {count : Size}
    (counted : d.place.sizes 0 count = true) {body : List Local}
    (given : body.all isChallenge = true)
    (grounded : ∀ type, .given type ∈ body → TypeGrounded d.place 2 Core.coin.statics type)
    (rest : List Local) (held : List (Val I.carrier))
    {good : Transcript → Held I × Nat → Prop}
    {after : ((round : Fin (scale.size count)) → ElAll I.carrier (rowTypes scale count body round))
      → Hearing Message (CoinTypeOf v) (CoinOf I) Transcript}
    (each : ∀ row, FailsAtMost answer uniformly (after row)
      (writing.run tape ((fun others : Held I =>
          (others.1, encode I.carrier (rowType _ _) row :: others.2)) <$>
        Local.runs place rest [] (encode I.carrier (rowType _ _) row :: held)) kept) good error) :
    FailsAtMost answer uniformly
      ((challengeRow I (scale.size count) (rowTypes scale count body)).bind after)
      (writing.run tape (Local.runs place (.loop count [] [] (.mk body []) :: rest) [] held) kept)
      good error := by
  have sizedHere : sized place.naturals [] count = .ok (scale.size count) := by
    rw [naturals, scaled]
    refine sized_of_wellScoped _ _ _ ?_
    rw [fits.naturals]
    exact Place.wellScoped_of_sizes counted
  have run : Local.runs place (.loop count [] [] (.mk body []) :: rest) [] held =
      roundsFrom (fun round => groupRound place body [] 0 [] held (scale.size count) round [])
          (scale.size count) 0 (.tuple []) >>= fun out =>
        (fun others : Held I => (others.1, .sequence out.2.toArray :: others.2)) <$>
          Local.runs place rest [] (.sequence out.2.toArray :: held) := by
    show Local.run place _ [] held >>= _ = _
    rw [Local.run_loop place count [] [] body [] [] held [] [] _ (fun _ => []) sizedHere rfl rfl
      (fun _ _ => rfl), bind_assoc]
    refine bind_congr fun out => ?_
    show pure _ >>= _ = _
    rw [pure_bind]
    rfl
  rw [run]
  refine rounds_awaited writing answer tape kept (.tuple [] : Val I.carrier) _ _ 0 _
    (fun round after next owed => ?_) fun row => ?_
  · rw [Nat.zero_add]
    have here := groupRound_eq place body [] [] held (scale.size count) round.val [] []
    rw [show groupRound place body [] 0 [] held (scale.size count) round.val [] (.tuple []) = _
      from here, bind_assoc]
    refine challenges_awaited writing answer tape kept environment naturals scaled fits
      (indices := [round.val, scale.size count - round.val - 1]) body given grounded _
      fun values ended shaped => ?_
    rw [shaped]
    exact owed values
  · have ends := each row
    rw [encode_row] at ends
    exact ends

end Awaited

/-! ## A sample -/

/-- **A sample** is the value of the tape at its first place, a value of the type of the step. The
run of the steps that begin with the step says nothing for it, and goes on with it held at the tape
after that place. -/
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
    (tape : Tape I) :
    ∃ value : El I.carrier (type.eval bench.naturals bench.environment.families []),
      ∀ {Message : Type} {At : OracleLabel → Type} (writing : Writing I Message At)
        (rest : List Local) (count : Nat),
        writing.run tape
            (Local.runs place (.perform type Core.sample.key statics own :: rest) [] held) count =
          writing.run tape.rest ((fun others : Held I => (others.1, others.2)) <$>
            Local.runs place rest [] (encode I.carrier _ value :: held)) count := by
  have renamed := operation_checked checked (fun _ _ found => aligned.wholePosition found) viewed
  obtain ⟨declaration, admitted, given, found, declared, run, replies, -, -⟩ :=
    operation_stands fits [] renamed reads
  have isSample : Core.sample = declaration := Option.some.inj declared
  subst isSample
  have coin := sample_isCoin (I := I) ⟨Core.sample, _, _, admitted, given⟩ rfl
  refine ⟨cast (congrArg (El I.carrier) replies) (tape 0 ⟨_, coin⟩), fun writing rest count => ?_⟩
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
  rw [step, writing.run_sample tape rfl coin, encode_cast replies]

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
