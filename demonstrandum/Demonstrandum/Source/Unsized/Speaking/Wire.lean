module

public import Demonstrandum.Bridge.Line.LineReader
public import Demonstrandum.Source.Unsized.Speaking.Protocol

/-!
# What a protocol that speaks puts on the wire, and what it samples

The rules for a value that a role of the group says, for a coin that it is given and for a sample
of its own (`Talk.Speaks.said`, `Talk.Speaks.given`, `Talk.Speaks.sample`). What follows a coin is
owed at every coin, and what follows a sample at every value of it. What is asked of a step beside
its value is closed: that its type is one that the operation takes, which the check of the
description asks too.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum Demonstrandum.Unsized OracleSpec OracleComp
open Demonstrandum.Source.Round (speakers ofValues_decoded)

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **Whether the types that an operation of the core with one parameter takes include a type** as
it is written at a number of public naturals in a description. -/
def takes (root : ResolvedDescription) (indices : Nat) (statics : OperationStatics) (type : Ty) :
    Bool :=
  (root.source.place.staticRules indices statics.signature ⟨[], [type]⟩).all (·.1)

theorem grounded_of_takes {root : ResolvedDescription} {indices : Nat} {statics : OperationStatics}
    {type : Ty} (taken : takes root indices statics type = true) :
    TypeGrounded root.source.place indices statics type :=
  fun rule member => List.all_eq_true.mp taken rule member

/-- A type that can be heard can be said. -/
theorem send_of_receive {type : GroundTy} (admitted : admits v Core.receive [] [type] = true) :
    admits v Core.send [] [type] = true := by
  simp only [admits, Bool.and_eq_true] at admitted ⊢
  exact ⟨⟨⟨beq_self_eq_true _, rfl⟩, admitted.1.2⟩, rfl⟩

/-- **A value said**, of a speaker whose operations are read as what they put on the wire. -/
theorem said_wire (environment : Environment I) (naturals indices : List Nat)
    {held : List (Val I.carrier)} {type : Ty} {position : Nat}
    (value : El I.carrier (type.eval naturals environment.families indices))
    (admitted : admits v Core.send [] [type.eval naturals environment.families indices] = true)
    (found : held[position]? = some (encode I.carrier _ value)) {α : Type}
    (rest : Val I.carrier → Process I α) :
    simulateQ (classify I) (evalOperation I environment naturals indices held Core.send.key
        ⟨[], [type]⟩ [position] >>= rest) =
      (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inl (.say (encode I.carrier _ value)))) : LineSpeaking I Unit) >>= fun _ =>
          simulateQ (classify I) (rest (.tuple [])) := by
  have run : evalOperation I environment naturals indices held Core.send.key ⟨[], [type]⟩
      [position] = encode I.carrier _ <$>
        perform (⟨Core.send, [], [_], admitted, (value, ())⟩ : Operation I) := by
    unfold evalOperation
    have built : (do
        let sizes ← (([] : List Size).mapM (sized naturals indices))
        let found ← inScope (valuesAt held [position])
        Operation.ofValues I Core.send.key sizes
          ([type].map (·.eval naturals environment.families indices)) found :
        Except Ending (Operation I)) =
          .ok ⟨Core.send, [], [type.eval naturals environment.families indices], admitted,
            (value, ())⟩ := by
      simp only [valuesAt, found]
      exact ofValues_decoded (key := Core.send.key) (declaration := Core.send) (naturals := [])
        (types := [type.eval naturals environment.families indices]) rfl admitted
        (arguments := (value, ()))
        (decodeAll_encodeAll I.carrier [type.eval naturals environment.families indices]
          (value, ()))
    dsimp only
    rw [built]
  have sent : simulateQ (classify I)
      (perform (⟨Core.send, [], [_], admitted, (value, ())⟩ : Operation I)) =
        ((liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
          (.inl (.say (encode I.carrier _ value)))) : LineSpeaking I Unit) >>= fun _ => pure ()) :=
    (simulateQ_query (classify I) ((signature I).query (.inl _))).trans
      ((id_map _).trans (classify_send _ rfl rfl rfl))
  rw [run, bind_map_left, simulateQ_bind, sent]
  exact (bind_assoc _ _ _).trans (congrArg _ (funext fun _ => pure_bind _ _))

/-- **A coin given**, of the same speaker. -/
theorem given_wire (environment : Environment I) (naturals indices : List Nat)
    (held : List (Val I.carrier)) {type : Ty} {operation : Operation I}
    (node : nodeAt (I := I) environment.families naturals indices Core.getCoin.key ⟨[], [type]⟩ =
      some operation) (key : operation.declaration.key = Core.getCoin.key)
    (coin : GroundTy.isCoin v.coinType operation.reply = true) {α : Type}
    (rest : Val I.carrier → Process I α) :
    simulateQ (classify I) (evalOperation I environment naturals indices held Core.getCoin.key
        ⟨[], [type]⟩ [] >>= rest) =
      (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inl (.coin ⟨operation.reply, coin⟩))) : LineSpeaking I _) >>= fun value =>
          simulateQ (classify I) (rest (encode I.carrier operation.reply value)) := by
  have drawn : simulateQ (classify I) (perform operation) =
      (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inl (.coin ⟨operation.reply, coin⟩))) : LineSpeaking I _) :=
    (simulateQ_query (classify I) ((signature I).query (.inl operation))).trans
      ((id_map _).trans (classify_getCoin operation key coin))
  rw [Demonstrandum.Source.Round.operation_node held node, bind_map_left, simulateQ_bind, drawn]
  rfl

/-- **A sample**, of the same speaker: it is an operation of the speaker's own. -/
theorem sample_wire (environment : Environment I) (naturals indices : List Nat)
    (held : List (Val I.carrier)) {type : Ty} {operation : Operation I}
    (node : nodeAt (I := I) environment.families naturals indices Core.sample.key ⟨[], [type]⟩ =
      some operation) (key : operation.declaration.key = Core.sample.key) {α : Type}
    (rest : Val I.carrier → Process I α) :
    simulateQ (classify I) (evalOperation I environment naturals indices held Core.sample.key
        ⟨[], [type]⟩ [] >>= rest) =
      (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inr (.inl operation))) : LineSpeaking I _) >>= fun value =>
          simulateQ (classify I) (rest (encode I.carrier operation.reply value)) := by
  have passed : classify I (.inl operation) = liftM ((wireSpec (Val I.carrier) (CoinOf I) +
      signature I).query (.inr (.inl operation))) := by
    have first : (Core.sample.key = Core.send.key) = False := eq_false (by decide)
    have second : (Core.sample.key = Core.getCoin.key) = False := eq_false (by decide)
    simp only [classify, key, first, second, ite_false]
  have asked : simulateQ (classify I) (perform operation) =
      (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inr (.inl operation))) : LineSpeaking I _) :=
    (simulateQ_query (classify I) ((signature I).query (.inl operation))).trans
      ((id_map _).trans passed)
  rw [Demonstrandum.Source.Round.operation_node held node, bind_map_left, simulateQ_bind, asked]
  rfl

/-- **An operation of a speaker's own** that is answered with a value: what follows is owed at
every value. -/
theorem passes_own {Message CoinType : Type} {Coin : CoinType → Type} {ι : Type}
    {own : OracleSpec.{0, 0} ι} {α Transcript : Type} [DecidableEq CoinType]
    {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)}
    {hearing : Hearing Message CoinType Coin Transcript} {asked : ι}
    {rest : own.Range asked → Demonstrandum.Speaking own Message Coin α}
    {good : Transcript → α → Prop} (answered : none ∉ support (answer asked).run)
    (later : ∀ value, FailsAtMost answer source hearing (rest value) good 0) :
    FailsAtMost answer source hearing
      (liftM ((wireSpec Message Coin + own).query (.inr asked)) >>= rest) good 0 := by
  unfold FailsAtMost
  rw [Speaking.said_own, nonpos_iff_eq_zero, prEvent_eq_zero_iff]
  intro ended inside
  rw [OptionT.run_bind] at inside
  simp only [Option.elimM, support_bind, Set.mem_iUnion] at inside
  obtain ⟨reply, member, inside⟩ := inside
  cases reply with
  | none => exact absurd member answered
  | some value =>
    have passed := later value
    unfold FailsAtMost at passed
    rw [nonpos_iff_eq_zero, prEvent_eq_zero_iff] at passed
    exact passed ended inside

/-- An operation that stands where a description is decided stands where its public verifiers
run. -/
theorem site_node {root : ResolvedDescription} {sizes : List Nat}
    (counted : sizes.length = naturalsOf root) (answers : QueryImpl (Asks I) Id)
    {indices : List Nat} {key : OperationKey} {statics : StaticArgs} {operation : Operation I}
    (stood : nodeAt (I := I) (benchOf I root sizes).environment.families
      (benchOf I root sizes).naturals indices key statics = some operation) :
    nodeAt (I := I) (siteOf I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) root
        sizes).place.environment.families (siteOf I (decode I.carrier)
          (fixedAnswers (Val I.carrier) answers) root sizes).place.naturals indices key statics =
      some operation := by
  have place := place_bench (I := I) counted root.source.signature.verifiers
    (List.range root.source.signature.roles.length)
  dsimp only [siteOf]
  rw [place.1, place.2]
  exact stood

/-! ## The rules -/

variable [∀ type, SampleableType (CoinOf I type)] {answers : QueryImpl (Asks I) Id}
  {root : ResolvedDescription} {callees : List (Exported v × List Nat)}
  {answer : Answering I} {sizes addresses : List Nat}
  {counted : sizes.length = naturalsOf root} {indices : List Nat} {node : LayoutNode}
  {rest : List LayoutNode} {joint : List (Val I.carrier)}
  {after : List (Val I.carrier) → Prop} {bound : Ty} {wire : List Ty} {blocks : List LayoutBlock}

/-- **A value that a role of the group says.** What is asked is that it stands in scope, at the
type of the step as an author writes it. -/
theorem Talk.Speaks.said (supported : Supported v root) {sender : Nat} {type : Ty} {position : Nat}
    {ground : GroundTy} {value : El I.carrier ground}
    (shape : node = .node (.send sender type position) [⟨.everyone, bound⟩] wire blocks)
    (among : (speakers root).contains sender = true)
    (taken : takes root indices.length Core.receive.statics type = true)
    (none : (benchOf I root sizes).environment.families = [])
    (typed : type.tidy (benchOf I root sizes).naturals [] indices = ground)
    (found : joint[position]? = some (encode I.carrier ground value))
    (later : (talkOf answers root callees answer sizes addresses counted).Speaks indices rest
      (encode I.carrier ground value :: joint) after) :
    (talkOf answers root callees answer sizes addresses counted).Speaks indices (node :: rest)
      joint after := by
  subst shape
  have typed : type.eval (benchOf I root sizes).naturals (benchOf I root sizes).environment.families
      indices = ground := by rw [none, ← Ty.tidy_eq, typed]
  subst typed
  obtain ⟨bindings, fits⟩ := fits_root (I := I) supported.1 counted
  obtain ⟨admitted, stood⟩ := nodeAt_of_grounded fits indices (declaration := Core.receive) rfl rfl
    rfl (grounded_of_takes taken)
  refine Talk.Speaks.cons (middle := (· = encode I.carrier _ value :: joint)) ?_
    fun _ same => same ▸ later
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  have inside : (talkOf answers root callees answer sizes addresses counted).has sender = true :=
    among
  simp only [LayoutNode.view, inside, ↓reduceIte, Bool.false_eq_true] at mine theirs
  obtain ⟨here, viewed, mine⟩ := Check.of_bind mine
  cases mine
  cases theirs
  have held : (valuesOf names.levels joint)[here]? = some (encode I.carrier _ value) :=
    (stands.lives _ _ viewed).trans found
  have runs : simulateQ (classify I) (Local.runs (talkOf answers root callees answer sizes addresses
      counted).place [.say type here] indices (valuesOf names.levels joint)) =
        (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
          (.inl (.say (encode I.carrier _ value)))) : LineSpeaking I Unit) >>= fun _ =>
            pure (encode I.carrier _ value :: valuesOf names.levels joint,
              [encode I.carrier _ value]) := by
    rw [Local.runs_single]
    simp only [Local.run, LocalPlace.operation]
    rw [(talkOf answers root callees answer sizes addresses counted).environment,
      (talkOf answers root callees answer sizes addresses counted).naturals]
    refine (said_wire _ _ indices value (send_of_receive admitted) held _).trans ?_
    refine congrArg _ (funext fun _ => ?_)
    rw [held]
    exact simulateQ_pure _ _
  have means : meaning (talkOf answers root callees answer sizes addresses counted).site
      (talkOf answers root callees answer sizes addresses counted).children
      (.node (.send sender type position) [⟨.everyone, bound⟩] wire blocks) indices (masked, ()) =
        .hear fun message => match decode I.carrier (type.eval (benchOf I root sizes).naturals
            (benchOf I root sizes).environment.families indices) message with
          | some value => .done ⟨(encode I.carrier _ value :: masked, ()), True,
              [encode I.carrier _ value]⟩
          | Option.none => .reject := by
    unfold meaning
    dsimp only [talkOf]
    rw [site_node counted answers stood]
    dsimp only [heardWhole, siteOf]
    rw [keeping_fixedAnswers, nodeHearing, hearingAtBy_receive _ _ _ rfl]
    refine congrArg Hearing.hear (funext fun message => ?_)
    cases read : decode I.carrier (type.eval (benchOf I root sizes).naturals
      (benchOf I root sizes).environment.families indices) message with
    | none =>
      have same : decode I.carrier (coreNode (I := I) Core.receive rfl _ admitted).reply message =
        Option.none := read
      dsimp only
      rw [same]
      rfl
    | some reply =>
      have same : decode I.carrier (coreNode (I := I) Core.receive rfl _ admitted).reply message =
        some reply := read
      dsimp only
      rw [same]
      rfl
  unfold Talk.Passes
  rw [means, runs]
  refine FailsAtMost.say ?_
  rw [decode_encode]
  exact FailsAtMost.pure ⟨trivial, _, rfl, stands.everyone _, rfl⟩

/-- **A coin that the group is given**: what follows is owed at every coin. -/
theorem Talk.Speaks.given (supported : Supported v root) {verifier : Nat} {type : Ty}
    {ground : GroundTy}
    (shape : node = .node (.coin verifier type) [⟨.everyone, bound⟩] wire blocks)
    (outside : (speakers root).contains verifier = false)
    (taken : takes root indices.length Core.coin.statics type = true)
    (none : (benchOf I root sizes).environment.families = [])
    (typed : type.tidy (benchOf I root sizes).naturals [] indices = ground)
    (later : ∀ coin : El I.carrier ground,
      (talkOf answers root callees answer sizes addresses counted).Speaks indices rest
        (encode I.carrier ground coin :: joint) after) :
    (talkOf answers root callees answer sizes addresses counted).Speaks indices (node :: rest)
      joint after := by
  subst shape
  have typed : type.eval (benchOf I root sizes).naturals (benchOf I root sizes).environment.families
      indices = ground := by rw [none, ← Ty.tidy_eq, typed]
  subst typed
  obtain ⟨bindings, fits⟩ := fits_root (I := I) supported.1 counted
  obtain ⟨draws, drawn⟩ := nodeAt_of_grounded fits indices (declaration := Core.coin) rfl rfl
    rfl (grounded_of_takes taken)
  obtain ⟨admitted, stood⟩ := nodeAt_of_grounded fits indices (declaration := Core.getCoin) rfl rfl
    rfl (grounded_of_takes taken)
  have coin : GroundTy.isCoin v.coinType (type.eval (benchOf I root sizes).naturals
      (benchOf I root sizes).environment.families indices) = true :=
    isCoin_coinOf Core.getCoin [] [_] rfl admitted
  refine Talk.Speaks.cons (middle := fun last => ∃ coin, last = encode I.carrier (type.eval
    (benchOf I root sizes).naturals (benchOf I root sizes).environment.families indices) coin ::
      joint) ?_ (by rintro _ ⟨coin, rfl⟩; exact later coin)
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  have inside : (talkOf answers root callees answer sizes addresses counted).has verifier = false :=
    outside
  simp only [LayoutNode.view, inside, ↓reduceIte, Bool.false_eq_true] at mine theirs
  cases mine
  cases theirs
  have runs : simulateQ (classify I) (Local.runs (talkOf answers root callees answer sizes addresses
      counted).place [.given type] indices (valuesOf names.levels joint)) =
        (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query (.inl (.coin
          ⟨type.eval (benchOf I root sizes).naturals (benchOf I root sizes).environment.families
            indices, coin⟩))) : LineSpeaking I _) >>= fun value =>
              pure (encode I.carrier (type.eval (benchOf I root sizes).naturals
                (benchOf I root sizes).environment.families indices) value ::
                  valuesOf names.levels joint, [encode I.carrier _ value]) := by
    rw [Local.runs_single]
    simp only [Local.run, LocalPlace.operation]
    rw [(talkOf answers root callees answer sizes addresses counted).environment,
      (talkOf answers root callees answer sizes addresses counted).naturals, map_eq_bind_pure_comp]
    refine (given_wire _ _ indices (valuesOf names.levels joint) stood rfl coin _).trans ?_
    exact congrArg _ (funext fun _ => simulateQ_pure _ _)
  have means : meaning (talkOf answers root callees answer sizes addresses counted).site
      (talkOf answers root callees answer sizes addresses counted).children
      (.node (.coin verifier type) [⟨.everyone, bound⟩] wire blocks) indices (masked, ()) =
        .coin ⟨type.eval (benchOf I root sizes).naturals (benchOf I root sizes).environment.families
          indices, coin⟩ fun value => .done ⟨(encode I.carrier _ value :: masked, ()), True,
            [encode I.carrier _ value]⟩ := by
    unfold meaning
    dsimp only [talkOf]
    rw [site_node counted answers drawn]
    dsimp only [heardWhole, siteOf]
    obtain ⟨_, heard⟩ := hearingAtBy_coin (decode I.carrier) (coreNode Core.coin rfl
      (type.eval (benchOf I root sizes).naturals (benchOf I root sizes).environment.families
        indices) draws) (fun reply => .done (encode I.carrier _ reply)) rfl
    rw [keeping_fixedAnswers, nodeHearing, heard]
    rfl
  unfold Talk.Passes
  rw [means, runs]
  exact FailsAtMost.coin fun value =>
    FailsAtMost.pure ⟨trivial, _, ⟨value, rfl⟩, stands.everyone _, rfl⟩

/-- **A sample of a role of the group**, which the role alone holds: what follows is owed at every
value. -/
theorem Talk.Speaks.sample (supported : Supported v root) {role : Nat} {type : Ty}
    {ground : GroundTy}
    (shape : node = .node (.perform role type Core.sample.key ⟨[], [type]⟩ [])
      [⟨.roles [role], bound⟩] wire blocks)
    (among : (speakers root).contains role = true)
    (taken : takes root indices.length Core.sample.statics type = true)
    (none : (benchOf I root sizes).environment.families = [])
    (typed : type.tidy (benchOf I root sizes).naturals [] indices = ground)
    (later : ∀ own : El I.carrier ground,
      (talkOf answers root callees answer sizes addresses counted).Speaks indices rest
        (encode I.carrier ground own :: joint) after) :
    (talkOf answers root callees answer sizes addresses counted).Speaks indices (node :: rest)
      joint after := by
  subst shape
  have typed : type.eval (benchOf I root sizes).naturals (benchOf I root sizes).environment.families
      indices = ground := by rw [none, ← Ty.tidy_eq, typed]
  subst typed
  obtain ⟨bindings, fits⟩ := fits_root (I := I) supported.1 counted
  obtain ⟨admitted, stood⟩ := nodeAt_of_grounded fits indices (declaration := Core.sample) rfl rfl
    rfl (grounded_of_takes taken)
  refine Talk.Speaks.cons (middle := fun last => ∃ own, last = encode I.carrier (type.eval
    (benchOf I root sizes).naturals (benchOf I root sizes).environment.families indices) own ::
      joint) ?_ (by rintro _ ⟨own, rfl⟩; exact later own)
  intro names reader last readerLast steps readerSteps masked mine theirs stands
  have inside : (talkOf answers root callees answer sizes addresses counted).has role = true :=
    among
  simp only [LayoutNode.view, inside, ↓reduceIte, Bool.false_eq_true, List.mapM_nil] at mine theirs
  cases mine
  cases theirs
  have binding : ∀ has : Nat → Bool, ∀ names : GroupLevels,
      names.bindAll has [⟨.roles [role], bound⟩] = names.bind (has role) := fun has names => by
    simp [GroupLevels.bindAll, Holders.heldBy]
  have runs : simulateQ (classify I) (Local.runs (talkOf answers root callees answer sizes addresses
      counted).place [.perform type Core.sample.key ⟨[], [type]⟩ []] indices
        (valuesOf names.levels joint)) =
        (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query (.inr (.inl
          (coreNode Core.sample rfl (type.eval (benchOf I root sizes).naturals
            (benchOf I root sizes).environment.families indices) admitted)))) :
              LineSpeaking I _) >>= fun value =>
              pure (encode I.carrier (type.eval (benchOf I root sizes).naturals
                (benchOf I root sizes).environment.families indices) value ::
                  valuesOf names.levels joint, []) := by
    rw [Local.runs_single]
    simp only [Local.run, LocalPlace.operation]
    rw [(talkOf answers root callees answer sizes addresses counted).environment,
      (talkOf answers root callees answer sizes addresses counted).naturals, map_eq_bind_pure_comp]
    refine (sample_wire _ _ indices (valuesOf names.levels joint) stood rfl _).trans ?_
    exact congrArg _ (funext fun _ => simulateQ_pure _ _)
  unfold Talk.Passes
  rw [runs, binding, binding, inside]
  exact passes_own (answer.samples _ rfl) fun value =>
    FailsAtMost.pure ⟨trivial, _, ⟨value, rfl⟩, stands.hidden true _ (.tuple []), rfl⟩

end

end Demonstrandum.Source.Law
