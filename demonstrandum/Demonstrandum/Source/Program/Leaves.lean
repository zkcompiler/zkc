module

public import Demonstrandum.Source.Program.Means
public import Demonstrandum.Source.Program.Scoped

/-!
# The code of a step with no code inside

Each local step that holds no other step: a message or a coin heard or given, a message said,
a private send and its receipt, a value passed inside the group, an action, an operation and a
told check. The code of each means its run (`Means`), where the step is written over the
naturals of the description (`StepScoped`) and the code's environment is linked to the place
of the run (`Linked`).
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {source : Place}
  {place : LocalPlace I} {environment : Environment I} {final : List CallSite}
  {scope : CodeScope} {values held wired : List (Val I.carrier)}

/-- The static arguments of an operation on one type of the description. -/
theorem StaticsScoped.single {type : Ty} (written : TypeScoped source type) (indices : Nat) :
    StaticsScoped source indices ⟨[], [type]⟩ :=
  ⟨rfl, fun _ member => by rw [List.mem_singleton.mp member]; exact written⟩

/-- **An operation whose reply the group holds and that is on the wire**: what is heard, drawn
or given, and the handle of an oracle message said. -/
theorem announced_means (linked : Linked source place environment final)
    (tied : Tied scope values held wired) (indices : List Nat) (type : Ty) {key : OperationKey}
    {statics : StaticArgs} {arguments places : List Nat}
    (written : StaticsScoped source indices.length statics)
    (mapped : arguments.mapM scope.position = .ok places) :
    Means environment (place.naturals ++ place.addresses) indices
      [.op type key statics places]
      ((fun value => (value :: held, [value])) <$>
        place.operation indices held key statics arguments)
      (scope.bind.onWire scope.depth) values wired := by
  intro rest result next agree
  rw [List.cons_append, List.nil_append, evalStatements_cons, evalStatement_op,
    linked.operation tied indices written mapped, bind_map_left]
  refine congrArg _ (funext fun value => ?_)
  refine agree (value :: values) (value :: held, [value]) ((tied.bind value).onWire ?_)
  rw [← tied.depth]
  exact atLevel_top value values

/-- **An operation whose reply the group holds off the wire.** -/
theorem performed_means (linked : Linked source place environment final)
    (tied : Tied scope values held wired) (indices : List Nat) (type : Ty) {key : OperationKey}
    {statics : StaticArgs} {arguments places : List Nat}
    (written : StaticsScoped source indices.length statics)
    (mapped : arguments.mapM scope.position = .ok places) :
    Means environment (place.naturals ++ place.addresses) indices
      [.op type key statics places]
      ((fun value => (value :: held, [])) <$>
        place.operation indices held key statics arguments)
      scope.bind values wired := by
  intro rest result next agree
  rw [List.cons_append, List.nil_append, evalStatements_cons, evalStatement_op,
    linked.operation tied indices written mapped, bind_map_left]
  refine congrArg _ (funext fun value => ?_)
  exact agree (value :: values) (value :: held, []) (by simpa using tied.bind value)

/-- One position of the group at its level in the code. -/
theorem mapM_level {value level : Nat} (leveled : scope.level value = .ok level) :
    [value].mapM scope.position = .ok [scope.at level] :=
  mapM_position scope [value] [level] (by rw [List.mapM_cons, leveled]; rfl)

/-- **A message said**: the send, and the value said, which the group keeps and which is on
the wire. -/
theorem say_means (linked : Linked source place environment final)
    (tied : Tied scope values held wired) (indices : List Nat) {type : Ty} {value level : Nat}
    (written : TypeScoped source type) (leveled : scope.level value = .ok level) :
    Means environment (place.naturals ++ place.addresses) indices
      [.op Core.unit Core.send.key ⟨[], [type]⟩ [scope.at level]]
      (Local.run place (.say type value) indices held)
      ((scope.extra.bindAt level).onWire level) values wired := by
  obtain ⟨said, here, there⟩ := tied.level leveled
  intro rest result next agree
  rw [List.cons_append, List.nil_append, evalStatements_cons, evalStatement_op,
    linked.operation tied indices (StaticsScoped.single written _) (mapM_level leveled),
    Local.run, bind_assoc, here]
  refine congrArg _ (funext fun reply => ?_)
  have above : atLevel (reply :: values) level = some said := by
    rw [atLevel_cons _ _ (atLevel_some there)]
    exact there
  simp only [inScope, orEnd, map_pure, pure_bind]
  exact agree (reply :: values) (said :: held, [said])
    (((tied.extra reply).bindAt above).onWire above)

/-- **A private send**: on the channel of the two roles, and the value sent, which the group
keeps. -/
theorem sendTo_means (linked : Linked source place environment final)
    (tied : Tied scope values held wired) (indices : List Nat) {type : Ty}
    {sender receiver value level : Nat} (written : TypeScoped source type)
    (leveled : scope.level value = .ok level) :
    Means environment (place.naturals ++ place.addresses) indices
      [.op Core.unit Core.sendTo.key
        ⟨[.parameter (place.naturals.length + sender),
          .parameter (place.naturals.length + receiver)], [type]⟩ [scope.at level]]
      (Local.run place (.sendTo sender receiver type value) indices held)
      (scope.extra.bindAt level) values wired := by
  obtain ⟨sent, here, there⟩ := tied.level leveled
  intro rest result next agree
  rw [List.cons_append, List.nil_append, evalStatements_cons, evalStatement_op,
    linked.channel tied indices _ sender receiver written (mapM_level leveled), Local.run,
    bind_assoc, bind_assoc]
  refine congrArg _ (funext fun channel => ?_)
  rw [bind_assoc, here]
  refine congrArg _ (funext fun reply => ?_)
  have above : atLevel (reply :: values) level = some sent := by
    rw [atLevel_cons _ _ (atLevel_some there)]
    exact there
  simp only [inScope, orEnd, map_pure, pure_bind]
  exact agree (reply :: values) (sent :: held, [])
    (by simpa using (tied.extra reply).bindAt above)

/-- **The receipt of a private send**: on the channel of the two roles. -/
theorem receiveFrom_means (linked : Linked source place environment final)
    (tied : Tied scope values held wired) (indices : List Nat) {type : Ty}
    {sender receiver : Nat} (written : TypeScoped source type) :
    Means environment (place.naturals ++ place.addresses) indices
      [.op type Core.receiveFrom.key
        ⟨[.parameter (place.naturals.length + sender),
          .parameter (place.naturals.length + receiver)], [type]⟩ []]
      (Local.run place (.receiveFrom sender receiver type) indices held)
      scope.bind values wired := by
  intro rest result next agree
  rw [List.cons_append, List.nil_append, evalStatements_cons, evalStatement_op,
    linked.channel tied indices _ sender receiver written
      (show ([] : List Nat).mapM scope.position = .ok [] from rfl), Local.run,
    bind_assoc, bind_assoc]
  refine congrArg _ (funext fun channel => ?_)
  rw [bind_map_left]
  refine congrArg _ (funext fun value => ?_)
  exact agree (value :: values) (value :: held, []) (by simpa using tied.bind value)

/-- **A value passed inside the group** has no code: the group holds it again. -/
theorem pass_means (tied : Tied scope values held wired) (indices : List Nat) {value level : Nat}
    (leveled : scope.level value = .ok level) :
    Means environment (place.naturals ++ place.addresses) indices []
      (Local.run place (.pass value) indices held) (scope.bindAt level) values wired := by
  obtain ⟨passed, here, there⟩ := tied.level leveled
  intro rest result next agree
  rw [List.nil_append, Local.run, here]
  simp only [inScope, orEnd, map_pure, pure_bind]
  exact agree values (passed :: held, []) (by simpa using tied.bindAt there)

/-- **An action**, of one role or shared: its statement. -/
theorem action_means (linked : Linked source place environment final)
    (tied : Tied scope values held wired) (indices : List Nat) {action : Action}
    {statement : Statement} (written : ActionScoped source indices.length action)
    (built : action.code scope = .ok statement) :
    Means environment (place.naturals ++ place.addresses) indices [statement]
      ((fun value => (value :: held, [])) <$> place.action indices held action)
      scope.bind values wired := by
  intro rest result next agree
  rw [List.cons_append, List.nil_append, evalStatements_cons,
    linked.action tied indices action statement written built, bind_map_left]
  refine congrArg _ (funext fun value => ?_)
  exact agree (value :: values) (value :: held, []) (by simpa using tied.bind value)

end

end Demonstrandum.Source
