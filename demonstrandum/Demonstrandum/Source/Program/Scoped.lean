module

public import Demonstrandum.Source.Program.Scope
public import Demonstrandum.Semantics.Checked.Strict
public import Demonstrandum.Semantics.Types.Instantiate
public import Demonstrandum.Semantics.Types.Size

/-!
# What a local step reads of the naturals

The live code of a group is given the naturals of the description and then the address of each
role, and the run of the group keeps the two apart. The code therefore reads every size, type
and natural of a step among more naturals than the run does. A step that is written over the
naturals of the description alone (`StepScoped`) is read alike by both, and a call of one of
the description's own slots names a slot that the description declares, so that the code,
whose further slots hold the children, calls what the run calls.

`Linked` says how the environment of the code stands to the place of the run: the same
families, the description's own slots, and at the slot of each call site what fills the place
of the child for the players of the site.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## Steps written over the naturals of the description -/

/-- A type that is written over the naturals and the families of a place, under some public
naturals. -/
def TypeScoped (source : Place) (type : Ty) : Prop :=
  ∃ count, type.wellScoped source.naturals (source.families.map (·.arity)) count = true

/-- Static arguments that are written over the naturals and the families of a place. -/
def StaticsScoped (source : Place) (indices : Nat) (statics : StaticArgs) : Prop :=
  statics.naturals.all (·.wellScoped source.naturals indices) = true ∧
    ∀ type ∈ statics.families, TypeScoped source type

/-- An expression whose static arguments and natural are written over the naturals and the
families of a place. -/
def ExpressionScoped (source : Place) (indices : Nat) : Expression → Prop
  | .function _ statics _ => StaticsScoped source indices statics
  | .natural value => value.wellScoped source.naturals indices = true
  | .namedHandle _ statics _ => StaticsScoped source indices statics
  | _ => True

/-- An action that is written over the naturals and the families of a place, and that calls a
slot of the place where it calls one. -/
def ActionScoped (source : Place) (indices : Nat) : Action → Prop
  | .compute _ value => ExpressionScoped source indices value
  | .call _ slot naturals _ =>
    slot < source.slots.length ∧ naturals.all (·.wellScoped source.naturals indices) = true

mutual

/-- A local step that is written over the naturals and the families of a place, under
`indices` public naturals, and that calls no slot of its own beyond those of the place. -/
def StepScoped (source : Place) : Local → Nat → Prop
  | .hear type, _ | .draw type, _ | .given type, _ | .say type _, _ | .sendTo _ _ type _, _
  | .receiveFrom _ _ type, _ => TypeScoped source type
  | .hearHandle _ statics, indices | .sayHandle _ statics _, indices
  | .perform _ _ statics _, indices => StaticsScoped source indices statics
  | .pass _, _ | .check _ _ _, _ => True
  | .shared action, indices | .own action, indices => ActionScoped source indices action
  | .branch _ _ _ _ arms, indices => ArmsScoped source arms indices
  | .loop bound _ _ (.mk steps _), indices =>
    bound.wellScoped source.naturals indices = true ∧ StepsScoped source steps (indices + 2)
  | .invoke _ naturals _ _ _ _ _ _ _, indices =>
    naturals.all (·.wellScoped source.naturals indices) = true
termination_by structural step => step

/-- Local steps that are each written over the naturals and the families of a place. -/
def StepsScoped (source : Place) : List Local → Nat → Prop
  | [], _ => True
  | step :: rest, indices => StepScoped source step indices ∧ StepsScoped source rest indices
termination_by structural steps => steps

/-- Arms whose steps are each written over the naturals and the families of a place. -/
def ArmsScoped (source : Place) : List LocalBlock → Nat → Prop
  | [], _ => True
  | .mk steps _ :: rest, indices =>
    StepsScoped source steps indices ∧ ArmsScoped source rest indices
termination_by structural blocks => blocks

end

/-! ## The addresses, read as naturals after the description's own -/

/-- The address of a player, read as the natural after the description's own. -/
theorem sized_address (naturals addresses indices : List Nat) (player : Nat) :
    sized (naturals ++ addresses) indices (.parameter (naturals.length + player)) =
      inScope addresses[player]? := by
  by_cases within : player < addresses.length
  · simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter,
      within, inScope, List.getD_eq_getElem?_getD]
  · simp [sized_eq, Size.wellScoped_parameter, within, inScope]

/-- The addresses of players, read as naturals after the description's own. -/
theorem sized_addresses (naturals addresses indices : List Nat) : (players : List Nat) →
    (players.map (Size.parameter <| naturals.length + ·)).mapM
        (sized (naturals ++ addresses) indices) =
      inScope (players.mapM (addresses[·]?))
  | [] => rfl
  | player :: rest => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, sized_address,
      sized_addresses naturals addresses indices rest]
    cases addresses[player]? <;> cases rest.mapM (addresses[·]?) <;> rfl

/-- A size that has no value is a fault. -/
theorem sized_fault (naturals indices : List Nat) : (sizes : List Size) → (which : Ending) →
    sizes.mapM (sized naturals indices) = .error which → which = .fault
  | [], _, failed => by cases failed
  | size :: rest, which, failed => by
    rw [List.mapM_cons] at failed
    cases first : sized naturals indices size with
    | error other =>
      rw [first] at failed
      obtain rfl : other = which := Except.error.inj failed
      rw [sized_eq] at first
      split at first
      · cases first
      · exact (Except.error.inj first).symm
    | ok value =>
      rw [first] at failed
      cases others : rest.mapM (sized naturals indices) with
      | error other =>
        rw [others] at failed
        obtain rfl : other = which := Except.error.inj failed
        exact sized_fault naturals indices rest other others
      | ok values => rw [others] at failed; cases failed

/-! ## The environment of the code and the place of the run -/

/-- **The environment of the code against the place of the run.** The description has the
naturals of `source`; the families are the same; a slot of the description holds the same
filler; and the slot after them of each call site of `final` holds what fills the place of the
child for the players of the site. -/
structure Linked (source : Place) (place : LocalPlace I) (environment : Environment I)
    (final : List CallSite) : Prop where
  naturals : place.naturals.length = source.naturals
  families : environment.families = place.environment.families
  slots : ∀ slot < source.slots.length,
    environment.slots[slot]? = place.environment.slots[slot]?
  calls : ∀ index site, final[index]? = some site →
    environment.slots[source.slots.length + index]? = place.child site.protocol site.players

theorem map_ok {ε α β : Type} {change : α → β} {outcome : Except ε α} {value : β}
    (mapped : change <$> outcome = .ok value) :
    ∃ found, outcome = .ok found ∧ change found = value := by
  cases outcome with
  | ok found => exact ⟨found, rfl, Except.ok.inj mapped⟩
  | error _ => cases mapped

namespace Linked

variable {source : Place} {place : LocalPlace I} {environment : Environment I}
  {final : List CallSite} {scope : CodeScope} {values held wired : List (Val I.carrier)}

/-- A type of the description is read alike with and without the addresses. -/
theorem type (linked : Linked source place environment final) {type : Ty}
    (written : TypeScoped source type) (indices : List Nat) :
    type.eval (place.naturals ++ place.addresses) environment.families indices =
      type.eval place.naturals place.environment.families indices := by
  obtain ⟨count, within⟩ := written
  rw [linked.families]
  exact Ty.eval_append_naturals _ count _ _ _ _ type (by rw [linked.naturals]; exact within)

/-- Types of the description are read alike with and without the addresses. -/
theorem types (linked : Linked source place environment final) {types : List Ty}
    (written : ∀ type ∈ types, TypeScoped source type) (indices : List Nat) :
    types.map (·.eval (place.naturals ++ place.addresses) environment.families indices) =
      types.map (·.eval place.naturals place.environment.families indices) :=
  List.map_congr_left fun type member => linked.type (written type member) indices

/-- Families of the description are read alike with and without the addresses. -/
theorem familiesAlike (linked : Linked source place environment final) {types : List Ty}
    (written : ∀ type ∈ types, TypeScoped source type) (indices : List Nat) :
    types.map (Ty.family (place.naturals ++ place.addresses) environment.families indices) =
      types.map (Ty.family place.naturals place.environment.families indices) :=
  List.map_congr_left fun type member =>
    funext fun arguments => linked.type (written type member) (arguments.reverse ++ indices)

/-- Sizes of the description are read alike with and without the addresses. -/
theorem sizes (linked : Linked source place environment final) {indices : List Nat}
    {sizes : List Size} (written : sizes.all (·.wellScoped source.naturals indices.length) = true) :
    sizes.mapM (sized (place.naturals ++ place.addresses) indices) =
      sizes.mapM (sized place.naturals indices) :=
  mapM_sized_append _ _ _ sizes (by rw [linked.naturals]; exact written)

/-- **The code of an expression has the value of the expression**: the expression at the
code's positions, among the naturals and the addresses, against the expression at the group's
values. -/
theorem expression (linked : Linked source place environment final)
    (tied : Tied scope values held wired) (indices : List Nat) :
    (value renamed : Expression) → ExpressionScoped source indices.length value →
    value.rename scope.position = .ok renamed →
    evalExpression I environment (place.naturals ++ place.addresses) indices values renamed =
      evalExpression I place.environment place.naturals indices held value
  | .function key statics arguments, renamed, written, built => by
    obtain ⟨places, mapped, rfl⟩ := map_ok built
    obtain ⟨found, heldAt, valuesAt'⟩ := tied.found _ _ mapped
    have written : StaticsScoped source indices.length statics := written
    simp only [evalExpression, linked.sizes written.1, linked.familiesAlike written.2, heldAt,
      valuesAt']
  | .natural value, renamed, written, built => by
    cases built
    have written : value.wellScoped source.naturals indices.length = true := written
    have within : value.wellScoped place.naturals.length indices.length = true := by
      rw [linked.naturals]
      exact written
    simp only [evalExpression, strict_append place.naturals place.addresses indices value within]
  | .boolean _, _, _, built => by cases built; rfl
  | .bytes _, _, _, built => by cases built; rfl
  | .tuple items, renamed, _, built => by
    obtain ⟨places, mapped, rfl⟩ := map_ok built
    obtain ⟨found, heldAt, valuesAt'⟩ := tied.found _ _ mapped
    simp only [evalExpression, heldAt, valuesAt']
  | .project tuple position, renamed, _, built => by
    obtain ⟨at_, mapped, rfl⟩ := map_ok built
    obtain ⟨value, here, there⟩ := tied.position mapped
    simp only [evalExpression, here, there]
  | .inject position payload, renamed, _, built => by
    obtain ⟨at_, mapped, rfl⟩ := map_ok built
    obtain ⟨value, here, there⟩ := tied.position mapped
    simp only [evalExpression, here, there]
  | .sequence items, renamed, _, built => by
    obtain ⟨places, mapped, rfl⟩ := map_ok built
    obtain ⟨found, heldAt, valuesAt'⟩ := tied.found _ _ mapped
    simp only [evalExpression, heldAt, valuesAt']
  | .handleName handle, renamed, _, built => by
    obtain ⟨at_, mapped, rfl⟩ := map_ok built
    obtain ⟨value, here, there⟩ := tied.position mapped
    simp only [evalExpression, here, there]
  | .namedHandle kind statics name, renamed, written, built => by
    obtain ⟨at_, mapped, rfl⟩ := map_ok built
    obtain ⟨value, here, there⟩ := tied.position mapped
    have written : StaticsScoped source indices.length statics := written
    simp only [evalExpression, linked.sizes written.1, linked.types written.2, here, there]

/-- **The code of an operation performs the operation of the group**: at the code's positions,
among the naturals and the addresses, against the operation at the group's values. -/
theorem operation (linked : Linked source place environment final)
    (tied : Tied scope values held wired) (indices : List Nat) {key : OperationKey}
    {statics : StaticArgs} {arguments places : List Nat}
    (written : StaticsScoped source indices.length statics)
    (mapped : arguments.mapM scope.position = .ok places) :
    evalOperation I environment (place.naturals ++ place.addresses) indices values key statics
        places =
      place.operation indices held key statics arguments := by
  obtain ⟨found, heldAt, valuesAt'⟩ := tied.found _ _ mapped
  unfold LocalPlace.operation evalOperation
  rw [linked.sizes written.1, linked.types written.2, heldAt, valuesAt']

/-- **The code of an action has the value of the action.** -/
theorem action (linked : Linked source place environment final)
    (tied : Tied scope values held wired) (indices : List Nat) :
    (action : Action) → (statement : Statement) → ActionScoped source indices.length action →
    action.code scope = .ok statement →
    evalStatement I environment (place.naturals ++ place.addresses) statement indices values =
      place.action indices held action
  | .compute type value, statement, written, built => by
    obtain ⟨renamed, mapped, rfl⟩ := map_ok built
    rw [evalStatement_compute, linked.expression tied indices value renamed written mapped]
    rfl
  | .call type slot naturals arguments, statement, written, built => by
    obtain ⟨places, mapped, rfl⟩ := map_ok built
    obtain ⟨found, heldAt, valuesAt'⟩ := tied.found _ _ mapped
    have written : slot < source.slots.length ∧
        naturals.all (·.wellScoped source.naturals indices.length) = true := written
    rw [evalStatement_call]
    simp only [LocalPlace.action, callMeaning, linked.slots slot written.1, linked.sizes written.2,
      heldAt, valuesAt']

/-- **The code of a private send or receipt performs it on the channel of the two roles**: the
code reads the two addresses as naturals after the description's own, and the group reads them
off its place. -/
theorem channel (linked : Linked source place environment final)
    (tied : Tied scope values held wired) (indices : List Nat) (key : OperationKey)
    (sender receiver : Nat) {type : Ty} (written : TypeScoped source type)
    {arguments places : List Nat} (mapped : arguments.mapM scope.position = .ok places) :
    evalOperation I environment (place.naturals ++ place.addresses) indices values key
        ⟨[.parameter (place.naturals.length + sender),
          .parameter (place.naturals.length + receiver)], [type]⟩ places =
      orEnd (inScope (place.channel sender receiver type)) >>= fun channel =>
        place.operation indices held key channel arguments := by
  obtain ⟨found, heldAt, valuesAt'⟩ := tied.found _ _ mapped
  have typed := linked.type written indices
  cases origin : place.addresses[sender]? with
  | none =>
    have absent : place.channel sender receiver type = none := by
      simp [LocalPlace.channel, origin]
    rw [absent]
    refine Eq.trans ?_ (exit_bind .fault _).symm
    unfold evalOperation
    simp only [List.mapM_cons, sized_address, origin, inScope, bind, Except.bind]
  | some first =>
    cases target : place.addresses[receiver]? with
    | none =>
      have absent : place.channel sender receiver type = none := by
        simp [LocalPlace.channel, origin, target]
      rw [absent]
      refine Eq.trans ?_ (exit_bind .fault _).symm
      unfold evalOperation
      simp only [List.mapM_cons, sized_address, origin, target, inScope, bind, Except.bind]
    | some second =>
      have present : place.channel sender receiver type =
          some ⟨[.literal first, .literal second], [type]⟩ := by
        simp [LocalPlace.channel, origin, target]
      rw [present]
      change _ = (pure _ >>= _)
      rw [pure_bind]
      unfold LocalPlace.operation evalOperation
      simp only [List.mapM_cons, List.mapM_nil, sized_address, sized_literal, origin, target,
        inScope, bind, Except.bind, pure, Except.pure, typed, valuesAt', heldAt, List.map_cons,
        List.map_nil]

end Linked

end

end Demonstrandum.Source
