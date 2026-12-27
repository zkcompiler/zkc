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
    ∃ other : El I.carrier second, encode I.carrier first value = encode I.carrier second other := by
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
the node of the declaration of its key, with a reply of the type of the statement, and it holds
the values at the arguments. -/
theorem operation_stands {place : Place} {bindings : List (List OperationKey)}
    {environment : Environment I} {naturals : List Nat}
    (fits : Fits I place bindings environment naturals) {allowed : Interface}
    (indices : List Nat) {context : List Ty} {values : List (Val I.carrier)} {type : Ty}
    {key : OperationKey} {statics : StaticArgs} {arguments : List Nat}
    (checked : place.checkStatement allowed indices.length context
      (.op type key statics arguments) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    ∃ (operation : Operation I) (found : List (Val I.carrier)),
      evalOperation I environment naturals indices values key statics arguments =
        encode I.carrier _ <$> perform operation ∧
      v.operationInScope? key = some operation.declaration ∧
      operation.reply = type.eval naturals environment.families indices ∧
      valuesAt values arguments = some found ∧
      encodeAll I.carrier _ operation.arguments = found := by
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
  refine ⟨⟨declaration, _, _, admitted, given⟩, found, ?_, whole, ?_, located,
    encodeAll_of_decodeAll I.carrier _ found given decoded⟩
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

end

end Demonstrandum.Source.Round
