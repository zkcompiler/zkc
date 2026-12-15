module

public import Quod.Datum.Ground
public import Quod.Datum.Resolved
import Demonstrandum.Semantics.Types.Size

/-!
# Laws of written types

The datum holds definitions and no theorem; a law about one of its functions is stated on
this side.

A function that rewrites a written type has a law that says what the rewritten type evaluates
to. Lifting moves public naturals out, and the lifted type read with naturals inserted there
is the type read without them. Replacing naturals, under the binders of the type's own
sequences, gives the type read at the values of the replacements; a type at a round, the
state that a round gives and the state that it is given, and the body of a family at
arguments are such replacements. Substitution also puts the bodies of some families in place,
and gives the type read at families that are those bodies, evaluated where the type is read.
Each law is stated under any number of the type's own binders, the public naturals of which
lead the list. A sequence binds two: the position of its item and the number of items after
it. Each law of a size that a law here rests on is in `Demonstrandum.Semantics.Types.Size`.

A well-scoped type reads its naturals, its families and its public naturals within its scope
only: at lists that agree there, it has one ground type, so it does not depend on what a list
holds beyond its scope. A type that is well formed in a vocabulary (`Vocabulary.forms`) is
well scoped.

Instantiation, the type of an item at an instance, and a type at leading naturals are
substitutions, and their laws follow from the two. A declaration's type, instantiated at the
static arguments of a use, evaluates at the place of use to what the declaration's type
evaluates to at the values of those arguments. It is what makes the type of a node of a
process, computed from its declaration and its static values, the type that the code at the
use was checked at. It holds for a type that mentions no public natural of its own place; the
tests hold the cases outside it, where it fails. A type of an item read at an instance is the
item's type in the environment that the meaning of code in hand gives the item: at the
naturals beyond the instance's own and at the instance's families.

The strict evaluation of a static expression, where it has a value, gives the value of the
total one: so the natural of an expression, evaluated strictly, is the natural that the
expression denotes, and has none where the total evaluation would have taken a default.

SKELETON: real. Every law here is proved.
-/

namespace Quod.Datum

public section

/-! ## Positions in lists -/

/-- The entry at a position inside the first of two lists is the first list's. -/
private theorem getD_append_left {α : Type} {before after : List α} {position : Nat}
    {default : α} (below : position < before.length) :
    (before ++ after).getD position default = before.getD position default := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left below]

/-- The entry at a position beyond the first of two lists is the second list's. -/
private theorem getD_append_right {α : Type} {before after : List α} {position : Nat}
    {default : α} (above : before.length ≤ position) :
    (before ++ after).getD position default = after.getD (position - before.length) default := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right above]

/-- The entry of a mapped list at a position inside it is the function at the entry. -/
private theorem getD_map_of_lt {α β : Type} (list : List α) (function : α → β) {position : Nat}
    {default : β} (below : position < list.length) :
    (list.map function).getD position default = function list[position] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem below,
    Option.map_some, Option.getD_some]

/-- A mapped list followed by what another list has beyond its length has, beyond its length,
the other list's entries. -/
private theorem getD_map_append_drop {α β : Type} (list : List α) (function : α → β)
    (others : List β) {position : Nat} {default : β} (above : list.length ≤ position) :
    (list.map function ++ others.drop list.length).getD position default =
      others.getD position default := by
  have mapped : (list.map function).length ≤ position := by simpa using above
  rw [getD_append_right mapped]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.length_map,
    Nat.add_sub_of_le above]

/-- A mapped list followed by anything has, inside its length, the function at the entry. -/
private theorem getD_map_append_of_lt {α β : Type} (list : List α) (function : α → β)
    (others : List β) {position : Nat} {default : β} (below : position < list.length) :
    (list.map function ++ others).getD position default = function list[position] := by
  have mapped : position < (list.map function).length := by simpa using below
  rw [getD_append_left mapped, getD_map_of_lt list function below]

/-- Two sequences of one length are one ground type where their items are, position by
position. -/
private theorem sequence_congr {length length' : Nat} {item : Fin length → GroundTy}
    {item' : Fin length' → GroundTy} (same : length = length')
    (items : ∀ (position : Nat) (below : position < length),
      item ⟨position, below⟩ = item' ⟨position, same ▸ below⟩) :
    GroundTy.sequence length item = GroundTy.sequence length' item' := by
  subst same
  congr 1
  funext position
  exact items position.val position.isLt

/-! ## Lifting -/

mutual

/-- A type with its public naturals from `cutoff` moved `amount` out, read where `amount`
naturals are inserted at `cutoff`, is the type read without them. -/
theorem Ty.eval_lift (naturals : List Nat) (families : List (List Nat → GroundTy))
    (amount : Nat) (inserted after : List Nat) (amountIs : inserted.length = amount) :
    (type : Ty) → (cutoff : Nat) → (before : List Nat) → before.length = cutoff →
      (type.lift amount cutoff).eval naturals families (before ++ inserted ++ after) =
        type.eval naturals families (before ++ after)
  | .bool, _, _, _ | .nat, _, _, _ | .bytes, _, _, _ | .primitive _, _, _, _ => by
    simp only [Ty.lift, Ty.eval]
  | .bounded bound, cutoff, before, cutoffIs => by
    simp only [Ty.lift, Ty.eval,
      Size.eval_lift naturals amount cutoff before inserted after cutoffIs amountIs bound]
  | .sequence item length, cutoff, before, cutoffIs => by
    have lengthIs :=
      Size.eval_lift naturals amount cutoff before inserted after cutoffIs amountIs length
    simp only [Ty.lift, Ty.eval]
    refine sequence_congr lengthIs fun position _ => ?_
    dsimp only
    rw [lengthIs]
    exact Ty.eval_lift naturals families amount inserted after amountIs item (cutoff + 2)
      (position :: (length.eval naturals (before ++ after) - position - 1) :: before)
      (by simp [cutoffIs])
  | .tuple items, cutoff, before, cutoffIs => by
    simp only [Ty.lift, Ty.eval,
      Ty.evalAll_liftAll naturals families amount inserted after amountIs items cutoff before
        cutoffIs]
  | .variant cases, cutoff, before, cutoffIs => by
    simp only [Ty.lift, Ty.eval,
      Ty.evalAll_liftAll naturals families amount inserted after amountIs cases cutoff before
        cutoffIs]
  | .handle _ sizes types, cutoff, before, cutoffIs => by
    simp only [Ty.lift, Ty.eval, List.map_map, Function.comp_def,
      Size.eval_lift naturals amount cutoff before inserted after cutoffIs amountIs,
      Ty.evalAll_liftAll naturals families amount inserted after amountIs types cutoff before
        cutoffIs]
  | .parameter _ arguments, cutoff, before, cutoffIs => by
    simp only [Ty.lift, Ty.eval, List.map_map, Function.comp_def,
      Size.eval_lift naturals amount cutoff before inserted after cutoffIs amountIs]
termination_by structural type => type

/-- The types of a list, lifted and read where naturals are inserted, are the types read
without them. -/
theorem Ty.evalAll_liftAll (naturals : List Nat) (families : List (List Nat → GroundTy))
    (amount : Nat) (inserted after : List Nat) (amountIs : inserted.length = amount) :
    (types : List Ty) → (cutoff : Nat) → (before : List Nat) → before.length = cutoff →
      Ty.evalAll naturals families (before ++ inserted ++ after) (Ty.liftAll amount cutoff types) =
        Ty.evalAll naturals families (before ++ after) types
  | [], _, _, _ => by simp only [Ty.liftAll, Ty.evalAll]
  | type :: rest, cutoff, before, cutoffIs => by
    simp only [Ty.liftAll, Ty.evalAll,
      Ty.eval_lift naturals families amount inserted after amountIs type cutoff before cutoffIs,
      Ty.evalAll_liftAll naturals families amount inserted after amountIs rest cutoff before
        cutoffIs]
termination_by structural types => types

end

/-! ## Replacing naturals -/

mutual

/-- A type with its naturals replaced, read under `inner` public naturals of its own, is the
type read at the values of the replacements. -/
theorem Ty.eval_replace (parameter index : Nat → Size) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (outer values outerValues : List Nat)
    (naturalsAgree : ∀ position, (parameter position).eval naturals outer = values.getD position 0)
    (indicesAgree :
      ∀ position, (index position).eval naturals outer = outerValues.getD position 0) :
    (type : Ty) → (inner : List Nat) →
      (type.replace parameter index inner.length).eval naturals families (inner ++ outer) =
        type.eval values families (inner ++ outerValues)
  | .bool, _ | .nat, _ | .bytes, _ | .primitive _, _ => by simp only [Ty.replace, Ty.eval]
  | .bounded bound, inner => by
    simp only [Ty.replace, Ty.eval,
      Size.eval_replace parameter index naturals outer values outerValues naturalsAgree
        indicesAgree inner bound]
  | .sequence item length, inner => by
    have lengthIs := Size.eval_replace parameter index naturals outer values outerValues
      naturalsAgree indicesAgree inner length
    simp only [Ty.replace, Ty.eval]
    refine sequence_congr lengthIs fun position _ => ?_
    dsimp only
    rw [lengthIs]
    exact Ty.eval_replace parameter index naturals families outer values outerValues naturalsAgree
      indicesAgree item
      (position :: (length.eval values (inner ++ outerValues) - position - 1) :: inner)
  | .tuple items, inner => by
    simp only [Ty.replace, Ty.eval,
      Ty.evalAll_replaceAll parameter index naturals families outer values outerValues
        naturalsAgree indicesAgree items inner]
  | .variant cases, inner => by
    simp only [Ty.replace, Ty.eval,
      Ty.evalAll_replaceAll parameter index naturals families outer values outerValues
        naturalsAgree indicesAgree cases inner]
  | .handle _ sizes types, inner => by
    simp only [Ty.replace, Ty.eval, List.map_map, Function.comp_def,
      Size.eval_replace parameter index naturals outer values outerValues naturalsAgree
        indicesAgree inner,
      Ty.evalAll_replaceAll parameter index naturals families outer values outerValues
        naturalsAgree indicesAgree types inner]
  | .parameter _ arguments, inner => by
    simp only [Ty.replace, Ty.eval, List.map_map, Function.comp_def,
      Size.eval_replace parameter index naturals outer values outerValues naturalsAgree
        indicesAgree inner]
termination_by structural type => type

/-- The types of a list with their naturals replaced are the types read at the values of the
replacements. -/
theorem Ty.evalAll_replaceAll (parameter index : Nat → Size) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (outer values outerValues : List Nat)
    (naturalsAgree : ∀ position, (parameter position).eval naturals outer = values.getD position 0)
    (indicesAgree :
      ∀ position, (index position).eval naturals outer = outerValues.getD position 0) :
    (types : List Ty) → (inner : List Nat) →
      Ty.evalAll naturals families (inner ++ outer)
          (Ty.replaceAll parameter index inner.length types) =
        Ty.evalAll values families (inner ++ outerValues) types
  | [], _ => by simp only [Ty.replaceAll, Ty.evalAll]
  | type :: rest, inner => by
    simp only [Ty.replaceAll, Ty.evalAll,
      Ty.eval_replace parameter index naturals families outer values outerValues naturalsAgree
        indicesAgree type inner,
      Ty.evalAll_replaceAll parameter index naturals families outer values outerValues
        naturalsAgree indicesAgree rest inner]
termination_by structural types => types

end

/-- The ground types of a list of written types are the ground type of each. -/
theorem Ty.evalAll_eq_map (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) :
    (types : List Ty) →
      Ty.evalAll naturals families indices types = types.map (Ty.eval naturals families indices)
  | [] => by simp only [Ty.evalAll, List.map_nil]
  | type :: rest => by
    simp only [Ty.evalAll, List.map_cons, Ty.evalAll_eq_map naturals families indices rest]

/-! ## A type at a round

The rounds of a loop and of a search bind the same two public naturals as a sequence: the
rounds done, which is the innermost, and the rounds after the round. -/

/-- A type at a round is the type read with the values of the rounds done and the rounds left
as its two innermost public naturals. -/
theorem Ty.eval_atRound (done left : Size) (type : Ty) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (type.atRound done left).eval naturals families indices =
      type.eval naturals families
        (done.eval naturals indices :: left.eval naturals indices :: indices) :=
  Ty.eval_replace .parameter _ naturals families indices naturals _
    (Size.eval_parameter naturals indices)
    (fun | 0 => rfl | 1 => rfl | depth + 2 => Size.eval_index naturals indices depth) type []

/-- Types at a round are the types read with the values of the rounds done and the rounds left
as their two innermost public naturals. -/
theorem Ty.evalAll_atRound (done left : Size) (types : List Ty) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    Ty.evalAll naturals families indices (types.map (Ty.atRound done left)) =
      Ty.evalAll naturals families
        (done.eval naturals indices :: left.eval naturals indices :: indices) types := by
  simp only [Ty.evalAll_eq_map, List.map_map, Function.comp_def, Ty.eval_atRound]

/-- A type at the next round, read at a round, is the type read at the round after it. -/
theorem Ty.eval_atNext (type : Ty) (naturals : List Nat) (families : List (List Nat → GroundTy))
    (round : Nat) (indices : List Nat) :
    type.atNext.eval naturals families (round :: indices) =
      type.eval naturals families ((round + 1) :: indices) := by
  refine Ty.eval_replace .parameter _ naturals families (round :: indices) naturals _
    (Size.eval_parameter naturals (round :: indices)) (fun position => ?_) type []
  rcases position with _ | depth
  · show ((Size.index 0).add (.literal 1)).eval naturals (round :: indices) = round + 1
    rw [Size.eval_add, Size.eval_index, Size.eval_literal]
    rfl
  · exact Size.eval_index naturals (round :: indices) (depth + 1)

/-- Types at the next round, read at a round, are the types read at the round after it. -/
theorem Ty.evalAll_atNext (types : List Ty) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (round : Nat) (indices : List Nat) :
    Ty.evalAll naturals families (round :: indices) (types.map Ty.atNext) =
      Ty.evalAll naturals families ((round + 1) :: indices) types := by
  simp only [Ty.evalAll_eq_map, List.map_map, Function.comp_def, Ty.eval_atNext]

/-- A type at the carried state, read at the rounds done and the rounds after a round, is the
type read at the rounds done and one more left than there are rounds after. -/
theorem Ty.eval_atCarried (type : Ty) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (done after : Nat) (indices : List Nat) :
    type.atCarried.eval naturals families (done :: after :: indices) =
      type.eval naturals families (done :: (after + 1) :: indices) := by
  refine Ty.eval_replace .parameter _ naturals families (done :: after :: indices) naturals _
    (Size.eval_parameter naturals (done :: after :: indices)) (fun position => ?_) type []
  rcases position with _ | _ | depth
  · exact Size.eval_index naturals (done :: after :: indices) 0
  · show ((Size.index 1).add (.literal 1)).eval naturals (done :: after :: indices) = after + 1
    rw [Size.eval_add, Size.eval_index, Size.eval_literal]
    rfl
  · exact Size.eval_index naturals (done :: after :: indices) (depth + 2)

/-- Types at the carried state, read at the rounds done and the rounds after a round, are the
types read at the rounds done and one more left than there are rounds after. -/
theorem Ty.evalAll_atCarried (types : List Ty) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (done after : Nat) (indices : List Nat) :
    Ty.evalAll naturals families (done :: after :: indices) (types.map Ty.atCarried) =
      Ty.evalAll naturals families (done :: (after + 1) :: indices) types := by
  simp only [Ty.evalAll_eq_map, List.map_map, Function.comp_def, Ty.eval_atCarried]

/-! ## A family at arguments -/

/-- The body of a family at arguments is the body read with the values of the arguments as its
innermost public naturals, the first outermost. -/
theorem Ty.eval_atArguments (arguments : List Size) (body : Ty) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (body.atArguments arguments).eval naturals families indices =
      body.eval naturals families
        ((arguments.map (·.eval naturals indices)).reverse ++ indices) := by
  refine Ty.eval_replace .parameter _ naturals families indices naturals
    ((arguments.map (·.eval naturals indices)).reverse ++ indices)
    (Size.eval_parameter naturals indices) (fun position => ?_) body []
  rw [← List.map_reverse]
  by_cases below : position < arguments.length
  · have reversed : position < arguments.reverse.length := by simpa using below
    rw [getD_map_append_of_lt arguments.reverse _ indices reversed,
      List.getElem?_eq_getElem reversed, Option.getD_some]
  · have reversed : arguments.reverse.length ≤ position := by simpa using below
    have mapped : (arguments.reverse.map (·.eval naturals indices)).length ≤ position := by
      simpa using reversed
    rw [getD_append_right mapped, List.getElem?_eq_none reversed, Option.getD_none,
      Size.eval_index]
    simp only [List.length_map, List.length_reverse]

/-- Bodies of a family at arguments are the bodies read with the values of the arguments as
their innermost public naturals. -/
theorem Ty.evalAll_atArguments (arguments : List Size) (bodies : List Ty)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat) :
    Ty.evalAll naturals families indices (bodies.map (Ty.atArguments arguments)) =
      Ty.evalAll naturals families
        ((arguments.map (·.eval naturals indices)).reverse ++ indices) bodies := by
  simp only [Ty.evalAll_eq_map, List.map_map, Function.comp_def, Ty.eval_atArguments]

/-! ## Substituting families -/

mutual

/-- A type with its naturals and some of its families substituted, read under `inner` public
naturals of its own, is the type read at the values of the naturals and at families that are
the substituted bodies where there is one. -/
theorem Ty.eval_substitute (parameter : Nat → Size) (family : Nat → Option Ty)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (outer values : List Nat)
    (valueFamilies : List (List Nat → GroundTy))
    (naturalsAgree : ∀ position, (parameter position).eval naturals outer = values.getD position 0)
    (kept : ∀ position, family position = none →
      valueFamilies.getD position (fun _ => .tuple []) =
        families.getD position (fun _ => .tuple []))
    (substituted : ∀ position body, family position = some body →
      valueFamilies.getD position (fun _ => .tuple []) = Ty.family naturals families outer body) :
    (type : Ty) → (inner : List Nat) →
      (type.substitute parameter family inner.length).eval naturals families (inner ++ outer) =
        type.eval values valueFamilies (inner ++ outer)
  | .bool, _ | .nat, _ | .bytes, _ | .primitive _, _ => by simp only [Ty.substitute, Ty.eval]
  | .bounded bound, inner => by
    simp only [Ty.substitute, Ty.eval,
      Size.eval_replace parameter .index naturals outer values outer naturalsAgree
        (Size.eval_index naturals outer) inner bound]
  | .sequence item length, inner => by
    have lengthIs := Size.eval_replace parameter .index naturals outer values outer
      naturalsAgree (Size.eval_index naturals outer) inner length
    simp only [Ty.substitute, Ty.eval]
    refine sequence_congr lengthIs fun position _ => ?_
    dsimp only
    rw [lengthIs]
    exact Ty.eval_substitute parameter family naturals families outer values valueFamilies
      naturalsAgree kept substituted item
      (position :: (length.eval values (inner ++ outer) - position - 1) :: inner)
  | .tuple items, inner => by
    simp only [Ty.substitute, Ty.eval,
      Ty.evalAll_substituteAll parameter family naturals families outer values valueFamilies
        naturalsAgree kept substituted items inner]
  | .variant cases, inner => by
    simp only [Ty.substitute, Ty.eval,
      Ty.evalAll_substituteAll parameter family naturals families outer values valueFamilies
        naturalsAgree kept substituted cases inner]
  | .handle _ sizes types, inner => by
    simp only [Ty.substitute, Ty.eval, List.map_map, Function.comp_def,
      Size.eval_replace parameter .index naturals outer values outer naturalsAgree
        (Size.eval_index naturals outer) inner,
      Ty.evalAll_substituteAll parameter family naturals families outer values valueFamilies
        naturalsAgree kept substituted types inner]
  | .parameter position arguments, inner => by
    have argumentsAre :
        (arguments.map (·.replace parameter .index inner.length)).map
            (·.eval naturals (inner ++ outer)) =
          arguments.map (·.eval values (inner ++ outer)) := by
      simp only [List.map_map, Function.comp_def,
        Size.eval_replace parameter .index naturals outer values outer naturalsAgree
          (Size.eval_index naturals outer) inner]
    simp only [Ty.substitute]
    cases found : family position with
    | none => simp only [Ty.eval, argumentsAre, kept position found]
    | some body =>
      simp only [Ty.eval_atArguments]
      rw [← List.append_assoc, Ty.eval_lift naturals families inner.length inner outer rfl body
        (arguments.map (·.replace parameter .index inner.length)).length
        ((arguments.map (·.replace parameter .index inner.length)).map
          (·.eval naturals (inner ++ outer))).reverse (by simp), argumentsAre]
      simp only [Ty.eval, substituted position body found, Ty.family]
termination_by structural type => type

/-- The types of a list, substituted, are the types read at the values of the naturals and at
the substituted families. -/
theorem Ty.evalAll_substituteAll (parameter : Nat → Size) (family : Nat → Option Ty)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (outer values : List Nat)
    (valueFamilies : List (List Nat → GroundTy))
    (naturalsAgree : ∀ position, (parameter position).eval naturals outer = values.getD position 0)
    (kept : ∀ position, family position = none →
      valueFamilies.getD position (fun _ => .tuple []) =
        families.getD position (fun _ => .tuple []))
    (substituted : ∀ position body, family position = some body →
      valueFamilies.getD position (fun _ => .tuple []) = Ty.family naturals families outer body) :
    (types : List Ty) → (inner : List Nat) →
      Ty.evalAll naturals families (inner ++ outer)
          (Ty.substituteAll parameter family inner.length types) =
        Ty.evalAll values valueFamilies (inner ++ outer) types
  | [], _ => by simp only [Ty.substituteAll, Ty.evalAll]
  | type :: rest, inner => by
    simp only [Ty.substituteAll, Ty.evalAll,
      Ty.eval_substitute parameter family naturals families outer values valueFamilies
        naturalsAgree kept substituted type inner,
      Ty.evalAll_substituteAll parameter family naturals families outer values valueFamilies
        naturalsAgree kept substituted rest inner]
termination_by structural types => types

end

/-- A type with its naturals substituted and its families by the bodies of a list is the type
at the values of the naturals and at the families of those bodies, followed by the families
beyond them. -/
theorem Ty.eval_substitute_bodies (parameter : Nat → Size) (bodies : List Ty)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (outer values : List Nat)
    (naturalsAgree : ∀ position, (parameter position).eval naturals outer = values.getD position 0)
    (type : Ty) (inner : List Nat) :
    (type.substitute parameter (bodies[·]?) inner.length).eval naturals families (inner ++ outer) =
      type.eval values
        (bodies.map (Ty.family naturals families outer) ++ families.drop bodies.length)
        (inner ++ outer) := by
  refine Ty.eval_substitute parameter _ naturals families outer values _ naturalsAgree
    (fun position absent => ?_) (fun position body present => ?_) type inner
  · exact getD_map_append_drop bodies _ families (List.getElem?_eq_none_iff.mp absent)
  · obtain ⟨below, bodyIs⟩ := List.getElem?_eq_some_iff.mp present
    rw [getD_map_append_of_lt bodies _ _ below, bodyIs]

/-! ## Scope

A well-scoped expression or type reads its naturals, its families and its public naturals only
within its scope: at two lists that agree there, it has one value. A size has that law in
`Demonstrandum.Semantics.Types.Size` (`Size.eval_congr`). -/

/-- A well-scoped static expression has one value at two lists of naturals and two lists of
public naturals that agree within its scope. -/
theorem NatExpr.eval_congr (naturalCount indexCount : Nat)
    (naturals naturals' indices indices' : List Nat)
    (naturalsAgree :
      ∀ position < naturalCount, naturals.getD position 0 = naturals'.getD position 0)
    (indicesAgree : ∀ position < indexCount, indices.getD position 0 = indices'.getD position 0)
    (expression : NatExpr) (inScope : expression.wellScoped naturalCount indexCount = true) :
    expression.eval naturals indices = expression.eval naturals' indices' := by
  induction expression with
  | literal _ => rfl
  | parameter position =>
    simp only [NatExpr.wellScoped, decide_eq_true_eq] at inScope
    exact naturalsAgree position inScope
  | index depth =>
    simp only [NatExpr.wellScoped, decide_eq_true_eq] at inScope
    exact indicesAgree depth inScope
  | add left right leftLaw rightLaw | sub left right leftLaw rightLaw
  | mul left right leftLaw rightLaw | div left right leftLaw rightLaw
  | pow left right leftLaw rightLaw =>
    simp only [NatExpr.wellScoped, Bool.and_eq_true] at inScope
    simp only [NatExpr.eval, leftLaw inScope.1, rightLaw inScope.2]
  | bitLength value law =>
    simp only [NatExpr.wellScoped] at inScope
    simp only [NatExpr.eval, law inScope]

/-- A well-scoped static expression has one strict value, or none, at two lists of naturals and
two lists of public naturals that agree within its scope. -/
theorem NatExpr.eval?_congr (naturalCount indexCount : Nat)
    (naturals naturals' indices indices' : List Nat)
    (naturalsAgree : ∀ position < naturalCount, naturals[position]? = naturals'[position]?)
    (indicesAgree : ∀ position < indexCount, indices[position]? = indices'[position]?)
    (expression : NatExpr) (inScope : expression.wellScoped naturalCount indexCount = true) :
    expression.eval? naturals indices = expression.eval? naturals' indices' := by
  induction expression with
  | literal _ => rfl
  | parameter position =>
    simp only [NatExpr.wellScoped, decide_eq_true_eq] at inScope
    exact naturalsAgree position inScope
  | index depth =>
    simp only [NatExpr.wellScoped, decide_eq_true_eq] at inScope
    exact indicesAgree depth inScope
  | add left right leftLaw rightLaw | sub left right leftLaw rightLaw
  | mul left right leftLaw rightLaw | div left right leftLaw rightLaw
  | pow left right leftLaw rightLaw =>
    simp only [NatExpr.wellScoped, Bool.and_eq_true] at inScope
    simp only [NatExpr.eval?, leftLaw inScope.1, rightLaw inScope.2]
  | bitLength value law =>
    simp only [NatExpr.wellScoped] at inScope
    simp only [NatExpr.eval?, law inScope]

/-- A static expression that is well scoped over some naturals and public naturals does not
depend on naturals or public naturals beyond them. -/
theorem NatExpr.eval_append (naturals extra indices more : List Nat) (expression : NatExpr)
    (inScope : expression.wellScoped naturals.length indices.length = true) :
    expression.eval (naturals ++ extra) (indices ++ more) = expression.eval naturals indices :=
  NatExpr.eval_congr naturals.length indices.length _ _ _ _
    (fun _ below => getD_append_left below) (fun _ below => getD_append_left below) expression
    inScope

/-- The strict value of a static expression that is well scoped over some naturals and public
naturals does not depend on naturals or public naturals beyond them. -/
theorem NatExpr.eval?_append (naturals extra indices more : List Nat) (expression : NatExpr)
    (inScope : expression.wellScoped naturals.length indices.length = true) :
    expression.eval? (naturals ++ extra) (indices ++ more) = expression.eval? naturals indices :=
  NatExpr.eval?_congr naturals.length indices.length _ _ _ _
    (fun _ below => List.getElem?_append_left below)
    (fun _ below => List.getElem?_append_left below) expression inScope

mutual

/-- A well-scoped type has one ground type at two lists of naturals, two lists of families and
two lists of public naturals that agree within its scope, the families at each position on
argument lists of the position's arity. -/
theorem Ty.eval_congr (naturalCount : Nat) (arities : List Nat)
    (naturals naturals' : List Nat) (families families' : List (List Nat → GroundTy))
    (naturalsAgree :
      ∀ position < naturalCount, naturals.getD position 0 = naturals'.getD position 0)
    (familiesAgree : ∀ position arity, arities[position]? = some arity →
      ∀ arguments : List Nat, arguments.length = arity →
        families.getD position (fun _ => .tuple []) arguments =
          families'.getD position (fun _ => .tuple []) arguments) :
    (type : Ty) → (indexCount : Nat) → (indices indices' : List Nat) →
      (∀ position < indexCount, indices.getD position 0 = indices'.getD position 0) →
      type.wellScoped naturalCount arities indexCount = true →
      type.eval naturals families indices = type.eval naturals' families' indices'
  | .bool, _, _, _, _, _ | .nat, _, _, _, _, _ | .bytes, _, _, _, _, _
  | .primitive _, _, _, _, _, _ => by simp only [Ty.eval]
  | .bounded bound, indexCount, indices, indices', indicesAgree, inScope => by
    simp only [Ty.wellScoped] at inScope
    simp only [Ty.eval, Size.eval_congr naturalCount naturals naturals' naturalsAgree bound
      indexCount indices indices' indicesAgree inScope]
  | .sequence item length, indexCount, indices, indices', indicesAgree, inScope => by
    simp only [Ty.wellScoped, Bool.and_eq_true] at inScope
    simp only [Ty.eval]
    have lengthIs := Size.eval_congr naturalCount naturals naturals' naturalsAgree length
      indexCount indices indices' indicesAgree inScope.2
    refine sequence_congr lengthIs fun position _ => ?_
    dsimp only
    rw [lengthIs]
    exact Ty.eval_congr naturalCount arities naturals naturals' families families' naturalsAgree
      familiesAgree item (indexCount + 2)
      (position :: (length.eval naturals' indices' - position - 1) :: indices)
      (position :: (length.eval naturals' indices' - position - 1) :: indices')
      (fun | 0, _ => rfl | 1, _ => rfl | depth + 2, below => indicesAgree depth (by omega))
      inScope.1
  | .tuple items, indexCount, indices, indices', indicesAgree, inScope => by
    simp only [Ty.wellScoped] at inScope
    simp only [Ty.eval, Ty.evalAll_congr naturalCount arities naturals naturals' families
      families' naturalsAgree familiesAgree items indexCount indices indices' indicesAgree
      inScope]
  | .variant cases, indexCount, indices, indices', indicesAgree, inScope => by
    simp only [Ty.wellScoped] at inScope
    simp only [Ty.eval, Ty.evalAll_congr naturalCount arities naturals naturals' families
      families' naturalsAgree familiesAgree cases indexCount indices indices' indicesAgree
      inScope]
  | .handle _ sizes types, indexCount, indices, indices', indicesAgree, inScope => by
    simp only [Ty.wellScoped, Bool.and_eq_true, List.all_eq_true] at inScope
    simp only [Ty.eval,
      List.map_congr_left fun size member =>
        Size.eval_congr naturalCount naturals naturals' naturalsAgree size indexCount indices
          indices' indicesAgree (inScope.1 size member),
      Ty.evalAll_congr naturalCount arities naturals naturals' families families' naturalsAgree
        familiesAgree types indexCount indices indices' indicesAgree inScope.2]
  | .parameter position arguments, indexCount, indices, indices', indicesAgree, inScope => by
    simp only [Ty.wellScoped, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at inScope
    simp only [Ty.eval]
    rw [List.map_congr_left fun argument member =>
      Size.eval_congr naturalCount naturals naturals' naturalsAgree argument indexCount indices
        indices' indicesAgree (inScope.2 argument member)]
    exact familiesAgree position arguments.length inScope.1 _ (List.length_map _)
termination_by structural type => type

/-- Well-scoped types of a list have the same ground types at two lists of naturals, families
and public naturals that agree within their scope. -/
theorem Ty.evalAll_congr (naturalCount : Nat) (arities : List Nat)
    (naturals naturals' : List Nat) (families families' : List (List Nat → GroundTy))
    (naturalsAgree :
      ∀ position < naturalCount, naturals.getD position 0 = naturals'.getD position 0)
    (familiesAgree : ∀ position arity, arities[position]? = some arity →
      ∀ arguments : List Nat, arguments.length = arity →
        families.getD position (fun _ => .tuple []) arguments =
          families'.getD position (fun _ => .tuple []) arguments) :
    (types : List Ty) → (indexCount : Nat) → (indices indices' : List Nat) →
      (∀ position < indexCount, indices.getD position 0 = indices'.getD position 0) →
      Ty.wellScopedAll naturalCount arities indexCount types = true →
      Ty.evalAll naturals families indices types = Ty.evalAll naturals' families' indices' types
  | [], _, _, _, _, _ => by simp only [Ty.evalAll]
  | type :: rest, indexCount, indices, indices', indicesAgree, inScope => by
    simp only [Ty.wellScopedAll, Bool.and_eq_true] at inScope
    simp only [Ty.evalAll,
      Ty.eval_congr naturalCount arities naturals naturals' families families' naturalsAgree
        familiesAgree type indexCount indices indices' indicesAgree inScope.1,
      Ty.evalAll_congr naturalCount arities naturals naturals' families families' naturalsAgree
        familiesAgree rest indexCount indices indices' indicesAgree inScope.2]
termination_by structural types => types

end

/-- The types of a list are well scoped exactly when each is. -/
theorem Ty.wellScopedAll_eq_all (naturalCount : Nat) (arities : List Nat) (indexCount : Nat) :
    (types : List Ty) →
      Ty.wellScopedAll naturalCount arities indexCount types =
        types.all (Ty.wellScoped naturalCount arities indexCount)
  | [] => by simp only [Ty.wellScopedAll, List.all_nil]
  | type :: rest => by
    simp only [Ty.wellScopedAll, List.all_cons,
      Ty.wellScopedAll_eq_all naturalCount arities indexCount rest]

/-- A type that is well formed in a vocabulary is written in scope. -/
theorem Vocabulary.wellScoped_of_forms {vocabulary : Vocabulary} {naturals : Nat}
    {families : List FamilySignature} {indices : Nat} {type : Ty}
    (formed : vocabulary.forms naturals families indices type = true) :
    type.wellScoped naturals (families.map (·.arity)) indices = true := by
  unfold Vocabulary.forms at formed
  rw [Bool.and_eq_true, Bool.and_eq_true] at formed
  exact formed.1.1

/-- Types that are each well formed in a vocabulary are each written in scope. -/
theorem Vocabulary.wellScoped_of_formsAll {vocabulary : Vocabulary} {naturals : Nat}
    {families : List FamilySignature} {indices : Nat} {types : List Ty}
    (formed : types.all (vocabulary.forms naturals families indices) = true) :
    types.all (·.wellScoped naturals (families.map (·.arity)) indices) = true :=
  List.all_eq_true.mpr fun type member =>
    Vocabulary.wellScoped_of_forms (List.all_eq_true.mp formed type member)

/-- A well-scoped type has one ground type at two lists of families that agree at each of its
positions on argument lists of the position's arity. -/
theorem Ty.eval_congr_families (naturalCount : Nat) (arities : List Nat) (indexCount : Nat)
    (naturals : List Nat) (families families' : List (List Nat → GroundTy)) (indices : List Nat)
    (familiesAgree : ∀ position arity, arities[position]? = some arity →
      ∀ arguments : List Nat, arguments.length = arity →
        families.getD position (fun _ => .tuple []) arguments =
          families'.getD position (fun _ => .tuple []) arguments)
    (type : Ty) (inScope : type.wellScoped naturalCount arities indexCount = true) :
    type.eval naturals families indices = type.eval naturals families' indices :=
  Ty.eval_congr naturalCount arities naturals naturals families families' (fun _ _ => rfl)
    familiesAgree type indexCount indices indices (fun _ _ => rfl) inScope

/-- Well-scoped types of a list have the same ground types at two lists of families that agree
at each of their positions on argument lists of the position's arity. -/
theorem Ty.evalAll_congr_families (naturalCount : Nat) (arities : List Nat) (indexCount : Nat)
    (naturals : List Nat) (families families' : List (List Nat → GroundTy)) (indices : List Nat)
    (familiesAgree : ∀ position arity, arities[position]? = some arity →
      ∀ arguments : List Nat, arguments.length = arity →
        families.getD position (fun _ => .tuple []) arguments =
          families'.getD position (fun _ => .tuple []) arguments)
    (types : List Ty) (inScope : Ty.wellScopedAll naturalCount arities indexCount types = true) :
    Ty.evalAll naturals families indices types = Ty.evalAll naturals families' indices types :=
  Ty.evalAll_congr naturalCount arities naturals naturals families families' (fun _ _ => rfl)
    familiesAgree types indexCount indices indices (fun _ _ => rfl) inScope

/-- A type that is well scoped over some naturals does not depend on naturals beyond them. -/
theorem Ty.eval_append_naturals (arities : List Nat) (indexCount : Nat)
    (naturals extra : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat)
    (type : Ty) (inScope : type.wellScoped naturals.length arities indexCount = true) :
    type.eval (naturals ++ extra) families indices = type.eval naturals families indices :=
  Ty.eval_congr naturals.length arities (naturals ++ extra) naturals families families
    (fun _ below => getD_append_left below) (fun _ _ _ _ _ => rfl) type indexCount indices indices
    (fun _ _ => rfl) inScope

/-- Types of a list that are well scoped over some naturals do not depend on naturals beyond
them. -/
theorem Ty.evalAll_append_naturals (arities : List Nat) (indexCount : Nat)
    (naturals extra : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat)
    (types : List Ty) (inScope : Ty.wellScopedAll naturals.length arities indexCount types = true) :
    Ty.evalAll (naturals ++ extra) families indices types =
      Ty.evalAll naturals families indices types :=
  Ty.evalAll_congr naturals.length arities (naturals ++ extra) naturals families families
    (fun _ below => getD_append_left below) (fun _ _ _ _ _ => rfl) types indexCount indices
    indices (fun _ _ => rfl) inScope

/-- Families that agree with the first of two lists where it has entries agree at each position
of a list of arities as long as it. -/
private theorem familiesAgree_append (arities : List Nat)
    (families extra : List (List Nat → GroundTy)) (count : families.length = arities.length) :
    ∀ position arity, arities[position]? = some arity →
      ∀ arguments : List Nat, arguments.length = arity →
        (families ++ extra).getD position (fun _ => .tuple []) arguments =
          families.getD position (fun _ => .tuple []) arguments := by
  intro position _ present _ _
  have below : position < families.length := count ▸ (List.getElem?_eq_some_iff.mp present).1
  rw [getD_append_left below]

/-- A type that is well scoped over the arities of some families does not depend on families
beyond them. -/
theorem Ty.eval_append_families (naturalCount : Nat) (arities : List Nat) (indexCount : Nat)
    (naturals : List Nat) (families extra : List (List Nat → GroundTy)) (indices : List Nat)
    (count : families.length = arities.length)
    (type : Ty) (inScope : type.wellScoped naturalCount arities indexCount = true) :
    type.eval naturals (families ++ extra) indices = type.eval naturals families indices :=
  Ty.eval_congr_families naturalCount arities indexCount naturals _ _ indices
    (familiesAgree_append arities families extra count) type inScope

/-- Types of a list that are well scoped over the arities of some families do not depend on
families beyond them. -/
theorem Ty.evalAll_append_families (naturalCount : Nat) (arities : List Nat) (indexCount : Nat)
    (naturals : List Nat) (families extra : List (List Nat → GroundTy)) (indices : List Nat)
    (count : families.length = arities.length)
    (types : List Ty) (inScope : Ty.wellScopedAll naturalCount arities indexCount types = true) :
    Ty.evalAll naturals (families ++ extra) indices types =
      Ty.evalAll naturals families indices types :=
  Ty.evalAll_congr_families naturalCount arities indexCount naturals _ _ indices
    (familiesAgree_append arities families extra count) types inScope

/-- A type that is well scoped over some public naturals does not depend on public naturals
beyond them. -/
theorem Ty.eval_append_indices (naturalCount : Nat) (arities : List Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices more : List Nat)
    (type : Ty) (inScope : type.wellScoped naturalCount arities indices.length = true) :
    type.eval naturals families (indices ++ more) = type.eval naturals families indices :=
  Ty.eval_congr naturalCount arities naturals naturals families families (fun _ _ => rfl)
    (fun _ _ _ _ _ => rfl) type indices.length (indices ++ more) indices
    (fun _ below => getD_append_left below) inScope

/-- Types of a list that are well scoped over some public naturals do not depend on public
naturals beyond them. -/
theorem Ty.evalAll_append_indices (naturalCount : Nat) (arities : List Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices more : List Nat)
    (types : List Ty)
    (inScope : Ty.wellScopedAll naturalCount arities indices.length types = true) :
    Ty.evalAll naturals families (indices ++ more) types =
      Ty.evalAll naturals families indices types :=
  Ty.evalAll_congr naturalCount arities naturals naturals families families (fun _ _ => rfl)
    (fun _ _ _ _ _ => rfl) types indices.length (indices ++ more) indices
    (fun _ below => getD_append_left below) inScope

/-! ## Strict evaluation -/

/-- Where the strict evaluation of a static expression has a value, it is the value of the
total evaluation. -/
theorem NatExpr.eval_of_eval? (naturals indices : List Nat)
    (expression : NatExpr) :
    ∀ value, expression.eval? naturals indices = some value →
      expression.eval naturals indices = value := by
  induction expression with
  | literal constant =>
    intro value strict
    simpa [NatExpr.eval?, NatExpr.eval] using strict
  | parameter position =>
    intro value strict
    simp only [NatExpr.eval?] at strict
    simp [NatExpr.eval, List.getD_eq_getElem?_getD, strict]
  | index depth =>
    intro value strict
    simp only [NatExpr.eval?] at strict
    simp [NatExpr.eval, List.getD_eq_getElem?_getD, strict]
  | add left right leftLaw rightLaw =>
    intro value strict
    simp only [NatExpr.eval?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at strict
    obtain ⟨first, firstIs, second, secondIs, total⟩ := strict
    simp [NatExpr.eval, leftLaw first firstIs, rightLaw second secondIs, total]
  | sub left right leftLaw rightLaw =>
    intro value strict
    simp only [NatExpr.eval?, Option.bind_eq_some_iff] at strict
    obtain ⟨first, firstIs, second, secondIs, total⟩ := strict
    split at total
    · simp only [Option.some.injEq] at total
      simp [NatExpr.eval, leftLaw first firstIs, rightLaw second secondIs, total]
    · cases total
  | mul left right leftLaw rightLaw =>
    intro value strict
    simp only [NatExpr.eval?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at strict
    obtain ⟨first, firstIs, second, secondIs, total⟩ := strict
    simp [NatExpr.eval, leftLaw first firstIs, rightLaw second secondIs, total]
  | div left right leftLaw rightLaw =>
    intro value strict
    simp only [NatExpr.eval?, Option.bind_eq_some_iff] at strict
    obtain ⟨first, firstIs, second, secondIs, total⟩ := strict
    split at total
    · cases total
    · simp only [Option.some.injEq] at total
      simp [NatExpr.eval, leftLaw first firstIs, rightLaw second secondIs, total]
  | pow base exponent baseLaw exponentLaw =>
    intro value strict
    simp only [NatExpr.eval?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at strict
    obtain ⟨first, firstIs, second, secondIs, total⟩ := strict
    simp [NatExpr.eval, baseLaw first firstIs, exponentLaw second secondIs, total]
  | bitLength inner law =>
    intro value strict
    simp only [NatExpr.eval?, Option.map_eq_some_iff] at strict
    obtain ⟨first, firstIs, total⟩ := strict
    simp [NatExpr.eval, law first firstIs, total]


/-! ## Instances and leading naturals -/

/-- A type of an item, read at an instance of `own` naturals and evaluated at the naturals that
the instance is given, is the item's type at the given naturals beyond the instance's own and
at the instance's families, each at the instance's own naturals. -/
theorem Ty.eval_atInstance (type : Ty) (own : Nat) (families : List Ty) (arities : List Nat)
    (naturalCount indexCount : Nat)
    (typeScoped : type.wellScoped naturalCount arities indexCount = true)
    (count : families.length = arities.length)
    (familiesScoped :
      ((arities.zip families).all fun entry => entry.2.wellScoped own [] entry.1) = true)
    (given : List Nat) (anyFamilies : List (List Nat → GroundTy)) (indices : List Nat) :
    (type.atInstance own families).eval given anyFamilies indices =
      type.eval (given.drop own) (families.map (Ty.family (given.take own) [] [])) indices := by
  have substituted := Ty.eval_substitute_bodies (fun position => .parameter (position + own))
    families given anyFamilies indices (given.drop own)
    (fun position => by
      simp only [Size.eval_parameter, List.getD_eq_getElem?_getD, List.getElem?_drop,
        Nat.add_comm])
    type []
  simp only [List.nil_append] at substituted
  refine substituted.trans (Ty.eval_congr_families naturalCount arities indexCount _ _ _ _
    (fun position arity present arguments length => ?_) type typeScoped)
  obtain ⟨atArity, _⟩ := List.getElem?_eq_some_iff.mp present
  have below : position < families.length := count ▸ atArity
  have bodyScoped : families[position].wellScoped own [] arity = true :=
    List.all_eq_true.mp familiesScoped (arity, families[position]) (List.mem_of_getElem?
      (List.getElem?_zip_eq_some.mpr ⟨present, List.getElem?_eq_getElem below⟩))
  rw [getD_map_append_of_lt families _ _ below, getD_map_of_lt families _ below]
  have reversed : arguments.reverse.length = arity := by simpa using length
  exact Ty.eval_congr own [] given (given.take own) anyFamilies []
    (fun _ within => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt within])
    (fun _ _ absent => absurd absent (by simp)) families[position] arity
    (arguments.reverse ++ indices) (arguments.reverse ++ [])
    (fun _ within => by
      rw [getD_append_left (reversed ▸ within), getD_append_left (reversed ▸ within)])
    bodyScoped

/-- Types of an item, read at an instance and evaluated at the naturals that the instance is
given, are the item's types at the given naturals beyond the instance's own and at the
instance's families. -/
theorem Ty.evalAll_atInstance (types : List Ty) (own : Nat) (families : List Ty)
    (arities : List Nat) (naturalCount indexCount : Nat)
    (typesScoped : Ty.wellScopedAll naturalCount arities indexCount types = true)
    (count : families.length = arities.length)
    (familiesScoped :
      ((arities.zip families).all fun entry => entry.2.wellScoped own [] entry.1) = true)
    (given : List Nat) (anyFamilies : List (List Nat → GroundTy)) (indices : List Nat) :
    Ty.evalAll given anyFamilies indices (types.map (Ty.atInstance own families)) =
      Ty.evalAll (given.drop own) (families.map (Ty.family (given.take own) [] [])) indices
        types := by
  rw [Ty.wellScopedAll_eq_all, List.all_eq_true] at typesScoped
  simp only [Ty.evalAll_eq_map, List.map_map, Function.comp_def]
  exact List.map_congr_left fun type member =>
    Ty.eval_atInstance type own families arities naturalCount indexCount
      (typesScoped type member) count familiesScoped given anyFamilies indices

/-- A type of an item, read at an instance of the naturals `own` followed by the item's
naturals `rest`, is the item's type at `rest` and at the instance's families at `own`. -/
theorem Ty.eval_atInstance_append (type : Ty) (own rest : List Nat) (families : List Ty)
    (arities : List Nat) (naturalCount indexCount : Nat)
    (typeScoped : type.wellScoped naturalCount arities indexCount = true)
    (count : families.length = arities.length)
    (familiesScoped :
      ((arities.zip families).all fun entry => entry.2.wellScoped own.length [] entry.1) = true)
    (anyFamilies : List (List Nat → GroundTy)) (indices : List Nat) :
    (type.atInstance own.length families).eval (own ++ rest) anyFamilies indices =
      type.eval rest (families.map (Ty.family own [] [])) indices := by
  have law := Ty.eval_atInstance type own.length families arities naturalCount indexCount
    typeScoped count familiesScoped (own ++ rest) anyFamilies indices
  rwa [List.drop_left, List.take_left] at law

/-- Types of an item, read at an instance of the naturals `own` followed by the item's
naturals `rest`, are the item's types at `rest` and at the instance's families at `own`. -/
theorem Ty.evalAll_atInstance_append (types : List Ty) (own rest : List Nat) (families : List Ty)
    (arities : List Nat) (naturalCount indexCount : Nat)
    (typesScoped : Ty.wellScopedAll naturalCount arities indexCount types = true)
    (count : families.length = arities.length)
    (familiesScoped :
      ((arities.zip families).all fun entry => entry.2.wellScoped own.length [] entry.1) = true)
    (anyFamilies : List (List Nat → GroundTy)) (indices : List Nat) :
    Ty.evalAll (own ++ rest) anyFamilies indices (types.map (Ty.atInstance own.length families)) =
      Ty.evalAll rest (families.map (Ty.family own [] [])) indices types := by
  have law := Ty.evalAll_atInstance types own.length families arities naturalCount indexCount
    typesScoped count familiesScoped (own ++ rest) anyFamilies indices
  rwa [List.drop_left, List.take_left] at law

/-- A type at leading naturals, in a place, is the type at the values of the leading naturals
there followed by the naturals beyond the place's. -/
theorem Ty.eval_atLeading (type : Ty) (place remaining : List Nat) (leading : List Size)
    (leadingScoped : leading.all (·.wellScoped place.length 0) = true)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (type.atLeading place.length leading).eval (place ++ remaining) families indices =
      type.eval (leading.map (·.eval place []) ++ remaining) families indices := by
  refine Ty.eval_substitute _ (fun _ => none) (place ++ remaining) families indices _ families
    (fun position => ?_) (fun _ _ => rfl) (fun _ _ absent => nomatch absent) type []
  by_cases below : position < leading.length
  · rw [getD_map_append_of_lt leading _ remaining below]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem below, Option.getD_some]
    exact Size.eval_congr place.length _ _ (fun _ within => getD_append_left within) _ 0 _ _
      (fun _ none => absurd none (Nat.not_lt_zero _))
      (List.all_eq_true.mp leadingScoped _ (List.getElem_mem below))
  · have above : leading.length ≤ position := Nat.le_of_not_lt below
    have mapped : (leading.map (·.eval place [])).length ≤ position := by simpa using above
    rw [getD_append_right mapped]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none above, Option.getD_none,
      Size.eval_parameter, List.length_map]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

/-- Types at leading naturals, in a place, are the types at the values of the leading naturals
there followed by the naturals beyond the place's. -/
theorem Ty.evalAll_atLeading (types : List Ty) (place remaining : List Nat)
    (leading : List Size) (leadingScoped : leading.all (·.wellScoped place.length 0) = true)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    Ty.evalAll (place ++ remaining) families indices
        (types.map (Ty.atLeading place.length leading)) =
      Ty.evalAll (leading.map (·.eval place []) ++ remaining) families indices types := by
  simp only [Ty.evalAll_eq_map, List.map_map, Function.comp_def,
    Ty.eval_atLeading _ place remaining leading leadingScoped]

end

end Quod.Datum

namespace Demonstrandum

open Quod.Datum

public section

/-- The instance of a declaration's type, at the place of use, is the declaration's type at
the values of the arguments there. `arities` are the arities of the declaration's families. -/
theorem eval_instantiate (type : Ty) (naturals : List Size) (families : List Ty)
    (arities : List Nat)
    (closed : type.wellScoped naturals.length arities 0 = true)
    (count : families.length = arities.length)
    (useNaturals : List Nat) (useFamilies : List (List Nat → GroundTy)) (useIndices : List Nat) :
    (Ty.instantiate naturals families type).eval useNaturals useFamilies useIndices =
      type.eval (naturals.map (·.eval useNaturals useIndices))
        (families.map (Ty.family useNaturals useFamilies useIndices)) [] := by
  have substituted := Ty.eval_substitute_bodies
    (fun position => naturals.getD position .zero) families useNaturals useFamilies
    useIndices (naturals.map (·.eval useNaturals useIndices))
    (fun position => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases naturals[position]? with
      | none => exact Size.eval_zero useNaturals useIndices
      | some _ => rfl)
    type []
  simp only [List.nil_append] at substituted
  have mapped : (families.map (Ty.family useNaturals useFamilies useIndices)).length =
      arities.length := by simpa using count
  refine substituted.trans ?_
  rw [Ty.eval_append_families naturals.length arities 0 _ _ _ _ mapped type closed]
  exact Ty.eval_append_indices naturals.length arities _ _ [] useIndices type closed

/-- The instances of the types of a declaration, at the place of use, are its types at
the values of the arguments there. -/
theorem evalAll_instantiate (types : List Ty) (naturals : List Size) (families : List Ty)
    (arities : List Nat)
    (closed : Ty.wellScopedAll naturals.length arities 0 types = true)
    (count : families.length = arities.length)
    (useNaturals : List Nat) (useFamilies : List (List Nat → GroundTy)) (useIndices : List Nat) :
    Ty.evalAll useNaturals useFamilies useIndices (types.map (Ty.instantiate naturals families)) =
      Ty.evalAll (naturals.map (·.eval useNaturals useIndices))
        (families.map (Ty.family useNaturals useFamilies useIndices)) [] types := by
  rw [Ty.wellScopedAll_eq_all, List.all_eq_true] at closed
  simp only [Ty.evalAll_eq_map, List.map_map, Function.comp_def]
  exact List.map_congr_left fun type member =>
    eval_instantiate type naturals families arities (closed type member) count useNaturals
      useFamilies useIndices

/-- A type written over its own naturals and some families, with its naturals instantiated at
naturals of a use and its families kept, is, read where the use runs, the type at the values
of those naturals and at the families. -/
theorem eval_instantiate_naturals (type : Ty) (sizes : List Size) (naturalCount : Nat)
    (arities : List Nat) (closed : type.wellScoped naturalCount arities 0 = true)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (Ty.instantiate sizes [] type).eval naturals families indices =
      type.eval (sizes.map (·.eval naturals indices)) families [] := by
  have substituted := Ty.eval_substitute_bodies (fun position => sizes.getD position .zero)
    [] naturals families indices (sizes.map (·.eval naturals indices))
    (fun position => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases sizes[position]? with
      | none => exact Size.eval_zero naturals indices
      | some _ => rfl)
    type []
  simp only [List.nil_append, List.map_nil, List.length_nil, List.drop_zero] at substituted
  exact substituted.trans (Ty.eval_append_indices naturalCount arities _ families [] indices type
    closed)

end

end Demonstrandum
