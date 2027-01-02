module

public import Demonstrandum.Source.Unsized.Site
import Demonstrandum.Semantics.Checked.Expression
import Demonstrandum.Source.Round.Renamed

/-!
# What a computation gives where a description runs

A step of a description that computes a value reads what is in scope where it stands. A computation
that moves values gives them (`computed_tuple`, `computed_list`, `computed_part`). One with a
function gives the value of its typed expression (`Expr.computed_eq`), where a closed check finds
the typed expression in the written one at the values that it reads (`Expr.computes`).
-/

namespace Demonstrandum.Unsized

open Quod.Datum Demonstrandum.Source

@[expose] public section

/-- A written expression over the values at some positions alone, in the order of the positions;
none where it reads another value. -/
def among (positions : List Nat) (written : Expression) : Except Unit Expression :=
  written.rename fun position =>
    match positions.idxOf? position with
    | some place => .ok place
    | none => .error ()

/-- **Whether a typed expression is a written one that reads the values at some positions**, whose
types are given, at as many naturals and public naturals: the check gives the written one its type
there. -/
def Expr.computes {table : List Primitive} {shapes : List Shape} {shape : Shape}
    (expression : Expr table shapes shape) (vocabulary : Vocabulary) (naturals indices : Nat)
    (positions : List Nat) (types : List Ty) (type : Ty) (written : Expression) : Bool :=
  match among positions written with
  | .ok alone => expression.fits alone && Shape.ofAll shapes types && shape.of type &&
      match (Place.mk vocabulary naturals [] [] [] [] false none).checkExpression indices types
        type alone with
      | .ok _ => true
      | .error _ => false
  | .error _ => false

end

public section

/-- Each place among values that are read has what stands at the position that it reads. -/
theorem found_at {α : Type} {held found : List α} : {positions : List Nat} →
    valuesAt held positions = some found → ∀ place : Nat,
      match positions[place]? with
      | some position => ∃ one, held[position]? = some one ∧ found[place]? = some one
      | none => found[place]? = none
  | [], values, place => by
    cases values
    rfl
  | first :: rest, values, place => by
    obtain ⟨one, others, here, there, rfl⟩ := of_valuesAt_cons values
    cases place with
    | zero => exact ⟨one, here, rfl⟩
    | succ place => exact found_at there place

/-- Values that are found stand also at the positions of some places among theirs, in any order and
each as often as its place is there. -/
theorem valuesAt_again {α : Type} {held found : List α} {positions : List Nat}
    (values : valuesAt held positions = some found) : (places : List Nat) →
      valuesAt held (places.filterMap (positions[·]?)) = some (places.filterMap (found[·]?))
  | [] => rfl
  | place :: rest => by
    have later := valuesAt_again values rest
    have here := found_at values place
    cases at_place : positions[place]? with
    | none =>
      rw [at_place] at here
      simpa only [List.filterMap_cons, at_place, here] using later
    | some position =>
      rw [at_place] at here
      obtain ⟨one, stands, found⟩ := here
      simpa only [List.filterMap_cons, at_place, found] using valuesAt_more stands later

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {table : List Primitive}
  {functions : Primitive.Values I.carrier table} {missing : (key : Key) → I.carrier key}

/-! ## Computations that move values -/

/-- **A tuple of values in scope** is the tuple of what stands there. -/
theorem computed_tuple {bench : Bench I} {indices : List Nat} {held found : List (Val I.carrier)}
    {type : Ty} {positions : List Nat} (values : valuesAt held positions = some found) :
    actionMeaning bench indices held (.compute type (.tuple positions)) = pure (.tuple found) := by
  change orEnd (Val.tuple <$> inScope (valuesAt held positions)) = _
  rw [values]
  rfl

/-- **A sequence of values in scope** is the sequence of what stands there. -/
theorem computed_list {bench : Bench I} {indices : List Nat} {held found : List (Val I.carrier)}
    {type : Ty} {positions : List Nat} (values : valuesAt held positions = some found) :
    actionMeaning bench indices held (.compute type (.sequence positions)) =
      pure (.sequence found.toArray) := by
  change orEnd ((fun found : List (Val I.carrier) => Val.sequence found.toArray) <$>
    inScope (valuesAt held positions)) = _
  rw [values]
  rfl

/-- **A part of a tuple in scope** is what stands at its place in the tuple. -/
theorem computed_part {bench : Bench I} {indices : List Nat} {held items : List (Val I.carrier)}
    {type : Ty} {whole position : Nat} {item : Val I.carrier}
    (values : valuesAt held [whole] = some [.tuple items]) (found : items[position]? = some item) :
    actionMeaning bench indices held (.compute type (.project whole position)) = pure item := by
  obtain ⟨_, _, here, _, same⟩ := of_valuesAt_cons values
  cases same
  unfold actionMeaning evalExpression
  simp only [here, found]
  rfl

/-! ## Computations with a function -/

/-- An expression over the values that it reads alone has its value over the whole scope. -/
theorem evalExpression_among (environment : Environment I) (naturals indices : List Nat)
    {held found : List (Val I.carrier)} {positions : List Nat}
    (values : valuesAt held positions = some found) {written alone : Expression}
    (same : among positions written = .ok alone) :
    evalExpression I environment naturals indices held written =
      evalExpression I environment naturals indices found alone := by
  refine (Round.evalExpression_renamed environment naturals indices (fun joint mine theirs first
    second => ?_) written same (Round.rename_ok (ε := Unit) written)).symm
  cases second
  split at first
  · rename_i place at_place
    cases first
    obtain ⟨below, here, _⟩ := List.idxOf?_eq_some_iff.mp at_place
    have stands := found_at values mine
    rw [List.getElem?_eq_some_iff.mpr ⟨below, here⟩] at stands
    obtain ⟨one, held, found⟩ := stands
    exact found.trans held.symm
  · cases first

/-- What a bench with no family owes the place of an expression alone. -/
private theorem fits_alone {part : Vocabulary} (holds : vocabulary.holds part = true)
    (naturals : List Nat) :
    Fits I ⟨part, naturals.length, [], [], [], [], false, none⟩ [] ⟨[], [], []⟩ naturals where
  holds := holds
  naturals := rfl
  count := rfl
  classes _ _ found := by simp at found
  slotsScoped _ member := by simp at member
  packagesScoped _ member := by simp at member
  slots := .nil
  packages := .nil

/-- **A computation where a description runs** gives the value of its typed expression, of what the
expression reads of the values that it stands at. -/
theorem Expr.computed_eq {part : Vocabulary} (holds : vocabulary.holds part = true)
    (agree : Interprets I table functions) {shapes : List Shape} {shape : Shape}
    {expression : Expr table shapes shape} {positions : List Nat} {types : List Ty} {type : Ty}
    {code : Expression} {naturals indices : List Nat}
    (computes : expression.computes part naturals.length indices.length positions types type
      code = true)
    {bench : Bench I} (none : bench.environment.families = []) (own : bench.naturals = naturals)
    {held : List (Val I.carrier)}
    (arguments : ElAll I.carrier (Ty.tidyAll naturals [] indices types))
    (values : valuesAt held positions = some (encodeAll I.carrier _ arguments))
    {known : Shape.Values I.carrier shapes}
    (written : Shape.Written missing shapes (Ty.tidyAll naturals [] indices types) arguments
      known) :
    actionMeaning bench indices held (.compute type code) =
      pure (shape.write (type.tidy naturals [] indices)
        (expression.value functions I.equal naturals indices known)) := by
  subst own
  unfold Expr.computes at computes
  split at computes
  swap
  · cases computes
  rename_i alone same
  simp only [Bool.and_eq_true] at computes
  obtain ⟨⟨⟨fits, shaped⟩, result⟩, checked⟩ := computes
  split at checked
  swap
  · cases checked
  rename_i passes
  revert arguments
  rw [Ty.tidyAll_eq, Ty.tidy_eq]
  intro arguments values written
  have alike : evalExpression I bench.environment bench.naturals indices held code =
      evalExpression I ⟨[], [], []⟩ bench.naturals indices (encodeAll I.carrier _ arguments)
        alone := by
    rw [← evalExpression_among ⟨[], [], []⟩ bench.naturals indices values same]
    cases code <;> simp only [evalExpression, none]
  have safe := checkExpression_safe I ⟨part, bench.naturals.length, [], [], [], [], false,
    Option.none⟩ [] ⟨[], [], []⟩ bench.naturals (fits_alone holds bench.naturals) indices types
    (encodeAll I.carrier _ arguments) type alone passes
    (by rw [groundAll, ← Ty.evalAll_eq_map]; exact readsAll_encodeAll I _ arguments)
  change orEnd (evalExpression I bench.environment bench.naturals indices held code) = _
  rw [alike]
  rcases expression.right agree ⟨[], [], []⟩ bench.naturals indices
    (written.are (Shape.atAll_eval bench.naturals [] _ _ shaped indices)) alone fits with
    ⟨value, gives, right⟩ | fault
  · rw [gives]
    obtain ⟨typed, _, rfl⟩ := written_of_reads I _ _ (safe.2 value gives)
    exact congrArg pure (Shape.encode_eq_write _ _
      (Shape.at_eval bench.naturals [] _ _ result indices) typed _ right)
  · exact absurd rfl (safe.1 _ fault)

end

end Demonstrandum.Unsized
