module

public import Demonstrandum.Semantics.Checked.Iteration
public import Demonstrandum.Semantics.Unsized.Code
public import Demonstrandum.Semantics.Unsized.Core
import Demonstrandum.Semantics.Checked.Larger
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Types.Instantiate

/-!
# Code means the function that it is as typed code

Where typed code is a definition in hand (`Function.is`) and the check passes the definition, its
meaning at typed arguments is one value: the function of the typed code at what it reads of them,
written at the type of the result (`Function.meaning_eq`). It holds at every value of the sizes, and
no length is compared in its proof. What reads at which type is what the check says, by its own
theorem (`meaning_safe`): here it is only shown that a run of the code gives the value of the
function or ends with a fault (`Gives`), and the check excludes the fault.
-/

namespace Demonstrandum.Unsized

open Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- **Whether an interpretation gives these functions**: a call at values of the shapes of the
parameters gives the value that the function says, or ends with a fault. So it says nothing at a key
that is not declared or that takes a type, nor at another number of naturals than the declaration
has: there every call is a fault. What rests on it asks for the check of the code, which passes no
such call. -/
@[expose] def Interprets (I : Interpretation vocabulary) :
    (table : List Primitive) → Primitive.Values I.carrier table → Prop
  | [], _ => True
  | one :: rest, functions =>
    (∀ (sizes : List Nat) (found : List (Val I.carrier))
      (known : Shape.Values I.carrier one.parameters), Shape.AllAre one.parameters found known →
        Right (one.result.Is · (functions.1 sizes known)) (I.apply one.key ⟨sizes, []⟩ found)) ∧
      Interprets I rest functions.2

/-- A process that gives a good value, or ends with a fault. -/
@[expose] def Gives {α : Type} (good : α → Prop) (process : Process I α) : Prop :=
  (∃ value, process = pure value ∧ good value) ∨ process = exit .fault

/-- What holds of a run by parts holds of the run. -/
@[expose] def gives : ProcessRule I where
  holds := Gives
  pure good := .inl ⟨_, rfl, good⟩
  bind := by
    rintro α β p q process rest (⟨value, rfl, good⟩ | rfl) next
    · rw [pure_bind]
      exact next value good
    · exact .inr (exit_bind _ _)

theorem gives_orEnd {α : Type} {good : α → Prop} {outcome : Except Ending α}
    (right : Right good outcome) : Gives (I := I) good (orEnd outcome) := by
  rcases right with ⟨value, rfl, is⟩ | rfl
  · exact .inl ⟨value, rfl, is⟩
  · exact .inr rfl

/-! ## Values in scope -/

theorem Has.found {carrier : Carriers} {shape : Shape} : {scope : List Shape} →
    (place : Has scope shape) → {values : List (Val carrier)} →
      {known : Shape.Values carrier scope} → Shape.AllAre scope values known →
        ∃ value, values[place.position]? = some value ∧ shape.Is value (place.value known)
  | _, .here, _, _, ⟨first, _, same, is, _⟩ => ⟨first, by rw [same]; rfl, is⟩
  | _, .there place, _, _, ⟨_, others, same, _, are⟩ => by
    obtain ⟨value, here, is⟩ := place.found are
    exact ⟨value, by rw [same]; exact here, is⟩

/-- What is read at a position and then at others. -/
theorem valuesAt_more {α : Type} {values : List α} {position : Nat} {rest : List Nat} {value : α}
    {others : List α} (here : values[position]? = some value)
    (there : valuesAt values rest = some others) :
    valuesAt values (position :: rest) = some (value :: others) := by
  simp only [valuesAt, here, there]

theorem Args.found {carrier : Carriers} {scope : List Shape} {values : List (Val carrier)}
    {known : Shape.Values carrier scope} (are : Shape.AllAre scope values known) :
    {shapes : List Shape} → (arguments : Args scope shapes) →
      ∃ found, valuesAt values arguments.positions = some found ∧
        Shape.AllAre shapes found (arguments.value known)
  | _, .none => ⟨[], rfl, rfl⟩
  | _, .more first others => by
    obtain ⟨value, here, is⟩ := first.found are
    obtain ⟨found, there, rest⟩ := others.found are
    exact ⟨value :: found, valuesAt_more here there, value, found, rfl, is, rest⟩

theorem places_found {carrier : Carriers} {scope : List Shape} {values : List (Val carrier)}
    {known : Shape.Values carrier scope} (are : Shape.AllAre scope values known) {item : Shape}
    (other : item.Value carrier) : (places : List (Has scope item)) →
      ∃ found, valuesAt values (places.map (·.position)) = some found ∧
        ∀ (place : Nat) (below : place < found.length),
          item.Is found[place] (((places.map (·.value known))[place]?).getD other)
  | [] => ⟨[], rfl, fun _ below => absurd below (Nat.not_lt_zero _)⟩
  | first :: rest => by
    obtain ⟨value, here, is⟩ := first.found are
    obtain ⟨found, there, each⟩ := places_found are other rest
    refine ⟨value :: found, valuesAt_more here there, fun place below => ?_⟩
    cases place with
    | zero => exact is
    | succ place => exact each place (Nat.lt_of_succ_lt_succ below)

/-- The sizes that code gives are their values in the form that an author writes, or a fault. -/
theorem sizes_tidy_or_fault (naturals indices : List Nat) : (sizes : List Size) →
    sizes.mapM (sized naturals indices) = .ok (sizes.map (·.tidy naturals indices)) ∨
      sizes.mapM (sized naturals indices) = .error .fault
  | [] => .inl rfl
  | size :: rest => by
    rw [List.mapM_cons, sized_eq]
    split
    · rcases sizes_tidy_or_fault naturals indices rest with same | fault
      · rw [same, ← Size.tidy_eq]
        exact .inl rfl
      · rw [fault]
        exact .inr rfl
    · exact .inr rfl

/-! ## Expressions -/

variable {table : List Primitive} {functions : Primitive.Values I.carrier table}

theorem Has.agrees {one : Primitive} : {table : List Primitive} → (which : Has table one) →
    {functions : Primitive.Values I.carrier table} → Interprets I table functions →
      ∀ (sizes : List Nat) (found : List (Val I.carrier))
        (known : Shape.Values I.carrier one.parameters), Shape.AllAre one.parameters found known →
          Right (one.result.Is · (which.function functions sizes known))
            (I.apply one.key ⟨sizes, []⟩ found)
  | _, .here, _, agree => agree.1
  | _, .there which, _, agree => which.agrees agree.2

/-- The core gives the functions of truth values. -/
theorem interprets_truths : Interprets I truths (truthValues I.carrier) := by
  refine ⟨fun sizes found known are => ?_, fun sizes found known are => ?_,
    fun sizes found known are => ?_, trivial⟩
  · obtain ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := are
    exact right_of_apply I (declaration := Core.boolOr) rfl rfl
      (I.apply_encodeAll _ _ (boolOr I.carrier) rfl ⟨[], []⟩ rfl (known.1, known.2.1, ())) sizes
  · obtain ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := are
    exact right_of_apply I (declaration := Core.boolAnd) rfl rfl
      (I.apply_encodeAll _ _ (boolAnd I.carrier) rfl ⟨[], []⟩ rfl (known.1, known.2.1, ())) sizes
  · obtain ⟨_, _, rfl, rfl, rfl⟩ := are
    exact right_of_apply I (declaration := Core.boolNot) rfl rfl
      (I.apply_encodeAll _ _ (boolNot I.carrier) rfl ⟨[], []⟩ rfl (known.1, ())) sizes

/-- A call of a function gives what the function gives at the values in scope. -/
theorem right_function {environment : Environment I} {naturals indices : List Nat}
    {values : List (Val I.carrier)} {key : Key} {sizes : List Size} {families : List Ty}
    {positions : List Nat} {found : List (Val I.carrier)} {good : Val I.carrier → Prop}
    (taken : valuesAt values positions = some found)
    (right : Right good (I.apply key ⟨sizes.map (·.tidy naturals indices),
      families.map (Ty.family naturals environment.families indices)⟩ found)) :
    Right good (evalExpression I environment naturals indices values
      (.function key ⟨sizes, families⟩ positions)) := by
  unfold evalExpression
  simp only [taken]
  rcases sizes_tidy_or_fault naturals indices sizes with same | fault
  · rw [same]
    exact right
  · rw [fault]
    exact .inr rfl

theorem Expr.right (agree : Interprets I table functions) (environment : Environment I)
    (naturals indices : List Nat) {scope : List Shape} {values : List (Val I.carrier)}
    {known : Shape.Values I.carrier scope} (are : Shape.AllAre scope values known) {shape : Shape}
    (expression : Expr table scope shape) (written : Expression)
    (fits : expression.fits written = true) :
    Right (shape.Is · (expression.value functions I.equal naturals indices known))
      (evalExpression I environment naturals indices values written) := by
  cases expression with
  | function which sizes arguments =>
    cases written with
    | function key statics positions =>
      obtain ⟨rfl, rfl, none, rfl⟩ := of_decide_eq_true fits
      obtain ⟨sizes, families⟩ := statics
      obtain rfl := List.eq_nil_of_length_eq_zero none
      obtain ⟨found, taken, are⟩ := arguments.found are
      exact right_function taken (which.agrees agree _ _ _ are)
    | _ => cases fits
  | truth which arguments =>
    cases written with
    | function key statics positions =>
      obtain ⟨rfl, same, none, rfl⟩ := of_decide_eq_true fits
      obtain ⟨sizes, families⟩ := statics
      obtain rfl : sizes = _ := same
      obtain rfl := List.eq_nil_of_length_eq_zero none
      obtain ⟨found, taken, are⟩ := arguments.found are
      exact right_function taken (which.agrees interprets_truths _ _ _ are)
    | _ => cases fits
  | get before after sequence =>
    cases written with
    | function key statics positions =>
      obtain ⟨rfl, same, one, rfl⟩ := of_decide_eq_true fits
      obtain ⟨sizes, families⟩ := statics
      obtain rfl : sizes = _ := same
      obtain ⟨family, rfl⟩ := List.length_eq_one_iff.mp one
      obtain ⟨found, taken, are⟩ := (Args.more sequence .none).found are
      exact right_function taken (apply_get I _ _ _ are)
    | _ => cases fits
  | append length other first second =>
    cases written with
    | function key statics positions =>
      obtain ⟨rfl, same, one, rfl⟩ := of_decide_eq_true fits
      obtain ⟨sizes, families⟩ := statics
      obtain rfl : sizes = _ := same
      obtain ⟨family, rfl⟩ := List.length_eq_one_iff.mp one
      obtain ⟨found, taken, are⟩ := (Args.more first (.more second .none)).found are
      exact right_function taken (apply_append I _ _ _ are)
    | _ => cases fits
  | chunks rows width sequence =>
    cases written with
    | function key statics positions =>
      obtain ⟨rfl, same, one, rfl⟩ := of_decide_eq_true fits
      obtain ⟨sizes, families⟩ := statics
      obtain rfl : sizes = _ := same
      obtain ⟨family, rfl⟩ := List.length_eq_one_iff.mp one
      obtain ⟨found, taken, are⟩ := (Args.more sequence .none).found are
      exact right_function taken (apply_chunks I _ _ _ are)
    | _ => cases fits
  | equal flat first second =>
    cases written with
    | function key statics positions =>
      obtain ⟨rfl, same, one, rfl⟩ := of_decide_eq_true fits
      obtain ⟨sizes, families⟩ := statics
      obtain rfl : sizes = _ := same
      obtain ⟨family, rfl⟩ := List.length_eq_one_iff.mp one
      obtain ⟨found, taken, are⟩ := (Args.more first (.more second .none)).found are
      exact right_function taken (apply_equal I flat _ are)
    | _ => cases fits
  | natural value =>
    cases written with
    | natural found =>
      cases found with
      | literal found =>
        obtain rfl := of_decide_eq_true fits
        exact .inl ⟨_, rfl, rfl⟩
      | _ => cases fits
    | _ => cases fits
  | boolean value =>
    cases written with
    | boolean found =>
      obtain rfl := of_decide_eq_true fits
      exact .inl ⟨_, rfl, rfl⟩
    | _ => cases fits
  | tuple items =>
    cases written with
    | tuple positions =>
      obtain rfl := of_decide_eq_true fits
      obtain ⟨found, taken, are⟩ := items.found are
      refine .inl ⟨.tuple found, ?_, found, rfl, are⟩
      change Val.tuple <$> inScope (valuesAt values items.positions) = _
      rw [taken]
      rfl
    | _ => cases fits
  | part whole which =>
    cases written with
    | project found position =>
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true fits
      obtain ⟨_, here, items, rfl, are⟩ := whole.found are
      obtain ⟨value, there, is⟩ := which.found are
      refine .inl ⟨value, ?_, is⟩
      unfold evalExpression
      simp only [here, there]
      rfl
    | _ => cases fits
  | list first others =>
    cases written with
    | sequence positions =>
      obtain rfl := of_decide_eq_true fits
      obtain ⟨found, taken, each⟩ := places_found are (first.value known) (first :: others)
      refine .inl ⟨.sequence found.toArray, ?_, found.toArray, rfl, fun place below => ?_⟩
      swap
      · have is := each place below
        cases others with
        | nil => cases place <;> exact is
        | cons => exact is
      change (fun found : List (Val I.carrier) => Val.sequence found.toArray) <$>
        inScope (valuesAt values _) = _
      rw [taken]
      rfl
    | _ => cases fits

/-! ## Loops -/

theorem valuesAt_snoc {α : Type} {values : List α} {last : Nat} {one : α}
    (here : values[last]? = some one) : (positions : List Nat) → {found : List α} →
      valuesAt values positions = some found →
        valuesAt values (positions ++ [last]) = some (found ++ [one])
  | [], found, same => by
    obtain rfl := Option.some.inj same
    exact valuesAt_more here rfl
  | position :: rest, found, same => by
    cases first : values[position]? with
    | none => simp [valuesAt, first] at same
    | some value =>
      cases others : valuesAt values rest with
      | none => simp [valuesAt, first, others] at same
      | some more =>
        rw [valuesAt_more first others] at same
        obtain rfl := Option.some.inj same
        exact valuesAt_more first (valuesAt_snoc here rest others)

theorem itemsAt_snoc {carrier : Carriers} {last : Array (Val carrier)} {round : Nat} :
    (read : List (Val carrier)) → {items : List (Val carrier)} →
      itemsAt (read ++ [.sequence last]) round = some items →
        ∃ before one, itemsAt read round = some before ∧ last[round]? = some one ∧
          items = before ++ [one]
  | [], items, same => by
    cases here : last[round]? with
    | none => simp [itemsAt, here] at same
    | some one =>
      simp only [itemsAt, List.nil_append, List.mapM_cons, here, List.mapM_nil] at same
      exact ⟨[], one, rfl, rfl, (Option.some.inj same).symm⟩
  | value :: rest, items, same => by
    cases value with
    | sequence first =>
      cases here : first[round]? with
      | none => simp [itemsAt, here] at same
      | some item =>
        cases more : itemsAt (rest ++ [.sequence last]) round with
        | none =>
          unfold itemsAt at more
          simp [itemsAt, here, more] at same
        | some others =>
          obtain ⟨before, one, firsts, there, rfl⟩ := itemsAt_snoc rest more
          unfold itemsAt at more firsts
          refine ⟨item :: before, one, ?_, there, ?_⟩
          · simp [itemsAt, here, firsts]
          · simp only [itemsAt, List.cons_append, List.mapM_cons, here, more] at same
            exact (Option.some.inj same).symm
    | _ => simp [itemsAt] at same

theorem Over.found {carrier : Carriers} {scope : List Shape} {values : List (Val carrier)}
    {known : Shape.Values carrier scope} (are : Shape.AllAre scope values known) :
    {inner : List Shape} → (over : Over scope inner) →
      ∃ read, valuesAt values over.positions = some read ∧
        ∀ (round : Nat) (items : List (Val carrier)), itemsAt read round = some items →
          Shape.AllAre inner (items.reverse ++ values) (over.value known round)
  | _, .none => ⟨[], rfl, fun _ items same => by
      obtain rfl := Option.some.inj same
      exact are⟩
  | _, .more before sequence => by
    obtain ⟨read, taken, each⟩ := before.found are
    obtain ⟨_, here, last, rfl, item⟩ := sequence.found are
    have all : valuesAt values (Over.more before sequence).positions =
        some (read ++ [Val.sequence last]) := valuesAt_snoc here _ taken
    refine ⟨_, all, fun round items same => ?_⟩
    obtain ⟨first, one, firsts, there, rfl⟩ := itemsAt_snoc read same
    obtain ⟨below, rfl⟩ := Array.getElem?_eq_some_iff.mp there
    rw [List.reverse_append]
    exact ⟨_, first.reverse ++ values, rfl, item round below, each round first firsts⟩

/-- **A loop gives the states of the recursion over its rounds**, and the item of each round. -/
theorem gives_loop {state item : Shape} {naturals indices : List Nat}
    {values read : List (Val I.carrier)} {bound : Size} {initial : Nat} {over : List Nat}
    {round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)}
    {start : Val I.carrier} (begins : values[initial]? = some start)
    (taken : valuesAt values over = some read)
    (step : Nat → state.Value I.carrier → state.Value I.carrier) (made : Nat → item.Value I.carrier)
    (first : state.Value I.carrier) (is : state.Is start first)
    (each : ∀ (done : Nat) (items : List (Val I.carrier)) (held : Val I.carrier),
      itemsAt read done = some items → state.Is held (stateAt step first done) →
        Gives ((Shape.tuple [state, item]).Is · (stateAt step first (done + 1), made done, ()))
          (round done (bound.tidy naturals indices - done - 1) held items)) :
    Gives ((Shape.tuple [state, .sequence item]).Is ·
        (stateAt step first (bound.tidy naturals indices), made, ()))
      (loopMeaning naturals indices values bound initial over round) := by
  dsimp only [loopMeaning, loopRounds]
  rw [begins, taken, sized_eq, ← Size.tidy_eq]
  by_cases within : bound.wellScoped naturals.length indices.length = true
  · rw [ite_eq_left within]
    refine gives.map (gives.rounds_hold (bound.tidy naturals indices) _
      (fun done held => state.Is held (stateAt step first done))
      (fun done one => item.Is one (made done.val)) (fun done held isGood => ?_) start is) ?_
    · cases same : itemsAt read done.val with
      | none => exact .inr rfl
      | some items =>
        refine gives.bind (each done.val items held same isGood) ?_
        rintro _ ⟨_, rfl, next, _, rfl, one, _, _, rfl, two, rfl⟩
        exact .inl ⟨_, rfl, one, two⟩
    · rintro ⟨last, items⟩ ⟨one, all⟩
      exact ⟨_, rfl, _, _, rfl, one, _, _, rfl, is_ofFn all, rfl⟩
  · rw [ite_eq_right within]
    exact .inr rfl

/-! ## Statements and definitions -/

/-- What fills a slot with no leading natural means there what it means. -/
theorem meanings_at (own : List Nat) (filler : Resolved) :
    (slots : List (Resolved × List Size)) → (slot : Nat) → slots[slot]? = some (filler, []) →
      (meanings I own slots)[slot]? = some (meaning I filler)
  | [], _, same => by simp at same
  | (_, _) :: _, 0, same => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
    rfl
  | _ :: rest, slot + 1, same => meanings_at own filler rest slot same

/-- What holds of a fault and of the run of its statements holds of a definition with no naturals
and no family of its own. -/
theorem meaning_holds {program : Resolved} {statements : List Statement} {last : Nat}
    {slots : List (Resolved × List Size)} (is : bodyOf program = some (.mk statements last, slots))
    {holds : Process I (Val I.carrier) → Prop} (fault : holds (exit .fault)) {given : List Nat}
    {values : List (Val I.carrier)}
    (run : ∀ environment : Environment I, environment.slots = meanings I [] slots →
      holds (evalStatements I environment given statements last [] values.reverse)) :
    holds (meaning I program given values) := by
  obtain ⟨code, count, families, interfaces, fillers, packages⟩ := program
  cases count with
  | succ count => cases is
  | zero =>
    cases families with
    | cons family families => cases is
    | nil =>
      obtain ⟨body, rfl⟩ := Prod.mk.inj (Option.some.inj is)
      rw [meaning_mk, ite_eq_left (Nat.zero_le _)]
      unfold eval
      split
      · rw [body]
        exact run _ rfl
      · exact fault

/-- What holds of a fault and of the run of what is called, at the values of the sizes and of the
places, holds of the call. -/
theorem call_holds {own : List Nat} {slots inner : List (Resolved × List Size)}
    {environment : Environment I} (filled : environment.slots = meanings I own slots) {slot : Nat}
    {statements : List Statement} {last : Nat}
    (called : calledAt slots slot = some (statements, last, inner)) {naturals indices : List Nat}
    {values found : List (Val I.carrier)} {positions : List Nat}
    (taken : valuesAt values positions = some found) {given : List Size}
    {holds : Process I (Val I.carrier) → Prop} (fault : holds (exit .fault))
    (run : ∀ environment : Environment I, environment.slots = meanings I [] inner →
      holds (evalStatements I environment (given.map (·.tidy naturals indices)) statements last []
        found.reverse)) :
    holds (callMeaning environment naturals indices values slot given positions) := by
  unfold calledAt at called
  split at called
  · rename_i filler at_slot
    split at called
    · rename_i body place fillers of_filler
      cases called
      unfold callMeaning
      rw [filled, meanings_at own filler slots slot at_slot, taken]
      rcases sizes_tidy_or_fault naturals indices given with read | wrong
      · rw [read]
        exact meaning_holds of_filler fault run
      · rw [wrong]
        exact fault
    · cases called
  · cases called

theorem onto_are {carrier : Carriers} : (shapes : List Shape) → {scope : List Shape} →
    {values others : List (Val carrier)} → {known : Shape.Values carrier shapes} →
      {around : Shape.Values carrier scope} → Shape.AllAre shapes values known →
        Shape.AllAre scope others around →
          Shape.AllAre (shapes.reverseAux scope) (values.reverseAux others)
            (onto shapes known around)
  | [], _, _, _, _, _, rfl, there => there
  | _ :: rest, _, _, _, _, _, ⟨first, more, same, is, are⟩, there => by
    subst same
    exact onto_are rest (values := more) (others := first :: _) are ⟨_, _, rfl, is, there⟩

theorem Block.gives (agree : Interprets I table functions) {scope : List Shape} {shape : Shape}
    (block : Block table scope shape) :
    ∀ (environment : Environment I) (own : List Nat) (slots : List (Resolved × List Size)),
      environment.slots = meanings I own slots → ∀ (statements : List Statement) (last : Nat),
        block.fits slots statements last = true → ∀ (naturals indices : List Nat)
          (values : List (Val I.carrier)) (known : Shape.Values I.carrier scope),
            Shape.AllAre scope values known →
              Gives (shape.Is · (block.value functions I.equal naturals indices known))
                (evalStatements I environment naturals statements last indices values) := by
  induction block with
  | result place =>
    intro environment own slots _ statements last fits naturals indices values known are
    cases statements with
    | cons => cases fits
    | nil =>
      obtain rfl := of_decide_eq_true fits
      obtain ⟨value, here, is⟩ := place.found are
      rw [evalStatements_nil, here]
      exact .inl ⟨value, rfl, is⟩
  | compute value rest rest_gives =>
    intro environment own slots filled statements last fits naturals indices values known are
    cases statements with
    | nil => cases fits
    | cons statement others =>
      cases statement with
      | compute type written =>
        obtain ⟨here, more⟩ := Bool.and_eq_true_iff.mp fits
        rw [evalStatements_cons, evalStatement_compute]
        refine Unsized.gives.bind (gives_orEnd
          (value.right agree environment naturals indices are written here)) fun found is => ?_
        exact rest_gives environment own slots filled others last more naturals indices _ _
          ⟨_, _, rfl, is, are⟩
      | _ => cases fits
  | call callee sizes arguments rest callee_gives rest_gives =>
    intro environment own slots filled statements last fits naturals indices values known are
    cases statements with
    | nil => cases fits
    | cons statement others =>
      cases statement with
      | call type slot given positions =>
        obtain ⟨both, more⟩ := Bool.and_eq_true_iff.mp fits
        obtain ⟨here, same⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨rfl, rfl⟩ := of_decide_eq_true same
        rw [evalStatements_cons, evalStatement_call]
        refine Unsized.gives.bind (p := fun value => _) ?_ fun found is =>
          rest_gives environment own slots filled others last more naturals indices _ _
            ⟨_, _, rfl, is, are⟩
        split at here
        · rename_i body place inner called
          obtain ⟨found, taken, are⟩ := arguments.found are
          exact call_holds filled called taken (.inr rfl) fun environment filled =>
            callee_gives environment [] inner filled body place here _ [] _ _ (onto_are _ are rfl)
        · cases here
      | _ => cases fits
  | loop bound initial over body rest body_gives rest_gives =>
    intro environment own slots filled statements last fits naturals indices values known are
    cases statements with
    | nil => cases fits
    | cons statement others =>
      cases statement with
      | loop type rounds carried start read item inner =>
        obtain ⟨statements, place⟩ := inner
        obtain ⟨both, more⟩ := Bool.and_eq_true_iff.mp fits
        obtain ⟨same, here⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true same
        obtain ⟨first, begins, is⟩ := initial.found are
        obtain ⟨found, taken, each⟩ := over.found are
        rw [evalStatements_cons, evalStatement_loop]
        refine Unsized.gives.bind (gives_loop begins taken _ _ _ is ?_) fun found is =>
          rest_gives environment own slots filled others last more naturals indices _ _
            ⟨_, _, rfl, is, are⟩
        intro done items held same isGood
        rw [evalBody_mk]
        exact body_gives environment own slots filled statements place here naturals _ _ _
          ⟨_, _, rfl, isGood, each done items same⟩
      | _ => cases fits

/-- Where typed code is a definition in hand, the definition gives the value of the function, or
ends with a fault. -/
theorem Function.gives (agree : Interprets I table functions) {function : Function table}
    {program : Resolved} (is : function.is program = true) (given : List Nat)
    {values : List (Val I.carrier)} {known : Shape.Values I.carrier function.parameters}
    (are : Shape.AllAre function.parameters values known) :
    Gives (function.result.Is · (function.value functions I.equal given known))
      (meaning I program given values) := by
  have same := (Bool.and_eq_true_iff.mp is).2
  split at same
  · rename_i statements last slots of_program
    exact meaning_holds of_program (.inr rfl) fun environment filled =>
      function.body.gives agree environment [] slots filled statements last same given [] _ _
        (onto_are _ are rfl)
  · cases same

end

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {table : List Primitive}
  {functions : Primitive.Values I.carrier table}

/-- **The code means the function.** Where typed code is a definition in hand that the check
passes, the meaning of the definition at typed arguments is one value: the function of the typed
code at what it reads of the arguments (`Shape.Written`), written at the type of the result. The
sizes in the types are as an author writes them, and `missing` gives the values past the end of a
typed sequence, which no value in the result depends on. The check is asked at a vocabulary that the
interpretation's holds. -/
theorem Function.meaning_eq {part : Vocabulary} (holds : vocabulary.holds part = true)
    (agree : Interprets I table functions) {function : Function table} {program : Resolved}
    (is : function.is program = true) {statement : Bool}
    (checked : program.checked part statement = true) (given : List Nat)
    (counted : given.length = program.signature.naturals)
    (arguments : ElAll I.carrier (Ty.tidyAll given [] [] program.signature.parameters))
    {missing : (key : Key) → I.carrier key} {known : Shape.Values I.carrier function.parameters}
    (written : Shape.Written missing function.parameters
      (Ty.tidyAll given [] [] program.signature.parameters) arguments known) :
    meaning I program given (encodeAll I.carrier _ arguments) =
      pure (function.result.write (program.signature.result.tidy given [] [])
        (function.value functions I.equal given known)) := by
  have types := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp is).1
  revert arguments
  rw [Ty.tidyAll_eq, Ty.tidy_eq]
  intro arguments written
  have safe := meaning_safe I statement program (program.checked_of_holds holds checked) given
    (encodeAll I.carrier _ arguments) counted
    (by rw [groundAll, ← Ty.evalAll_eq_map]; exact readsAll_encodeAll I _ arguments)
  rcases Function.gives agree is given
    (written.are (Shape.atAll_eval given [] _ _ types.1 [])) with ⟨value, same, right⟩ | fault
  · rw [same] at safe ⊢
    have reads : Reads I (program.signature.result.eval given [] []) value := safe
    obtain ⟨typed, _, rfl⟩ := written_of_reads I _ _ reads
    exact congrArg pure
      (Shape.encode_eq_write _ _ (Shape.at_eval given [] _ _ types.2 []) typed _ right)
  · rw [fault] at safe
    exact absurd rfl (show Ending.fault ≠ .fault from safe)

end

end Demonstrandum.Unsized
