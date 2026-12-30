module

import Demonstrandum.Semantics.Checked.Expression
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Checked.Strict
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Checked.SafeLaws
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Types.Size
public import Demonstrandum.Semantics.Checked.HandleValues
public import Demonstrandum.Semantics.Checked.Iteration
public import Demonstrandum.Semantics.Checked.Safe

/-!
# A checked body, and a checked definition

The check of a body goes through its statements as the interpreter does. So the law of a
body is one induction over the code, with the check's four functions as its four statements:
a statement, a body, statements in order and the arms of a branch. A statement is safe
within what the check allowed there, which grows under a package by what the package
provides, and gives a value that reads at the statement's type; the values in scope read at
the types in scope, and each statement adds one of each.

A statement that holds a body (a branch, a loop, a search, a body under a package) is proved
safe here from what its check says and from the law of the bodies that it holds, which the
induction gives. What a branch, a loop and a search keep is proved once for a rule of processes
(`ProcessRule`), with a predicate of permitted names beside the types, and safety is one of its
cases. The law of a definition is the law of its body at its parameters.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp Provenance

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-! ## What a check that passed says -/

/-- Two steps of a check, or of a computation that may end, that give a value: the first gave
one, at which the second gave the value. -/
theorem ok_of_bind {ε α β : Type} {first : Except ε α} {rest : α → Except ε β} {value : β}
    (passed : first >>= rest = .ok value) :
    ∃ middle, first = .ok middle ∧ rest middle = .ok value := by
  cases first with
  | error refusal => cases passed
  | ok middle => exact ⟨middle, rfl, passed⟩

/-! ## The keys that a body under a package may use -/

/-- A key that an interface with more keys leaves unbound is one that the interface leaves
unbound or one of those keys. -/
theorem mem_at_keys_append {allowed : Interface} {more : List OperationKey}
    {bindings : List (List OperationKey)} {key : OperationKey}
    (member : key ∈ (Interface.mk (allowed.keys ++ more) allowed.parameters |>.at bindings).keys) :
    key ∈ (allowed.at bindings).keys ∨ key ∈ more := by
  simp only [Interface.at, List.mem_eraseDups, List.mem_append] at member ⊢
  rcases member with (inKeys | inMore) | bound
  · exact Or.inl (Or.inl inKeys)
  · exact Or.inr inMore
  · exact Or.inl (Or.inr bound)

/-- A key that a body under a package may use is one that is allowed around the package or one that
the package provides, whatever the package holds. -/
theorem mem_at_keys_under {place : Place} {signature : PackageSignature}
    {allowed : Interface} {bindings : List (List OperationKey)} {key : OperationKey}
    (member : key ∈ ((place.under signature allowed).at bindings).keys) :
    key ∈ (allowed.at bindings).keys ∨ key ∈ signature.provides := by
  refine mem_at_keys_append ?_
  unfold Place.under at member
  split at member
  · exact member
  · simp only [Interface.at, List.mem_eraseDups, List.mem_append, List.mem_flatten,
      List.mem_map, List.mem_filter] at member ⊢
    rcases member with (inKeys | provided) | ⟨read, ⟨use, inUses, same⟩, here⟩
    · exact Or.inl (Or.inl inKeys.1)
    · exact Or.inl (Or.inr provided)
    · exact Or.inr ⟨read, ⟨use, inUses.1, same⟩, here⟩

/-! ## The values in scope of a round

A loop and a search add two public naturals, the rounds done and the rounds after the round,
and the types of the values around them are lifted two outward. Read at the round, each lifted
type is the type that it was read at outside. The carried state is given at one more left
than there are rounds after the round, and the items at the round of the sequences that the
rounds read are at the types that the sequences give them at the round. -/

/-- The values in scope of a round read at the carried state's type, the items' types and the
lifted types in scope, at the rounds done and the rounds after: where the carried value reads
at the state with one more left than there are rounds after, the items read at their types
there, and the values read at the types outside. -/
theorem readsAll_round (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier)) (state : Ty)
    (items : List Ty) (done after : Nat) (carried : Val I.carrier)
    (found : List (Val I.carrier))
    (good : Reads I (state.eval naturals families (done :: (after + 1) :: indices)) carried)
    (itemsRead : ReadsAll I (groundAll naturals families (done :: after :: indices) items) found)
    (typed : ReadsAll I (groundAll naturals families indices context) values) :
    ReadsAll I (groundAll naturals families (done :: after :: indices)
      (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)))
      (carried :: found.reverse ++ values) := by
  have lifted : ∀ type : Ty,
      (type.lift 2 0).eval naturals families (done :: after :: indices) =
        type.eval naturals families indices :=
    fun type => Ty.eval_lift naturals families 2 [done, after] indices rfl type 0 [] rfl
  simp only [groundAll, List.map_append, List.map_cons]
  refine readsAll_append I ((readsAll_cons I).mpr ⟨?_, ?_⟩) ?_
  · rw [Ty.eval_atCarried]
    exact good
  · simpa only [groundAll, List.map_reverse] using itemsRead.reverse I
  · simpa only [List.map_map, Function.comp_def, lifted] using typed

/-- The items at a position of a sequence and of other values that have items there are the
sequence's item there and the others' items. -/
private theorem itemsAt_cons {carrier : Key → Type} (items : Array (Val carrier))
    (others found : List (Val carrier)) (position : Nat) (below : position < items.size)
    (foundAt : itemsAt others position = some found) :
    itemsAt (.sequence items :: others) position = some (items[position] :: found) := by
  unfold itemsAt at foundAt ⊢
  rw [List.mapM_cons, foundAt]
  simp [Array.getElem?_eq_getElem below]

/-- The sequences that the rounds of a loop or a search read, where the check found each a
sequence of as many items as the bound: they are in scope, and at each round below the bound
their items at the round are there and read at the items' types at the round. -/
theorem itemsOver_reads (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier)) (bound : Size)
    (typed : ReadsAll I (groundAll naturals families indices context) values) :
    (over : List Nat) → (items : List Ty) → itemsOver context bound over = some items →
    ∃ read, valuesAt values over = some read ∧
      ∀ round, round < bound.eval naturals indices →
        ∃ found, itemsAt read round = some found ∧
          ReadsAll I (groundAll naturals families
            (round :: (bound.eval naturals indices - round - 1) :: indices) items) found
  | [], items, overIs => by
    simp only [itemsOver, Option.some.injEq] at overIs
    subst overIs
    exact ⟨[], rfl, fun _ _ => ⟨[], rfl, readsAll_nil I⟩⟩
  | position :: rest, items, overIs => by
    simp only [itemsOver] at overIs
    split at overIs
    · rename_i item length others typeAt restIs
      split at overIs
      · rename_i same
        simp only [Option.some.injEq] at overIs
        subst overIs same
        obtain ⟨sequence, sequenceAt, sequenceReads⟩ := typed.at I position
          ((Ty.sequence item length).eval naturals families indices)
          (by simp [groundAll, typeAt])
        obtain ⟨read, readAt, roundsRead⟩ :=
          itemsOver_reads naturals families indices context values length typed rest others
            restIs
        simp only [Ty.eval] at sequenceReads
        obtain ⟨array, rfl, size, arrayReads⟩ := (reads_sequence I).mp sequenceReads
        refine ⟨.sequence array :: read, by simp [valuesAt, sequenceAt, readAt],
          fun round below => ?_⟩
        obtain ⟨found, foundAt, foundReads⟩ := roundsRead round below
        refine ⟨array[round]'(size ▸ below) :: found, ?_, ?_⟩
        · exact itemsAt_cons array read found round (size ▸ below) foundAt
        · exact (readsAll_cons I).mpr ⟨arrayReads ⟨round, below⟩, foundReads⟩
      · cases overIs
    · cases overIs

/-! ## A statement that holds a body -/

/-- A checked loop, where its body gives by a rule of processes a value of its type that holds
permitted names only, at what each round has in scope, gives by the rule the pair of the last state
and the items, which hold permitted names only. -/
theorem loop_holds (rule : ProcessRule I) {P : OracleLabel → Nat → Prop}
    (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (bound : Size) (state : Ty) (initial : Nat) (over : List Nat) (item : Ty)
    (body : Body)
    (checked : place.checkStatement allowed indices.length context
      (.loop type bound state initial over item body) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (known : Knows P values)
    (round : ∀ (items : List Ty), itemsOver context bound over = some items →
      ∀ (done after : Nat) (carried : Val I.carrier) (itemValues : List (Val I.carrier))
        (found : Ty),
      place.checkBody allowed (done :: after :: indices).length
        (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)) body = .ok found →
      ReadsAll I (groundAll naturals environment.families (done :: after :: indices)
        (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)))
        (carried :: itemValues.reverse ++ values) →
      Knows P (carried :: itemValues.reverse ++ values) →
      rule.holds (fun value => Reads I (found.eval naturals environment.families
        (done :: after :: indices)) value ∧ Known P value)
        (evalBody I environment naturals body (done :: after :: indices)
          (carried :: itemValues.reverse ++ values))) :
    rule.holds
      (fun value => Reads I (type.eval naturals environment.families indices) value ∧ Known P value)
      (evalStatement I environment naturals (.loop type bound state initial over item body)
        indices values) := by
  simp only [Place.checkStatement] at checked
  obtain ⟨⟨⟩, rules, checked⟩ := ok_of_bind checked
  split at checked
  · cases checked
  rename_i items overIs
  obtain ⟨found, bodyChecked, roundRule⟩ := ok_of_bind checked
  have rules := holds_of_firstRefused _ rules
  have roundRule := holds_of_firstRefused _ roundRule
  simp at rules roundRule
  obtain ⟨boundWritten, -, -, initialRule, typeRule⟩ := rules
  subst roundRule typeRule
  obtain ⟨start, startAt, startReads⟩ := typed.at I initial
    ((state.atRound (.literal 0) bound).eval naturals environment.families indices)
    (by simp [groundAll, initialRule])
  have startKnown := known.part startAt
  rw [Ty.eval_atRound, Size.eval_literal] at startReads
  have counted := sized_of_wellScoped naturals indices bound
    (by rw [fits.naturals]; exact Place.wellScoped_of_sizes boundWritten)
  obtain ⟨read, readAt, roundsRead⟩ := itemsOver_reads I naturals environment.families indices
    context values bound typed over items overIs
  have readKnown := known.atPositions readAt
  rw [evalStatement_loop]
  simp only [loopMeaning, loopRounds, startAt, counted, readAt, inScope, bind, Except.bind, pure,
    Except.pure]
  simp only [Ty.eval, Ty.evalAll, Ty.eval_atRound, Size.eval_literal]
  generalize bound.eval naturals indices = count at roundsRead startReads ⊢
  refine rule.map (p := fun result =>
      (Reads I (state.eval naturals environment.families (count :: (count - count) :: indices))
        result.1 ∧ Known P result.1) ∧
      ∀ position : Fin count, Reads I (item.eval naturals environment.families
        (position.val :: (count - position.val - 1) :: indices)) (result.2 position) ∧
          Known P (result.2 position)) ?_ ?_
  · refine rule.rounds_hold count _
      (fun done carried => Reads I
        (state.eval naturals environment.families (done :: (count - done) :: indices)) carried ∧
          Known P carried)
      (fun done produced => Reads I (item.eval naturals environment.families
        (done.val :: (count - done.val - 1) :: indices)) produced ∧ Known P produced)
      ?_ start ⟨by simpa using startReads, startKnown⟩
    intro done carried good
    obtain ⟨found, foundAt, foundReads⟩ := roundsRead done.val done.isLt
    have below := done.isLt
    simp only [foundAt]
    refine rule.bind (round items overIs done.val (count - done.val - 1) carried found _
      bodyChecked (readsAll_round I naturals environment.families indices context values state
        items done.val (count - done.val - 1) carried found
        (by rw [show count - done.val - 1 + 1 = count - done.val by omega]; exact good.1)
        foundReads typed)
      ⟨good.2, (readKnown.items foundAt).mirror.both known⟩) ?_
    rintro value ⟨reads, held⟩
    simp only [Ty.eval, Ty.evalAll, Ty.eval_atNext] at reads
    obtain ⟨parts, rfl, partsRead⟩ := (reads_tuple I).mp reads
    have partsCount := partsRead.length_eq I
    rcases parts with _ | ⟨next, _ | ⟨produced, _ | ⟨_, _⟩⟩⟩ <;> simp at partsCount
    obtain ⟨nextReads, rest⟩ := (readsAll_cons I).mp partsRead
    obtain ⟨producedReads, -⟩ := (readsAll_cons I).mp rest
    refine rule.pure ⟨⟨?_, held.1⟩, producedReads, held.2.1⟩
    rwa [show count - done.val - 1 = count - (done.val + 1) by omega] at nextReads
  · rintro ⟨last, produced⟩ ⟨⟨lastReads, lastKnown⟩, producedGood⟩
    rw [Nat.sub_self] at lastReads
    refine ⟨?_, lastKnown, knownOfFn.mpr fun position => (producedGood position).2, trivial⟩
    refine (reads_tuple I).mpr ⟨_, rfl, (readsAll_cons I).mpr ⟨lastReads,
      (readsAll_cons I).mpr ⟨(reads_sequence I).mpr ⟨_, rfl, Array.size_ofFn,
        fun position => ?_⟩, readsAll_nil I⟩⟩⟩
    simpa [Array.getElem_ofFn] using (producedGood position).1

/-- A checked loop, where its body is safe at what each round has in scope, is safe and gives
the pair of the last state and the items. -/
theorem loop_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (bound : Size) (state : Ty) (initial : Nat) (over : List Nat) (item : Ty)
    (body : Body)
    (checked : place.checkStatement allowed indices.length context
      (.loop type bound state initial over item body) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (round : ∀ (items : List Ty), itemsOver context bound over = some items →
      ∀ (done after : Nat) (carried : Val I.carrier) (itemValues : List (Val I.carrier))
        (found : Ty),
      place.checkBody allowed (done :: after :: indices).length
        (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)) body = .ok found →
      ReadsAll I (groundAll naturals environment.families (done :: after :: indices)
        (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)))
        (carried :: itemValues.reverse ++ values) →
      Safe I (keyed I (allowed.at bindings).keys)
        (Reads I (found.eval naturals environment.families (done :: after :: indices)))
        (evalBody I environment naturals body (done :: after :: indices)
          (carried :: itemValues.reverse ++ values))) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.loop type bound state initial over item body)
        indices values) :=
  safe_mono I (loop_holds I (safetyRule I _) (P := fun _ _ => True) place bindings environment
    naturals fits allowed indices context values type bound state initial over item body checked
        typed
    (knows_all (fun _ _ => trivial) _) fun items over done after carried itemValues found held reads
        _ =>
      safe_mono I (round items over done after carried itemValues found held reads)
        (fun _ allowed => allowed) fun value reads => ⟨reads, known_all (fun _ _ => trivial) value⟩)
    (fun _ allowed => allowed) fun _ good => good.1

/-- A checked search, where its body gives by a rule of processes a value of its type that holds
permitted names only, at what each round has in scope, gives by the rule the last state or the
result, which holds permitted names only. -/
theorem search_holds (rule : ProcessRule I) {P : OracleLabel → Nat → Prop}
    (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (bound : Size) (state : Ty) (initial : Nat) (over : List Nat) (result : Ty)
    (body : Body)
    (checked : place.checkStatement allowed indices.length context
      (.search type bound state initial over result body) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (known : Knows P values)
    (round : ∀ (items : List Ty), itemsOver context bound over = some items →
      ∀ (done after : Nat) (carried : Val I.carrier) (itemValues : List (Val I.carrier))
        (found : Ty),
      place.checkBody allowed (done :: after :: indices).length
        (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)) body = .ok found →
      ReadsAll I (groundAll naturals environment.families (done :: after :: indices)
        (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)))
        (carried :: itemValues.reverse ++ values) →
      Knows P (carried :: itemValues.reverse ++ values) →
      rule.holds (fun value => Reads I (found.eval naturals environment.families
        (done :: after :: indices)) value ∧ Known P value)
        (evalBody I environment naturals body (done :: after :: indices)
          (carried :: itemValues.reverse ++ values))) :
    rule.holds
      (fun value => Reads I (type.eval naturals environment.families indices) value ∧ Known P value)
      (evalStatement I environment naturals (.search type bound state initial over result body)
        indices values) := by
  simp only [Place.checkStatement] at checked
  obtain ⟨⟨⟩, rules, checked⟩ := ok_of_bind checked
  split at checked
  · cases checked
  rename_i items overIs
  obtain ⟨found, bodyChecked, roundRule⟩ := ok_of_bind checked
  have rules := holds_of_firstRefused _ rules
  have roundRule := holds_of_firstRefused _ roundRule
  simp at rules roundRule
  obtain ⟨boundWritten, -, -, initialRule, typeRule⟩ := rules
  subst roundRule typeRule
  obtain ⟨start, startAt, startReads⟩ := typed.at I initial
    ((state.atRound (.literal 0) bound).eval naturals environment.families indices)
    (by simp [groundAll, initialRule])
  have startKnown := known.part startAt
  rw [Ty.eval_atRound, Size.eval_literal] at startReads
  have counted := sized_of_wellScoped naturals indices bound
    (by rw [fits.naturals]; exact Place.wellScoped_of_sizes boundWritten)
  obtain ⟨read, readAt, roundsRead⟩ := itemsOver_reads I naturals environment.families indices
    context values bound typed over items overIs
  have readKnown := known.atPositions readAt
  rw [evalStatement_search]
  simp only [searchMeaning, searchRounds, startAt, counted, readAt, inScope, bind, Except.bind,
    pure, Except.pure]
  simp only [Ty.eval, Ty.evalAll, Ty.eval_atRound, Size.eval_literal]
  generalize bound.eval naturals indices = count at roundsRead startReads ⊢
  refine rule.map (p := Sum.elim
      (fun last => Reads I (state.eval naturals environment.families
        (count :: (count - count) :: indices)) last ∧ Known P last)
      (fun given => Reads I (result.eval naturals environment.families indices) given ∧
        Known P given)) ?_ ?_
  · refine rule.search_hold count _
      (fun done carried => Reads I
        (state.eval naturals environment.families (done :: (count - done) :: indices)) carried ∧
          Known P carried)
      (fun given => Reads I (result.eval naturals environment.families indices) given ∧
        Known P given) ?_ start ⟨by simpa using startReads, startKnown⟩
    intro done carried below good
    obtain ⟨found, foundAt, foundReads⟩ := roundsRead done below
    simp only [foundAt]
    refine rule.bind (round items overIs done (count - done - 1) carried found _ bodyChecked
      (readsAll_round I naturals environment.families indices context values state items
        done (count - done - 1) carried found
        (by rw [show count - done - 1 + 1 = count - done by omega]; exact good.1)
        foundReads typed)
      ⟨good.2, (readKnown.items foundAt).mirror.both known⟩) ?_
    rintro value ⟨reads, held⟩
    have lifted : (result.lift 2 0).eval naturals environment.families
        (done :: (count - done - 1) :: indices) =
          result.eval naturals environment.families indices :=
      Ty.eval_lift naturals environment.families 2 [done, count - done - 1] indices rfl result 0
        [] rfl
    simp only [Ty.eval, Ty.evalAll, Ty.eval_atNext, lifted] at reads
    obtain ⟨position, payload, caseType, rfl, caseAt, payloadReads⟩ :=
      (reads_variant I).mp reads
    rcases position with _ | _ | position <;> simp at caseAt
    · subst caseAt
      refine rule.pure ?_
      refine ⟨?_, held⟩
      rwa [show count - done - 1 = count - (done + 1) by omega] at payloadReads
    · subst caseAt
      exact rule.pure ⟨payloadReads, held⟩
  · rintro (last | given) good
    · rw [Sum.elim_inl, Nat.sub_self] at good
      exact ⟨(reads_variant I).mpr ⟨0, last, _, rfl, rfl, good.1⟩, good.2⟩
    · exact ⟨(reads_variant I).mpr ⟨1, given, _, rfl, rfl, good.1⟩, good.2⟩

/-- A checked search, where its body is safe at what each round has in scope, is safe and
gives the last state or the result. -/
theorem search_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (bound : Size) (state : Ty) (initial : Nat) (over : List Nat) (result : Ty)
    (body : Body)
    (checked : place.checkStatement allowed indices.length context
      (.search type bound state initial over result body) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (round : ∀ (items : List Ty), itemsOver context bound over = some items →
      ∀ (done after : Nat) (carried : Val I.carrier) (itemValues : List (Val I.carrier))
        (found : Ty),
      place.checkBody allowed (done :: after :: indices).length
        (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)) body = .ok found →
      ReadsAll I (groundAll naturals environment.families (done :: after :: indices)
        (state.atCarried :: items.reverse ++ context.map (·.lift 2 0)))
        (carried :: itemValues.reverse ++ values) →
      Safe I (keyed I (allowed.at bindings).keys)
        (Reads I (found.eval naturals environment.families (done :: after :: indices)))
        (evalBody I environment naturals body (done :: after :: indices)
          (carried :: itemValues.reverse ++ values))) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.search type bound state initial over result body)
        indices values) :=
  safe_mono I (search_holds I (safetyRule I _) (P := fun _ _ => True) place bindings environment
    naturals fits allowed indices context values type bound state initial over result body checked
        typed
    (knows_all (fun _ _ => trivial) _) fun items over done after carried itemValues found held reads
        _ =>
      safe_mono I (round items over done after carried itemValues found held reads)
        (fun _ allowed => allowed) fun value reads => ⟨reads, known_all (fun _ _ => trivial) value⟩)
    (fun _ allowed => allowed) fun _ good => good.1

/-- A checked branch, where each arm gives by a rule of processes a value of the branch's type that
holds permitted names only, with the payload of its case in scope, does so. -/
theorem branch_holds (rule : ProcessRule I) {P : OracleLabel → Nat → Prop} (place : Place)
    (environment : Environment I) (naturals : List Nat) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (form : BranchForm) (subject : Nat) (arms : List Body)
    (checked : place.checkStatement allowed indices.length context
      (.branch type form subject arms) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (known : Knows P values)
    (arm : ∀ (payloads : List (Option Ty)) (position : Nat) (payload : Option Ty),
      place.checkArms allowed indices.length context type arms payloads = .ok () →
      payloads[position]? = some payload →
      ∀ values : List (Val I.carrier),
        ReadsAll I (groundAll naturals environment.families indices (payload.toList ++ context))
          values → Knows P values →
        rule.holds (fun value =>
            Reads I (type.eval naturals environment.families indices) value ∧ Known P value)
          (evalArm I environment naturals arms position indices values)) :
    rule.holds (fun value =>
        Reads I (type.eval naturals environment.families indices) value ∧ Known P value)
      (evalStatement I environment naturals (.branch type form subject arms) indices values) := by
  simp only [Place.checkStatement] at checked
  split at checked
  · cases checked
  next payloads formed =>
    obtain ⟨subjectType, subjectAt, formed⟩ := Option.bind_eq_some_iff.mp formed
    obtain ⟨subjectValue, valueAt, valueReads⟩ := typed.at I subject
      (subjectType.eval naturals environment.families indices) (by simp [groundAll, subjectAt])
    rw [evalStatement_branch]
    simp only [branchMeaning, valueAt]
    cases form <;> cases subjectType <;> simp only [BranchForm.payloads, reduceCtorEq] at formed
      <;> split_ifs at formed with holds <;> cases formed <;> simp only [Ty.eval] at valueReads
    · obtain ⟨bit, rfl⟩ := (reads_bool I).mp valueReads
      cases bit
      · exact arm _ 0 none checked rfl values typed known
      · exact arm _ 1 none checked rfl values typed known
    · obtain ⟨number, rfl⟩ := (reads_nat I).mp valueReads
      exact arm _ (min number (arms.length - 1)) none checked
        (by simp only [List.getElem?_replicate]; split_ifs <;> first | rfl | omega) values typed
            known
    · obtain ⟨number, rfl, -⟩ := (reads_bounded I).mp valueReads
      exact arm _ (min number (arms.length - 1)) none checked
        (by simp only [List.getElem?_replicate]; split_ifs <;> first | rfl | omega) values typed
            known
    · obtain ⟨position, payload, caseType, rfl, caseAt, payloadReads⟩ :=
        (reads_variant I).mp valueReads
      rw [Ty.evalAll_eq_map, List.getElem?_map, Option.map_eq_some_iff] at caseAt
      obtain ⟨case, caseAt, rfl⟩ := caseAt
      have held : Known P (.inject position payload) := known.part valueAt
      exact arm _ position (some case) checked (by simp [caseAt]) (payload :: values)
        ((readsAll_cons I).mpr ⟨payloadReads, typed⟩) ⟨held, known⟩

/-- A checked branch, where each arm is safe with the payload of its case in scope, is safe. -/
theorem branch_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (form : BranchForm) (subject : Nat) (arms : List Body)
    (checked : place.checkStatement allowed indices.length context
      (.branch type form subject arms) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (arm : ∀ (payloads : List (Option Ty)) (position : Nat) (payload : Option Ty),
      place.checkArms allowed indices.length context type arms payloads = .ok () →
      payloads[position]? = some payload →
      ∀ values : List (Val I.carrier),
        ReadsAll I (groundAll naturals environment.families indices (payload.toList ++ context))
          values →
        Safe I (keyed I (allowed.at bindings).keys)
          (Reads I (type.eval naturals environment.families indices))
          (evalArm I environment naturals arms position indices values)) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.branch type form subject arms) indices values) :=
  safe_mono I (branch_holds I (safetyRule I _) (P := fun _ _ => True) place environment naturals
    allowed indices context values type form subject arms checked typed
    (knows_all (fun _ _ => trivial) _) fun payloads position payload held present values reads _ =>
      safe_mono I (arm payloads position payload held present values reads)
        (fun _ allowed => allowed) fun value reads => ⟨reads, known_all (fun _ _ => trivial) value⟩)
    (fun _ allowed => allowed) fun _ good => good.1

/-- A checked body under a package, at values that read at the types in scope: the package is one of
the place, installed at values that read at its parameters, and the run starts from a state that
reads at its state and an empty table; the body passes its check within what the check allows it
there, and the statement gives the pair of the body's result and the last state. -/
theorem run_at (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (body : Body) (package : Nat) (sizes : List Size) (arguments : List Nat)
    (state : Nat)
    (checked : place.checkStatement allowed indices.length context
      (.run type body package sizes arguments state) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    ∃ (signature : PackageSignature) (install : PackageMeaning I) (found : List (Val I.carrier))
      (start : Val I.carrier) (result : Ty),
      place.packages[package]? = some signature ∧ environment.packages[package]? = some install ∧
      signature.uses.inside allowed = true ∧
      (sizes.map (·.eval naturals indices)).length = signature.naturals ∧
      valuesAt values arguments = some found ∧
      ReadsAll I (groundAll (sizes.map (·.eval naturals indices)) environment.families []
        signature.parameters) found ∧
      values[state]? = some start ∧
      Reads I (signature.state.eval (sizes.map (·.eval naturals indices))
        environment.families []) start ∧
      place.checkBody (place.under signature allowed) indices.length context body = .ok result ∧
      place.keepsHandles signature.holds context result = true ∧
      place.holdsAlone signature.holds body = true ∧
      type.eval naturals environment.families indices =
        .tuple [result.eval naturals environment.families indices,
          signature.state.eval (sizes.map (·.eval naturals indices)) environment.families []] ∧
      evalStatement I environment naturals (.run type body package sizes arguments state)
          indices values =
        match install (sizes.map (·.eval naturals indices)) found with
        | .error which => exit which
        | .ok handler => (fun result => Val.tuple [result.1, result.2.1]) <$>
            (simulateQ (underPackage I handler)
              (evalBody I environment naturals body indices values)).run (start, []) := by
  simp only [Place.checkStatement] at checked
  split at checked
  · cases checked
  next signature signatureAt =>
    obtain ⟨⟨⟩, rules, checked⟩ := ok_of_bind checked
    obtain ⟨result, bodyChecked, typeRule⟩ := ok_of_bind checked
    have rules := holds_of_firstRefused _ rules
    have typeRule := holds_of_firstRefused _ typeRule
    simp [Place.naturalRules] at rules typeRule
    obtain ⟨typeRule, keeps, alone⟩ := typeRule
    obtain ⟨count, sizesWritten, argumentsRule, stateRule, usesInside⟩ := rules
    subst typeRule
    obtain ⟨install, installAt, -⟩ := forall₂_getElem? fits.packages signatureAt
    have written := fits.packagesScoped signature (List.mem_of_getElem? signatureAt)
    simp only [List.all_cons, Bool.and_eq_true] at written
    obtain ⟨found, foundAt, foundReads⟩ := typed.valuesAt I arguments _ argumentsRule
    obtain ⟨start, startAt, startReads⟩ := typed.at I state
      ((Ty.instantiate sizes [] signature.state).eval naturals environment.families indices)
      (by simp [groundAll, stateRule])
    rw [eval_instantiate_naturals _ sizes signature.naturals place.arities written.1] at startReads
    have parametersRead : ReadsAll I (groundAll (sizes.map (·.eval naturals indices))
        environment.families [] signature.parameters) found := by
      have each : ∀ parameter ∈ signature.parameters,
          (Ty.instantiate sizes [] parameter).eval naturals environment.families indices =
            parameter.eval (sizes.map (·.eval naturals indices)) environment.families [] :=
        fun parameter member => eval_instantiate_naturals parameter sizes signature.naturals
          place.arities (List.all_eq_true.mp written.2 parameter member) naturals
          environment.families indices
      simpa only [groundAll, List.map_map, Function.comp_def, List.map_congr_left each]
        using foundReads
    have sizesWritten' : sizes.all (·.wellScoped naturals.length indices.length) = true := by
      rw [fits.naturals]
      exact Place.wellScoped_of_sizesAll (List.all_eq_true.mpr sizesWritten)
    have counted := mapM_sized_of_wellScoped naturals indices sizes sizesWritten'
    refine ⟨signature, install, found, start, result, signatureAt, installAt, usesInside,
      by simp [count], foundAt, parametersRead, startAt, startReads, bodyChecked, keeps, alone, ?_,
          ?_⟩
    · simp only [Ty.eval, Ty.evalAll,
        eval_instantiate_naturals _ sizes signature.naturals place.arities written.1]
    · rw [evalStatement_run]
      simp only [runMeaning, installAt, counted, foundAt, startAt, inScope, bind, Except.bind,
        pure, Except.pure]
      cases install (sizes.map (·.eval naturals indices)) found <;> rfl

/-- A checked body under a package, where the body is safe within what the check allowed and
what the package provides, is safe and gives the pair of the body's result and the package's
last state. -/
theorem run_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) (allowed : Interface)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (body : Body) (package : Nat) (sizes : List Size) (arguments : List Nat)
    (state : Nat)
    (checked : place.checkStatement allowed indices.length context
      (.run type body package sizes arguments state) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values)
    (inner : ∀ (within : Interface) (found : Ty),
      place.checkBody within indices.length context body = .ok found →
      Safe I (keyed I (within.at bindings).keys)
        (Reads I (found.eval naturals environment.families indices))
        (evalBody I environment naturals body indices values)) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.run type body package sizes arguments state)
        indices values) := by
  obtain ⟨signature, install, found, start, result, signatureAt, installAt, usesInside, count, -,
    parametersRead, -, startReads, bodyChecked, -, -, typeIs, meant⟩ := run_at I place bindings
      environment naturals fits allowed indices context values type body package sizes arguments
      state checked typed
  obtain ⟨other, otherAt, installSafe⟩ := forall₂_getElem? fits.packages signatureAt
  cases Option.some.inj (otherAt.symm.trans installAt)
  obtain ⟨noFault, answers⟩ := installSafe _ found count parametersRead
  rw [meant, typeIs]
  cases installed : install (sizes.map (·.eval naturals indices)) found with
  | error which => exact safe_exit I (noFault which installed)
  | ok handler =>
    obtain ⟨goodTable, empty, answers⟩ := answers handler installed
    refine safe_map I (mid := fun outcome =>
        Reads I (result.eval naturals environment.families indices) outcome.1 ∧
        Reads I (signature.state.eval (sizes.map (·.eval naturals indices))
          environment.families []) outcome.2.1 ∧ goodTable outcome.2.2) ?_ ?_
    · refine safe_underPackage I (answers.mono I (fun _ held => ?_)
        fun _ => Iff.rfl) _ ?_ (start, []) ⟨startReads, empty⟩
      · exact at_keys_of_inside usesInside held
      · exact safe_mono I (inner _ result bodyChecked)
          (fun _ held => mem_at_keys_under held) fun _ reads => reads
    · rintro ⟨first, last, table⟩ ⟨firstReads, lastReads, -⟩
      exact (reads_tuple I).mpr ⟨_, rfl, (readsAll_cons I).mpr ⟨firstReads,
        (readsAll_cons I).mpr ⟨lastReads, readsAll_nil I⟩⟩⟩

/-! ## The induction over the code -/

mutual

/-- A checked statement, at values that read at the types in scope: it is safe within what the
check allowed, and gives a value that reads at its type. -/
theorem checkStatement_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) :
    (statement : Statement) → (allowed : Interface) → (indices : List Nat) → (context : List Ty) →
    (values : List (Val I.carrier)) →
    place.checkStatement allowed indices.length context statement = .ok () →
    ReadsAll I (groundAll naturals environment.families indices context) values →
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (statement.type.eval naturals environment.families indices))
      (evalStatement I environment naturals statement indices values)
  | .compute type value, _, indices, context, values, checked, typed => by
    rw [evalStatement_compute]
    have reads := checkExpression_safe I place bindings environment naturals fits indices context
      values type value checked typed
    exact safe_orEnd I reads.1 reads.2
  | .call type slot sizes arguments, allowed, indices, context, values, checked, typed =>
    call_safe I place bindings environment naturals fits allowed indices context values type slot
      sizes arguments checked typed
  | .op type key statics arguments, allowed, indices, context, values, checked, typed =>
    operation_safe I place bindings environment naturals fits allowed indices context values type
      key statics arguments checked typed
  | .exit which, _, _, _, _, _, _ => by
    rw [evalStatement_exit]
    exact safe_exit I (by cases which <;> simp [Ending.ofExit])
  | .branch type form subject arms, allowed, indices, context, values, checked, typed =>
    branch_safe I place bindings environment naturals allowed indices context values type form
      subject arms checked typed fun payloads position payload held =>
        checkArms_safe place bindings environment naturals fits arms allowed indices context type
          payloads position payload held
  | .loop type bound state initial over item body, allowed, indices, context, values, checked,
      typed =>
    loop_safe I place bindings environment naturals fits allowed indices context values type bound
      state initial over item body checked typed
      fun items _ done after carried itemValues found held readsAll =>
        checkBody_safe place bindings environment naturals fits body allowed
          (done :: after :: indices) (state.atCarried :: items.reverse ++ context.map (·.lift 2 0))
          (carried :: itemValues.reverse ++ values) found held readsAll
  | .search type bound state initial over result body, allowed, indices, context, values,
      checked, typed =>
    search_safe I place bindings environment naturals fits allowed indices context values type
      bound state initial over result body checked typed
      fun items _ done after carried itemValues found held readsAll =>
        checkBody_safe place bindings environment naturals fits body allowed
          (done :: after :: indices) (state.atCarried :: items.reverse ++ context.map (·.lift 2 0))
          (carried :: itemValues.reverse ++ values) found held readsAll
  | .run type body package sizes arguments state, allowed, indices, context, values, checked,
      typed =>
    run_safe I place bindings environment naturals fits allowed indices context values type body
      package sizes arguments state checked typed fun within found held =>
        checkBody_safe place bindings environment naturals fits body within indices context values
          found held typed
termination_by structural statement => statement

/-- A checked body, at values that read at the types in scope: it is safe within what the
check allowed, and gives a value that reads at the type of its result. -/
theorem checkBody_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) :
    (body : Body) → (allowed : Interface) → (indices : List Nat) → (context : List Ty) →
    (values : List (Val I.carrier)) → (found : Ty) →
    place.checkBody allowed indices.length context body = .ok found →
    ReadsAll I (groundAll naturals environment.families indices context) values →
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (found.eval naturals environment.families indices))
      (evalBody I environment naturals body indices values)
  | .mk statements result, allowed, indices, context, values, found, checked, typed => by
    rw [evalBody_mk]
    exact checkStatements_safe place bindings environment naturals fits statements result allowed
      indices context values found (by simpa [Place.checkBody] using checked) typed
termination_by structural body => body

/-- Checked statements in order, at values that read at the types in scope: they are safe
within what the check allowed, and give a value that reads at the type of the result. -/
theorem checkStatements_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) :
    (statements : List Statement) → (result : Nat) → (allowed : Interface) → (indices : List Nat) →
    (context : List Ty) → (values : List (Val I.carrier)) → (found : Ty) →
    place.checkStatements allowed indices.length context statements result = .ok found →
    ReadsAll I (groundAll naturals environment.families indices context) values →
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (found.eval naturals environment.families indices))
      (evalStatements I environment naturals statements result indices values)
  | [], result, _, indices, context, values, found, checked, typed => by
    have typeAt : context[result]? = some found := by
      simp only [Place.checkStatements] at checked
      split at checked
      next type typeIs =>
        cases checked
        exact typeIs
      next => cases checked
    obtain ⟨value, valueAt, valueReads⟩ := typed.at I result
      (found.eval naturals environment.families indices) (by simp [groundAll, typeAt])
    rw [evalStatements_nil]
    simp only [valueAt, inScope]
    exact safe_pure I valueReads
  | statement :: rest, result, allowed, indices, context, values, found, checked, typed => by
    have first := fun held =>
      checkStatement_safe place bindings environment naturals fits statement allowed indices context
        values held typed
    have others := fun (value : Val I.carrier) held readsAll =>
      checkStatements_safe place bindings environment naturals fits rest result allowed indices
        (statement.type :: context) (value :: values) found held readsAll
    simp only [Place.checkStatements] at checked
    obtain ⟨⟨⟩, -, checked⟩ := ok_of_bind checked
    obtain ⟨⟨⟩, statementChecked, restChecked⟩ := ok_of_bind checked
    rw [evalStatements_cons]
    exact safe_bind I (first statementChecked) fun value reads =>
      others value restChecked ((readsAll_cons I).mpr ⟨reads, typed⟩)
termination_by structural statements => statements

/-- The checked arms of a branch, each at values that read at the types in scope with the
payload of its case: the arm at a position is safe within what the check allowed, and gives
a value that reads at the type of the branch. -/
theorem checkArms_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals) :
    (arms : List Body) → (allowed : Interface) → (indices : List Nat) → (context : List Ty) →
    (type : Ty) → (payloads : List (Option Ty)) → (position : Nat) → (payload : Option Ty) →
    place.checkArms allowed indices.length context type arms payloads = .ok () →
    payloads[position]? = some payload →
    ∀ values : List (Val I.carrier),
      ReadsAll I (groundAll naturals environment.families indices (payload.toList ++ context))
        values →
      Safe I (keyed I (allowed.at bindings).keys)
        (Reads I (type.eval naturals environment.families indices))
        (evalArm I environment naturals arms position indices values)
  | [], _, _, _, _, payloads, _, _, checked, present, _, _ => by
    cases payloads with
    | nil => simp at present
    | cons _ _ => simp [Place.checkArms] at checked
  | arm :: rest, allowed, indices, context, type, payloads, position, payload, checked, present,
      values, typed => by
    have here := fun found held =>
      checkBody_safe place bindings environment naturals fits arm allowed indices
        (payload.toList ++ context) values found held typed
    have later := fun tail position held present =>
      checkArms_safe place bindings environment naturals fits rest allowed indices context type tail
        position payload held present values typed
    cases payloads with
    | nil => simp [Place.checkArms] at checked
    | cons first others =>
      simp only [Place.checkArms] at checked
      obtain ⟨found, bodyChecked, checked⟩ := ok_of_bind checked
      obtain ⟨⟨⟩, armRule, restChecked⟩ := ok_of_bind checked
      have armRule := holds_of_firstRefused _ armRule
      simp at armRule
      cases position with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at present
        subst present armRule
        rw [evalArm_zero]
        exact here _ bodyChecked
      | succ position =>
        rw [evalArm_succ]
        exact later others position restChecked (by simpa using present)
termination_by structural arms => arms

end

/-- A checked definition, in an environment that fits its place, at values that read at its
parameters: its meaning is safe within its interface at the bindings, and gives a value that
reads at its result. -/
theorem eval_safe (definition : Def) (statement : Bool)
    (checked : definition.check statement = .ok ()) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I (definition.place statement) bindings environment naturals) :
    ∀ values,
      ReadsAll I (groundAll naturals environment.families [] definition.signature.parameters)
        values →
      Safe I (keyed I (definition.signature.interface.at bindings).keys)
        (Reads I (definition.signature.result.eval naturals environment.families []))
        (eval I environment definition naturals values) := by
  intro values typed
  simp only [Def.check] at checked
  obtain ⟨⟨⟩, -, checked⟩ := ok_of_bind checked
  obtain ⟨⟨⟩, -, checked⟩ := ok_of_bind checked
  obtain ⟨result, bodyChecked, resultRule⟩ := ok_of_bind checked
  have resultRule := holds_of_firstRefused _ resultRule
  simp at resultRule
  subst resultRule
  have holds : vocabulary.holds definition.vocabulary = true := fits.holds
  have naturalsCount : naturals.length = definition.signature.naturals := fits.naturals
  have valuesCount : values.length = definition.signature.parameters.length := by
    simpa [groundAll] using typed.length_eq I
  simp only [eval, holds, naturalsCount, valuesCount, beq_self_eq_true, Bool.and_self,
    ↓reduceIte]
  exact checkBody_safe I (definition.place statement) bindings environment naturals fits
    definition.body definition.signature.interface [] definition.signature.parameters.reverse
    values.reverse _ bodyChecked (by simpa [groundAll, List.map_reverse] using typed.reverse I)

end

end Demonstrandum
