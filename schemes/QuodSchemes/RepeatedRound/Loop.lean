module

public import QuodSchemes.RepeatedRound.Protocol
public import Demonstrandum.Theory.Compose.InStep
public import Demonstrandum.Theory.Compose.Iterate
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Frame

/-!
# A round repeated: the loop through its rounds

The protocol's public verifier runs a loop of calls of the round, each at the claim that the
loop carries, and then keeps the last claim; its decision reads the sequence of the rounds'
transcripts, decides each round at the claim carried, and checks that the last claim is true.

This module walks the two at a symbolic count of rounds.

- **The hearing** (`repeated_hearing`): the rounds heard in turn (`roundsHearing`), each a said
  value and a drawn coin, going on at the value that the round's check gives and rejecting where
  it gives none; the transcript is the sequence of the rounds' transcripts (`wireOfRounds`). No
  law of the unit is asked: the run threads the value of the check, whatever it is.
- **The decision** (`repeated_decision`): on the sequence of any transcripts, one a round, the
  decisions of the rounds in turn, each at the output claim of the one before, and then that the
  last is true; the output is the empty tuple.
-/

namespace QuodSchemes.RepeatedRound.Loop

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol

@[expose] public section

variable {I : Interpretation vocabulary}

/-! ## The verifier's view and where it runs -/

/-- The call of the round in the loop, at the top value and the two roles. -/
def calls : Local :=
  .invoke 0 [.parameter 1] [0, 1] 0 [1] [false, true] .bool (.tuple [challenge 1, challenge 1])
    [unit]

/-- The view of the protocol's public verifier: the loop of calls of the round, which carries the
claim, the told check of the last claim, which is the decision's, and the output, the empty
tuple. -/
def verifierView : View := ⟨[unit, .bool], .mk
  [.loop (.parameter 0) [(.bool, 1)] [] (.mk [calls] [1]), .check 0 [] [1],
    .shared (.compute unit (.tuple []))] [0, 0]⟩

theorem repeated_view : repeated.view [1] = .ok verifierView :=
  rfl

/-- Where the protocol's public verifier runs, at the count of rounds and the top value. -/
def place (I : Interpretation vocabulary) (count top : Nat) : LocalPlace I where
  environment := ⟨[], meanings I [] [(.mk holds 0 [] [] [] [], [])], packageMeanings I [] []⟩
  child := fun protocol players =>
    (protocolRuns I [] [(roundLinked, [])])[protocol]?.map (· (groupBelow [1] players))
  naturals := [count, top, 0, 1]
  addresses := 2

/-- The run of the protocol's public verifier is the run of its view at its place. -/
theorem repeated_run (count top : Nat) (claim : Val I.carrier) :
    repeatedLinked.run I [1] ([count, top] ++ List.range 2) [claim, .tuple []] =
      View.run (place I count top) verifierView [claim, .tuple []] := by
  simp only [repeatedLinked, ResolvedDescription.run, repeated_view]
  rw [ite_eq_left (Nat.zero_le _), ite_eq_left (by rfl)]
  rfl

/-! ## One round of the loop -/

/-- The call of the round at a carried claim is the run of the round's verifier. -/
theorem call_round (count top done after : Nat) (carried : Val I.carrier)
    (rest : List (Val I.carrier)) :
    (place I count top).call [done, after] (carried :: .tuple [] :: rest) 0 [.parameter 1]
      [0, 1] [0, 1] = roundRun I top carried := by
  have sizes : List.mapM (sized [count, top, 0, 1] [done, after])
      [Size.parameter 1, Size.parameter (2 + 0), Size.parameter (2 + 1)] =
        (Except.ok [top, 0, 1] : Except Ending (List Nat)) := by
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
    rfl
  simp only [LocalPlace.call, callMeaning, place, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, sizes]
  rfl

/-- One round of the loop, as the loop's meaning takes it: of the rounds done and after and the
carried state, the next state and the round's item. -/
def loopRound (I : Interpretation vocabulary) (count top : Nat) (claim : Val I.carrier)
    (done after : Nat) (state : Val I.carrier) (items : List (Val I.carrier)) :
    Process I (Val I.carrier) :=
  orEnd (partsOf 1 state) >>= fun current =>
    Local.runs (place I count top) [calls] [done, after]
        (current.reverse ++ items.reverse ++ [.tuple [], claim]) >>= fun inner =>
      (fun next => Val.tuple [.tuple next, .tuple inner.2]) <$>
        orEnd (inScope (valuesAt inner.1 [1]))

/-- A round of the loop hears the round at the claim carried, and gives the value of its check
as the next state and the round's transcript as its item. -/
theorem loopRound_hearing {Message : Type} (read : Reader I Message) (count top : Nat)
    (claim : Val I.carrier) (done after : Nat) (carried : Val I.carrier) :
    hearingOfBy I read (loopRound I count top claim done after (.tuple [carried]) []) =
      roundThen top read carried fun next transcript =>
        .done (.tuple [.tuple [next], .tuple [transcript]]) := by
  have first : partsOf 1 (.tuple [carried] : Val I.carrier) = .ok [carried] := rfl
  simp only [loopRound, first, Local.runs, Local.run, calls, orEnd, pure_bind,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, call_round,
    map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]
  rw [hearingOfBy_bind, roundRun_heard, roundThen_bind]
  refine congrArg (roundThen top read carried) (funext fun next => funext fun transcript => ?_)
  have parts : partsOf 3 (.tuple [transcript, next, .tuple [.tuple []]] : Val I.carrier) =
      .ok [transcript, next, .tuple [.tuple []]] := rfl
  have own : partsOf 1 (.tuple [.tuple []] : Val I.carrier) = .ok [.tuple []] := rfl
  have ok : ∀ {α : Type} (value : α), (pure value : Except Ending α) = .ok value :=
    fun _ => rfl
  simp only [Hearing.bind, parts, own, ok, List.length_cons, List.length_nil, Nat.zero_add,
    Bytes.ok_bind, pure_bind, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, valuesAt, inScope, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Function.comp_apply, hearingOfBy_pure]

/-- One round of the loop, as the interpreter's loop takes it. -/
def loopBody (I : Interpretation vocabulary) (count top : Nat) (claim : Val I.carrier)
    (round : Nat) (state : Val I.carrier) : Process I (Val I.carrier × Val I.carrier) :=
  loopRound I count top claim round (count - round - 1) state [] >>= fun
    | .tuple [next, item] => pure (next, item)
    | _ => exit .fault

theorem loopBody_hearing {Message : Type} (read : Reader I Message) (count top : Nat)
    (claim : Val I.carrier) (round : Nat) (carried : Val I.carrier) :
    hearingOfBy I read (loopBody I count top claim round (.tuple [carried])) =
      roundThen top read carried fun next transcript =>
        .done (.tuple [next], .tuple [transcript]) := by
  unfold loopBody
  rw [hearingOfBy_bind, loopRound_hearing, roundThen_bind]
  refine congrArg (roundThen top read carried) (funext fun next => funext fun transcript => ?_)
  simp only [Hearing.bind, hearingOfBy_pure]

/-! ## The rounds heard -/

/-- **The rounds of the protocol, heard at a claim**: each hears a value and draws a coin, and
goes on at the value that its check gives; the last claim and the transcripts of the rounds. -/
def roundsHearing {Message : Type} (top : Nat) (read : Reader I Message) :
    (count : Nat) → Val I.carrier →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I)
        (Val I.carrier × Rounds (Val I.carrier) count)
  | 0, claim => .done (claim, ())
  | count + 1, claim => roundThen top read claim fun next transcript =>
    (roundsHearing top read count next).map fun rest => (rest.1, (transcript, rest.2))

/-- The rounds of the loop in order, heard from a carried claim, are the rounds heard. -/
theorem rounds_hearing {Message : Type} (read : Reader I Message) (count top : Nat)
    (claim : Val I.carrier) : (rounds : List Nat) → (carried : Val I.carrier) →
    Prod.swap <$> (rounds.mapM fun round =>
      (StateT.mk fun state =>
          Prod.swap <$> hearingOfBy I read (loopBody I count top claim round state) :
        StateT (Val I.carrier) (Hearing Message (CoinTypeOf vocabulary) (CoinOf I))
          (Val I.carrier))).run (.tuple [carried]) =
      (roundsHearing top read rounds.length carried).map fun ended =>
        (.tuple [ended.1],
          (Rounds.toList rounds.length ended.2).map fun transcript => .tuple [transcript])
  | [], carried => rfl
  | _ :: rest, carried => by
    have ih := fun next => rounds_hearing read count top claim rest next
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_mk, map_bind, bind_map_left,
      List.length_cons, bind_pure_comp]
    rw [loopBody_hearing]
    refine (roundThen_bind top read carried _ _).trans ?_
    rw [roundsHearing, Hearing.map_eq_bind, roundThen_bind]
    refine congrArg (roundThen top read carried) (funext fun next => funext fun transcript => ?_)
    simp only [Hearing.bind, Prod.swap, StateT.run_map, Functor.map_map]
    refine (Functor.map_map Prod.swap (fun ended : Val I.carrier × List (Val I.carrier) =>
      (ended.1, Val.tuple [transcript] :: ended.2)) _).symm.trans ?_
    rw [ih, Hearing.bind_map]
    rw [Hearing.map_eq_bind, map_eq_bind_pure_comp]
    exact Hearing.bind_assoc _ _ _

/-! ## The loop and what follows it -/

/-- The loop of the verifier's view is the interpreter's loop of the round of the loop, from the
claim, and gives the last state's claim and the sequence of the rounds' items. -/
theorem loop_run (count top : Nat) (claim : Val I.carrier) :
    Local.run (place I count top) (.loop (.parameter 0) [(.bool, 1)] [] (.mk [calls] [1])) []
        [.tuple [], claim] =
      rounds count (ι := fun _ => Val I.carrier)
          (fun index carried => loopBody I count top claim index.val carried)
          (.tuple [claim]) >>= fun result =>
        orEnd (do
          let finals ← partsOf 1 result.1
          pure (.sequence (Array.ofFn result.2) :: finals.reverse ++ [.tuple [], claim],
            [.sequence (Array.ofFn result.2)])) := by
  have bound : sized [count, top, 0, 1] [] (Size.parameter 0) = .ok count := by
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  have start : (pure (Val.tuple [claim], count, ([] : List (Val I.carrier))) :
      Except Ending (Val I.carrier × Nat × List (Val I.carrier))) =
        .ok (Val.tuple [claim], count, []) := rfl
  have naturals : (place I count top).naturals = [count, top, 0, 1] := rfl
  simp only [Local.run, valuesAt, inScope, orEnd, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind, loopMeaning, naturals, bound,
    Bytes.ok_bind, start, bind_map_left]
  refine congrArg₂ (· >>= ·) ?_ (funext fun result => ?_)
  · refine congrArg (fun body => rounds count (ι := fun _ => Val I.carrier) body
      (Val.tuple [claim])) (funext fun index => funext fun carried => ?_)
    have items : itemsAt ([] : List (Val I.carrier)) index.val = some [] := rfl
    simp only [items, loopBody, loopRound, valuesAt, inScope, orEnd, List.length_cons,
      List.length_nil, Nat.zero_add]
    refine bind_congr fun x => ?_
    split
    · rfl
    · rename_i other
      split
      · exact absurd rfl (other _ _)
      · rfl
  · rfl

/-- What the protocol's public verifier does after its loop, of the loop's last state and its
sequence: it keeps the last claim, computes its output, the empty tuple, and gives the sequence
as its transcript. The told check of the last claim is the decision's. -/
def afterLoop (I : Interpretation vocabulary) (count top : Nat) (claim state sequence :
    Val I.carrier) : Process I (Val I.carrier) :=
  orEnd (do
    let finals ← partsOf 1 state
    pure (sequence :: finals.reverse ++ [.tuple [], claim], [sequence])) >>= fun looped =>
    ((fun others => (others.1, looped.2 ++ others.2)) <$>
      Local.runs (place I count top)
        [.check 0 [] [1], .shared (.compute unit (.tuple []))] [] looped.1) >>= fun last =>
      orEnd (do
        let kept ← inScope (valuesAt last.1 [0])
        let output ← inScope last.1[0]?
        pure (.tuple [.tuple last.2, output, .tuple kept]))

/-- The run of the verifier's view is its loop and what follows it. -/
theorem view_run (count top : Nat) (claim : Val I.carrier) :
    View.run (place I count top) verifierView [claim, .tuple []] =
      rounds count (ι := fun _ => Val I.carrier)
          (fun index carried => loopBody I count top claim index.val carried)
          (.tuple [claim]) >>= fun result =>
        afterLoop I count top claim result.1 (.sequence (Array.ofFn result.2)) := by
  simp only [View.run, verifierView, LocalBlock.steps, LocalBlock.results, Local.runs,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [loop_run]
  simp only [bind_assoc, afterLoop, Local.runs, map_eq_bind_pure_comp, Function.comp_apply,
    pure_bind]

/-- After a loop whose last state is one claim, the verifier gives the sequence as its
transcript, the empty tuple as its output and the empty result of its role. -/
theorem afterLoop_claim (count top : Nat) (claim last sequence : Val I.carrier) :
    afterLoop I count top claim (.tuple [last]) sequence =
      pure (.tuple [.tuple [sequence], .tuple [], .tuple [.tuple []]]) := by
  rfl

/-- What follows a hearing whose ends through a function are a closed form is what follows the
closed form. -/
theorem bind_through {Message CoinType : Type} {Coin : CoinType → Type} {α β γ : Type}
    {hearing : Hearing Message CoinType Coin α} {change : α → β}
    {closed : Hearing Message CoinType Coin β} (through : change <$> hearing = closed)
    {after : α → Hearing Message CoinType Coin γ} (next : β → Hearing Message CoinType Coin γ)
    (same : ∀ value, after value = next (change value)) :
    hearing.bind after = closed.bind next := by
  rw [← through, map_eq_bind_pure_comp]
  refine (congrArg hearing.bind (funext same)).trans ?_
  exact (Hearing.bind_assoc hearing (fun value => .done (change value)) next).symm

/-! ## The hearing of the protocol -/

/-- The transcript of the protocol, of the transcripts of its rounds: their sequence, one item a
round. -/
def wireOfRounds (rounds : List (Val I.carrier)) : Val I.carrier :=
  .tuple [.sequence (rounds.map fun transcript => .tuple [transcript]).toArray]

/-- **The hearing of the protocol at a count of rounds**, at any reader, top value and claim,
with no law of the unit: the rounds heard in turn, and the sequence of their transcripts. -/
theorem repeated_hearing {Message : Type} (read : Reader I Message) (count top : Nat)
    (claim : Val I.carrier) :
    publicHearing I read repeatedLinked [count, top] claim =
      (roundsHearing top read count claim).map fun ended =>
        wireOfRounds (Rounds.toList count ended.2) := by
  have run : publicHearing I read repeatedLinked [count, top] claim =
      (hearingOfBy I read (View.run (place I count top) verifierView [claim, .tuple []])).map
        wireOf :=
    congrArg (fun process => (hearingOfBy I read process).map wireOf)
      (repeated_run count top claim)
  have closed := (rounds_eq_mapM count
    (fun round state => hearingOfBy I read (loopBody I count top claim round state))
    (.tuple [claim])).trans (rounds_hearing read count top claim (List.range' 0 count) claim)
  rw [List.length_range'] at closed
  rw [run, view_run, hearingOfBy_bind, hearing_rounds]
  rw [bind_through closed
    (fun ended => hearingOfBy I read (afterLoop I count top claim ended.1
      (.sequence ended.2.toArray)))
    (fun result => by simp)]
  simp only [Hearing.map_eq_bind, Hearing.bind_assoc]
  rfl

/-! ## The decision of the protocol -/

/-- The call of the round in the decision's loop, at the top value. -/
def decidedCall : Local :=
  .invoke 0 [.parameter 1] [0, 1] 0 [] [false, false] .bool
    (.tuple [challenge 1, challenge 1]) []

/-- The view of no role of the protocol: the loop of calls of the round, which carries the claim,
the told check of the last claim, and the output, the empty tuple. -/
def decisionView : View := ⟨[.bool], .mk
  [.loop (.parameter 0) [(.bool, 0)] [] (.mk [decidedCall] [0]), .check 0 [] [1],
    .shared (.compute unit (.tuple []))] [0]⟩

theorem repeated_decided : repeated.view [] = .ok decisionView :=
  rfl

/-- Where the protocol is decided, at the count of rounds and the top value. -/
def bench (I : Interpretation vocabulary) (count top : Nat) : Bench I :=
  ⟨[count, top], ⟨[], meanings I [] [(.mk holds 0 [] [] [] [], [])], packageMeanings I [] []⟩,
    linkedDecisions I [] [(roundLinked, [])]⟩

/-- The decision of the protocol is the decision of its view of no role where it is decided. -/
theorem repeated_decides (count top : Nat) (claim transcript : Val I.carrier) :
    linkedDecision I repeatedLinked [count, top] claim transcript =
      View.decides (bench I count top) decisionView claim transcript :=
  rfl

/-- One round of the decision's loop, as the interpreter's loop takes it: of the sequence that
the loop reads, the round and the carried state, the next state. -/
def decidedRound (I : Interpretation vocabulary) (count top : Nat)
    (claim sequence : Val I.carrier) (round : Nat) (state : List (Val I.carrier)) :
    Process I (List (Val I.carrier) × Unit) :=
  match itemsAt ([] ++ [sequence]) round with
  | some items =>
    Local.decidesAll (bench I count top) [decidedCall] [round, count - round - 1]
        (items.getLastD (.tuple [])) 0
        (state.reverse ++ items.dropLast.reverse ++ [claim]) >>= fun after =>
      (fun next => (next, ())) <$> at? after.2 [0]
  | none => exit .fault

/-- The loop of the decision is the interpreter's loop of the round of the decision, from the
claim, on the sequence that is the transcript's one entry. -/
theorem loop_decides (count top : Nat) (claim sequence : Val I.carrier) :
    Local.decides (bench I count top)
        (.loop (.parameter 0) [(.bool, 0)] [] (.mk [decidedCall] [0])) []
        (.tuple [sequence]) 0 [claim] =
      rounds count (ι := fun _ => Unit)
          (fun round state => decidedRound I count top claim sequence round.val state)
          [claim] >>= fun final =>
        pure (1, sequence :: final.1.reverse ++ [claim]) := by
  have bound : sized [count, top] [] (Size.parameter 0) = .ok count := by
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  have naturals : (bench I count top).naturals = [count, top] := rfl
  simp only [Local.decides, entryAt, at?, valuesAt, inScope, orEnd, List.map_cons,
    List.map_nil, List.getElem?_cons_zero, pure_bind, naturals, bound]
  refine congrArg₂ (· >>= ·) (congrArg (fun body => rounds count (ι := fun _ => Unit) body
    [claim]) (funext fun round => funext fun state => ?_)) rfl
  simp only [decidedRound, at?, valuesAt, inScope, orEnd, List.nil_append]
  cases itemsAt [sequence] round.val <;> rfl

/-- A round of the decision's loop, read as deciding, at the claim carried and an item of one
transcript: the decision of the round at that claim and transcript, whose output claim is the
next state. -/
theorem decidedRound_answered (answers : QueryImpl (Asks I) Id) (count top : Nat)
    (claim : Val I.carrier) (items : Array (Val I.carrier)) (round : Nat)
    (transcript carried : Val I.carrier) (found : items[round]? = some (.tuple [transcript])) :
    answeredBy I answers (decidedRound I count top claim (.sequence items) round [carried]) =
      (answeredBy I answers (linkedDecision I roundLinked [top] carried transcript)).map
        fun output => ([output], ()) := by
  have sizes : List.mapM (sized [count, top] [round, count - round - 1])
      [Size.parameter 1] = (Except.ok [top] : Except Ending (List Nat)) := by
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  have naturals : (bench I count top).naturals = [count, top] := rfl
  have last : [Val.tuple [transcript]].getLastD (.tuple [] : Val I.carrier) =
      .tuple [transcript] := rfl
  have before : [(Val.tuple [transcript] : Val I.carrier)].dropLast = [] := rfl
  have children : (bench I count top).children[0]? =
      some fun given claimed child => linkedDecision I roundLinked given claimed child := rfl
  simp only [decidedRound, itemsAt, List.nil_append, List.mapM_cons, List.mapM_nil, found,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, last, before, List.reverse_cons,
    List.reverse_nil, List.cons_append, Local.decidesAll, Local.decides, decidedCall, entryAt,
    inScope, orEnd, List.getElem?_cons_zero, pure_bind, naturals, sizes, children]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, answeredBy_bind]
  cases answeredBy I answers (linkedDecision I roundLinked [top] carried transcript) with
  | none => rfl
  | some output =>
    have kept : at? (I := I) [output, transcript, carried, claim] [0] = pure [output] := rfl
    simp only [Option.bind_some, kept, answeredBy_pure, Option.map_some]

/-- The sequence of the protocol's transcript, of the transcripts of its rounds. -/
def itemsOf (rounds : List (Val I.carrier)) : Array (Val I.carrier) :=
  (rounds.map fun transcript => .tuple [transcript]).toArray

/-- The rounds of the decision's loop in order, read as deciding, from a claim carried, on the
rest of the transcripts of the rounds: the decisions of the rounds in turn. -/
theorem decided_rounds (answers : QueryImpl (Asks I) Id) (count top : Nat)
    (claim : Val I.carrier) (all : List (Val I.carrier)) :
    (post pre : List (Val I.carrier)) → all = pre ++ post → (carried : Val I.carrier) →
    Prod.snd <$> ((List.range' pre.length post.length).mapM fun round =>
      (StateT.mk fun state => Prod.swap <$> answeredBy I answers
          (decidedRound I count top claim (.sequence (itemsOf all)) round state) :
        StateT (List (Val I.carrier)) Option Unit)).run [carried] =
      (Rounds.fold (fun _ carried transcript => answeredBy I answers
          (linkedDecision I roundLinked [top] carried transcript)) pre.length post carried).map
        fun last => [last]
  | [], _, _, _ => rfl
  | transcript :: post, pre, whole, carried => by
    have found : (itemsOf all)[pre.length]? = some (.tuple [transcript]) := by
      simp [itemsOf, whole]
    have ih := fun next => decided_rounds answers count top claim all post (pre ++ [transcript])
      (by rw [whole, List.append_assoc]; rfl) next
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at ih
    simp only [List.length_cons, List.range'_succ, List.mapM_cons, StateT.run_bind,
      StateT.run_mk, decidedRound_answered answers count top claim _ _ _ _ found, Rounds.fold]
    cases answeredBy I answers (linkedDecision I roundLinked [top] carried transcript) with
    | none => rfl
    | some output =>
      rw [Option.bind_some, ← ih output]
      simp only [Option.map_some, Option.map_eq_map, Option.bind_eq_bind, Option.bind_some,
        Prod.swap, StateT.run_pure]
      cases (List.mapM (fun round => (StateT.mk fun state => Prod.swap <$> answeredBy I answers
          (decidedRound I count top claim (.sequence (itemsOf all)) round state) :
        StateT (List (Val I.carrier)) Option Unit))
          (List.range' (pre.length + 1) post.length)).run [output] <;> rfl

/-- What the decision does after its loop, of the sequence and the loop's last state: the told
check of the last claim, and the output, the empty tuple. -/
def afterDecided (I : Interpretation vocabulary) (count top : Nat)
    (claim sequence : Val I.carrier) (final : List (Val I.carrier)) :
    Process I (Val I.carrier) :=
  Local.decidesAll (bench I count top) [.check 0 [] [1], .shared (.compute unit (.tuple []))] []
      (.tuple [sequence]) 1 (sequence :: final.reverse ++ [claim]) >>= fun after =>
    orEnd (inScope after.2[0]?)

/-- The decision of the view of no role is its loop and what follows it. -/
theorem decision_run (count top : Nat) (claim sequence : Val I.carrier) :
    View.decides (bench I count top) decisionView claim (.tuple [sequence]) =
      rounds count (ι := fun _ => Unit)
          (fun round state => decidedRound I count top claim sequence round.val state)
          [claim] >>= fun final =>
        afterDecided I count top claim sequence final.1 := by
  simp only [View.decides, decisionView, Local.decidesAll]
  rw [loop_decides]
  simp only [bind_assoc, pure_bind, afterDecided, Local.decidesAll]

/-- What the decision gives of the last claim: the empty tuple, where the claim is true. -/
def lastChecked (last : Val I.carrier) : Option (Val I.carrier) :=
  match last with
  | .bool true => some (.tuple [])
  | _ => none

/-- After a loop whose last state is one claim, the decision gives the empty tuple where that
claim is true, and nothing where it is not. -/
theorem afterDecided_answered (answers : QueryImpl (Asks I) Id) (count top : Nat)
    (claim sequence last : Val I.carrier) :
    answeredBy I answers (afterDecided I count top claim sequence [last]) = lastChecked last := by
  cases last with
  | bool held => cases held <;> rfl
  | _ => rfl

/-- **The decision of the protocol on the sequence of any transcripts, one a round**, read as
deciding: the decisions of the rounds in turn, each at the output claim of the one before, and
then that the last claim is true; the output is the empty tuple. -/
theorem repeated_decision (answers : QueryImpl (Asks I) Id) (count top : Nat)
    (claim : Val I.carrier) (transcripts : Rounds (Val I.carrier) count) :
    answeredBy I answers (linkedDecision I repeatedLinked [count, top] claim
        (wireOfRounds (Rounds.toList count transcripts))) =
      (Rounds.fold (fun _ carried transcript => answeredBy I answers
          (linkedDecision I roundLinked [top] carried transcript)) 0
        (Rounds.toList count transcripts) claim).bind lastChecked := by
  have folded : Prod.fst <$> rounds count (ι := fun _ => Unit) (fun round state =>
        answeredBy I answers (decidedRound I count top claim
          (.sequence (itemsOf (Rounds.toList count transcripts))) round.val state)) [claim] =
      (Rounds.fold (fun _ carried transcript => answeredBy I answers
          (linkedDecision I roundLinked [top] carried transcript)) 0
        (Rounds.toList count transcripts) claim).map fun last => [last] := by
    have listed := congrArg (Prod.fst <$> ·) (rounds_eq_mapM count (fun round state =>
      answeredBy I answers (decidedRound I count top claim
        (.sequence (itemsOf (Rounds.toList count transcripts))) round state)) [claim])
    have ran := decided_rounds answers count top claim (Rounds.toList count transcripts)
      (Rounds.toList count transcripts) [] rfl claim
    rw [Rounds.length_toList] at ran
    simp only [Functor.map_map] at listed
    exact listed.trans ran
  rw [repeated_decides]
  change answeredBy I answers (View.decides (bench I count top) decisionView claim
    (.tuple [.sequence (itemsOf (Rounds.toList count transcripts))])) = _
  rw [decision_run, answeredBy_bind,
    rounds_map (fun {α} => answeredBy I answers (α := α)) (fun _ => answeredBy_pure _)
      (fun _ _ => answeredBy_bind _ _)]
  refine Eq.trans (?_ : _ = (Prod.fst <$> rounds count (ι := fun _ => Unit) (fun round state =>
      answeredBy I answers (decidedRound I count top claim
        (.sequence (itemsOf (Rounds.toList count transcripts))) round.val state)) [claim]).bind
    fun final => answeredBy I answers (afterDecided I count top claim
      (.sequence (itemsOf (Rounds.toList count transcripts))) final)) ?_
  · cases rounds count (ι := fun _ => Unit) (fun round state =>
      answeredBy I answers (decidedRound I count top claim
        (.sequence (itemsOf (Rounds.toList count transcripts))) round.val state)) [claim] <;> rfl
  · rw [folded]
    cases Rounds.fold (fun _ carried transcript => answeredBy I answers
        (linkedDecision I roundLinked [top] carried transcript)) 0
      (Rounds.toList count transcripts) claim with
    | none => rfl
    | some last => exact afterDecided_answered answers count top claim _ last

end

end QuodSchemes.RepeatedRound.Loop
