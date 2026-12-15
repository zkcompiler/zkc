module

public import Demonstrandum.Source.Ties
public import Demonstrandum.Theory.Compose.Export

/-!
# What a description exports, and a loop of calls as the iteration

What a library exports is its checked description: a linked description in hand with its
typing, in the class that the folds cover (`Exported`). The rest is computed from it: the
hearing of its public verifier (the fold of its hearer, `publicHearing`), its decision (the
decision fold, `linkedDecision`), which is a process that may perform the operations of its
interface, and, where what the decision asks is answered by a function, its interaction
(`Exported.interaction`), which the evidence of each property is stated over.

A call is the sequence: the hearing of a call is the hearing of the linked child's hearer, bound
to what follows, by the definition of the fold. A loop of calls of one child, each call's
output the claim of the next, is the iteration: the hearing of such a loop at a number of
rounds is the hearing of the rounds of an interaction (`Interaction.iterate`) whose hearing is
the child's at every claim, with the round transcripts as the sequence that the loop binds
(`Hears.hearingOne_loop_call`). The child is heard at no claim inside a loop, since the hearer
does not hold the values that a loop carries; so a child whose hearer reads its claim is
outside the class there.

The interpreter's loop (`rounds`) collects the rounds of a body at symbolic count; its rounds
are the body at each round in order, the state passed on (`rounds_eq_mapM`), by one induction
on the rounds left (`collectFrom_ofFn`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The base of an export -/

/-- **What a library exports**: a linked description in hand with its typing, in the class that
the folds cover. -/
structure Exported (v : Vocabulary) where
  /-- The linked description. -/
  description : ResolvedDescription
  /-- It is typed jointly and its public verifier has a hearer. -/
  supported : Supported v description

/-! ## The rounds of the interpreter's loop, in order -/

/-- The values that `collectFrom` collects at a body that does not depend on the position's
type, as a list: those collected, then the body at each position left, in order. -/
theorem collectFrom_ofFn {n : Type → Type} [Monad n] [LawfulMonad n] {B : Type}
    {length : Nat} (each : Nat → n B) :
    (remaining : Nat) → (collected : Array ((_ : Fin length) × B)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (fun result => List.ofFn result) <$>
        collectFrom (β := fun _ => B) (fun position => each position.val) collected remaining
          within size inOrder =
      (fun rest => collected.toList.map Sigma.snd ++ rest) <$>
        (List.range' (length - remaining) remaining).mapM each
  | 0, collected, within, size, inOrder => by
    simp only [collectFrom, map_pure, List.range'_zero, List.mapM_nil, List.append_nil]
    congr 1
    apply List.ext_getElem
    · simp [size]
    · intro index below _
      simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList, eq_rec_constant]
  | remaining + 1, collected, within, size, inOrder => by
    simp only [collectFrom, map_bind]
    rw [List.range'_succ, List.mapM_cons, map_bind,
      show length - (remaining + 1) + 1 = length - remaining by omega]
    congr 1
    funext value
    rw [collectFrom_ofFn each remaining _ _ _ _, bind_pure_comp, Functor.map_map]
    congr 1
    funext rest
    simp

/-- **The interpreter's loop in order**: its state and the values of its rounds, as a list,
are the body at each round from the first, the state passed on. -/
theorem rounds_eq_mapM {m : Type → Type} [Monad m] [LawfulMonad m] {σ B : Type} (count : Nat)
    (body : Nat → σ → m (σ × B)) (initial : σ) :
    (fun result => (result.1, List.ofFn result.2)) <$>
        rounds count (ι := fun _ => B) (fun round state => body round.val state) initial =
      Prod.swap <$> ((List.range' 0 count).mapM fun round =>
        (StateT.mk fun state => Prod.swap <$> body round state : StateT σ m B)).run initial := by
  have collected := collectFrom_ofFn (n := StateT σ m) (length := count)
    (fun round => StateT.mk fun state => Prod.swap <$> body round state) count
    (Array.mkEmpty count) (Nat.le_refl _) (by simp) (fun index below => by simp at below)
  have empty : (Array.mkEmpty count : Array ((_ : Fin count) × B)).toList = [] := rfl
  simp only [empty, Nat.sub_self, List.map_nil, List.nil_append, id_map'] at collected
  have ran := congrArg (fun x => Prod.swap <$> StateT.run x initial) collected
  simp only [StateT.run_map, Functor.map_map] at ran
  unfold rounds collect
  simp only [Functor.map_map]
  exact ran

/-- The same computation at each item of a list, run in a state monad of no state: the values
of the computation, with no state. -/
theorem mapM_stateless {m : Type → Type} [Monad m] [LawfulMonad m] {B : Type} (step : m B) :
    (items : List Nat) →
      (items.mapM fun _ => (StateT.mk fun (_ : Unit) => (fun value => (value, ())) <$> step :
        StateT Unit m B)).run () = (fun values => (values, ())) <$> items.mapM fun _ => step
  | [] => by simp
  | _ :: rest => by
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_mk, bind_map_left, map_bind]
    congr 1
    funext value
    rw [mapM_stateless step rest, bind_map_left]
    simp

/-- The same computation at each item of a list, its values through a function: the values of
the computation through the function. -/
theorem mapM_map_same {m : Type → Type} [Monad m] [LawfulMonad m] {A B : Type} (change : A → B)
    (step : m A) : (items : List Nat) →
      items.mapM (fun _ => change <$> step) = List.map change <$> items.mapM fun _ => step
  | [] => by simp
  | _ :: rest => by
    simp only [List.mapM_cons, mapM_map_same change step rest, bind_map_left, map_bind,
      map_pure, List.map_cons]

/-! ## A loop of calls -/

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

/-- **A loop of calls is the iteration.** The hearing of a loop whose body calls a linked child
at no claim, at its number of rounds, is the hearing of the rounds of any interaction whose
hearing is the child's at every claim, with each round's transcript the entry of its round in
the sequence that the loop binds. -/
theorem Hears.hearingOne_loop_call (place : Place I Message) (bound : Size) (protocol : Nat)
    (naturals : List Size) (players : List Nat) (transcript : Ty) (indices : List Nat)
    (values : List (Val I.carrier)) {count : Nat} {child : ChildHearing I Message}
    {sizes : List Nat} (counted : sized place.naturals indices bound = .ok count)
    (linked : place.children[protocol]? = some child)
    (childSized : ∀ round, naturals.mapM
      (sized place.naturals (round :: (count - round - 1) :: indices)) = .ok sizes)
    {Claim : Type}
    (body : Nat → Interaction Message (CoinTypeOf v) (CoinOf I) Claim (Val I.carrier) Claim)
    (output : Nat → Claim → Val I.carrier → Claim)
    (hears : ∀ round claim, (body round).hearing claim = child sizes none) (claim : Claim) :
    Hears.hearingOne place (.loop bound [.call protocol naturals players none transcript])
        indices values =
      (fun heard => Val.sequence ((Rounds.toList count heard).map
          fun one => Val.tuple [one]).toArray :: values) <$>
        (Interaction.iterate body output count 0).hearing claim := by
  have perRound : ∀ round : Nat, (Hears.hearings place
      [.call protocol naturals players none transcript] (round :: (count - round - 1) :: indices)
        values).bind (fun after => Hearing.done ((), Val.tuple (after.take 1).reverse)) =
      (fun heard => ((), Val.tuple [heard])) <$> child sizes none := by
    intro round
    simp only [Hears.hearings, Hears.hearingOne, linked, childSized round, Option.bind_none]
    rw [Hearing.bind_done, Hearing.bind_assoc]
    rfl
  simp only [Hears.hearingOne, counted, List.length_singleton]
  have rounded := rounds_eq_mapM (m := Hearing Message (CoinTypeOf v) (CoinOf I)) count
    (fun _ (state : Unit) => (fun heard => (state, Val.tuple [heard])) <$> child sizes none) ()
  have loopBody : (fun (round : Fin count) (_ : Unit) => (Hears.hearings place
      [.call protocol naturals players none transcript]
        (round.val :: (count - round.val - 1) :: indices) values).bind
          (fun after => Hearing.done ((), Val.tuple (after.take 1).reverse))) =
      fun _ state => (fun heard => (state, Val.tuple [heard])) <$> child sizes none := by
    funext round state
    rw [perRound]
  rw [loopBody]
  change (fun (result : Unit × ((_ : Fin count) → Val I.carrier)) =>
    Val.sequence (Array.ofFn result.2) :: values) <$>
      rounds (m := Hearing Message (CoinTypeOf v) (CoinOf I)) count (ι := fun _ => Val I.carrier)
        (fun _ (state : Unit) => (fun heard => (state, Val.tuple [heard])) <$> child sizes none)
        () = _
  have reshaped : (fun (result : Unit × ((_ : Fin count) → Val I.carrier)) =>
      Val.sequence (Array.ofFn result.2) :: values) =
      (fun result : Unit × List (Val I.carrier) => Val.sequence result.2.toArray :: values) ∘
        fun result => (result.1, List.ofFn result.2) := by
    funext result
    simp
  have stateless : (fun (round : Nat) => (StateT.mk fun (state : Unit) => Prod.swap <$>
      (fun heard => (state, Val.tuple [heard])) <$> child sizes none :
        StateT Unit (Hearing Message (CoinTypeOf v) (CoinOf I)) (Val I.carrier))) =
      fun _ => StateT.mk fun (_ : Unit) => (fun value => (value, ())) <$>
        ((fun heard => Val.tuple [heard]) <$> child sizes none) := by
    funext round
    congr 1
    funext state
    simp [Functor.map_map]
  rw [reshaped, comp_map, rounded, stateless, mapM_stateless, mapM_map_same]
  have whole : (fun heard => Val.sequence ((Rounds.toList count heard).map
      fun one => Val.tuple [one]).toArray :: values) =
      (fun list : List (Val I.carrier) =>
        Val.sequence (list.map fun one => Val.tuple [one]).toArray :: values) ∘
          Rounds.toList count := rfl
  rw [whole, comp_map, Interaction.iterate_hearing_same hears count 0 claim]
  simp only [Functor.map_map]
  rfl

/-- **A hearer that is a loop of calls alone** is the iteration: its hearing, at its claim
where it is given, is the hearing of the rounds, with the sequence of the rounds' transcripts
that the loop binds alone in the transcript. -/
theorem Hears.hearing_loop_call (place : Place I Message) (bound : Size) (protocol : Nat)
    (naturals : List Size) (players : List Nat) (transcript : Ty) {count : Nat}
    {child : ChildHearing I Message} {sizes : List Nat}
    (counted : sized place.naturals [] bound = .ok count)
    (linked : place.children[protocol]? = some child)
    (childSized : ∀ round, naturals.mapM
      (sized place.naturals [round, count - round - 1]) = .ok sizes)
    {Claim : Type}
    (body : Nat → Interaction Message (CoinTypeOf v) (CoinOf I) Claim (Val I.carrier) Claim)
    (output : Nat → Claim → Val I.carrier → Claim)
    (hears : ∀ round claim, (body round).hearing claim = child sizes none) (claim : Claim)
    (given : Option (Val I.carrier)) :
    Hears.hearing place [.loop bound [.call protocol naturals players none transcript]] given =
      (fun heard => Val.tuple [Val.sequence ((Rounds.toList count heard).map
          fun one => Val.tuple [one]).toArray]) <$>
        (Interaction.iterate body output count 0).hearing claim := by
  have loop := Hears.hearingOne_loop_call place bound protocol naturals players transcript []
    given.toList counted linked childSized body output hears claim
  unfold Hears.hearing
  simp only [Hears.hearings]
  rw [Hearing.bind_done, loop, Hearing.map_eq_bind]
  change ((Interaction.iterate body output count 0).hearing claim >>= _) >>= _ = _
  rw [bind_assoc]
  rfl

/-! ## A decision read with what it asks answered -/

variable (I) in
/-- A process read as deciding, what it asks answered by a function: the value that it ends
with, or none where it ends with no value. -/
def answeredBy (answers : QueryImpl (Asks I) Id) {α : Type} (process : Process I α) :
    Option α :=
  (simulateQ answers (decidingOf I process).run).run

section Answered

variable {answers : QueryImpl (Asks I) Id} {α β : Type}

@[simp] theorem answeredBy_pure (value : α) :
    answeredBy I answers (pure value : Process I α) = some value := by
  simp [answeredBy]

@[simp] theorem answeredBy_exit (which : Ending) :
    answeredBy I answers (exit which : Process I α) = none := by
  simp [answeredBy]

theorem answeredBy_bind (process : Process I α) (next : α → Process I β) :
    answeredBy I answers (process >>= next) =
      (answeredBy I answers process).bind fun value => answeredBy I answers (next value) := by
  simp only [answeredBy, decidingOf_bind, OptionT.run_bind, Option.elimM, simulateQ_bind]
  generalize simulateQ answers (decidingOf I process).run = first
  cases first with
  | none =>
    show (simulateQ answers (pure none : OracleComp (Asks I) (Option β))).run = none
    simp
  | some value => rfl

end Answered

variable (I) in
/-- The interaction of the public verifier of an export at its naturals, heard through a
reader: the fold of its hearer, and the decision fold read as deciding, with what it asks
answered by a function. A decision that performs an operation other than a query of an oracle
message accepts nothing here: its interaction is a game's matter. -/
def Exported.interaction {Message : Type} (read : Reader I Message)
    (answers : QueryImpl (Asks I) Id) (exported : Exported v) (sizes : List Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
      (Val I.carrier) where
  hearing := publicHearing I read exported.description sizes
  accepts claim transcript output :=
    answeredBy I answers (linkedDecision I exported.description sizes claim transcript) =
      some output

/-- The empty tuple as the default universal value: an instance only where a module opens it, as
this one does for the output function of an export. -/
abbrev emptyTupleDefault {carrier : Key → Type} : Inhabited (Val carrier) := ⟨.tuple []⟩

attribute [local instance] emptyTupleDefault

/-- The output function of an export: the output that its decision gives, read as deciding with
what it asks answered, and the default value where it gives none; with it, rounds of the export
accept the outputs of the decision in order (`Interaction.iterate_accepts_foldlM`). -/
def Exported.output (answers : QueryImpl (Asks I) Id) (exported : Exported v)
    (sizes : List Nat) (claim transcript : Val I.carrier) : Val I.carrier :=
  (answeredBy I answers (linkedDecision I exported.description sizes claim transcript)).getD
    default

theorem answeredBy_map {answers : QueryImpl (Asks I) Id} {α β : Type} (change : α → β)
    (process : Process I α) :
    answeredBy I answers (change <$> process) = change <$> answeredBy I answers process := by
  rw [map_eq_bind_pure_comp, answeredBy_bind]
  cases answeredBy I answers process <;> rfl

/-- The round items of a sequence that a loop of calls binds: the round's transcript, alone in
its tuple. -/
theorem itemsAt_rounds {carrier : Key → Type} (heard : List (Val carrier)) (round : Nat)
    (below : round < heard.length) :
    itemsAt [Val.sequence (heard.map fun one => Val.tuple [one]).toArray] round =
      some [Val.tuple [heard[round]]] := by
  simp [itemsAt, below]

/-- **A loop of calls is the iteration, on the decision.** The decision of a loop whose body
calls a linked child at the value that the loop carries, the child's output carried to the next
round, on the sequence of round transcripts that the hearing binds, with what it asks answered,
is the child's decision at each round in order, from the carried value before the loop; it
binds the sequence and the last output. -/
theorem Local.decides_loop_call (answers : QueryImpl (Asks I) Id) (bench : Bench I)
    (bound : Size) (carried : List (Ty × Nat)) (position protocol : Nat)
    (naturals : List Size) (players witnesses : List Nat) (played : List Bool)
    (outputType transcriptType : Ty) (resultTypes : List Ty) (indices : List Nat)
    (items : List (Val I.carrier)) (entry : Nat) (values : List (Val I.carrier)) {count : Nat}
    {decision : ChildDecision I} {sizes : List Nat} {claim : Val I.carrier}
    (counted : sized bench.naturals indices bound = .ok count)
    (linked : bench.children[protocol]? = some decision)
    (childSized : ∀ round, naturals.mapM
      (sized bench.naturals (round :: (count - round - 1) :: indices)) = .ok sizes)
    (carriedAt : carried.map (·.2) = [position]) (claimed : values[position]? = some claim)
    (heard : List (Val I.carrier)) (length : heard.length = count)
    (entered : items[entry]? =
      some (Val.sequence (heard.map fun one => Val.tuple [one]).toArray)) :
    answeredBy I answers (Local.decides bench (.loop bound carried []
        (.mk [.invoke protocol naturals players 0 witnesses played outputType transcriptType
          resultTypes] [0])) indices (.tuple items) entry values) =
      (fun final => (entry + 1, Val.sequence (heard.map fun one => Val.tuple [one]).toArray ::
        final :: values)) <$>
        heard.foldlM (fun claim transcript => answeredBy I answers (decision sizes claim transcript))
          claim := by
  let sequence : Val I.carrier := Val.sequence (heard.map fun one => Val.tuple [one]).toArray
  let step := fun claim transcript => answeredBy I answers (decision sizes claim transcript)
  let roundOf : Nat → List (Val I.carrier) → Option (List (Val I.carrier) × Unit) :=
    fun round state => answeredBy I answers
      (match itemsAt ([] ++ [sequence]) round with
      | some items => Local.decidesAll bench
            [.invoke protocol naturals players 0 witnesses played outputType transcriptType
              resultTypes] (round :: (count - round - 1) :: indices)
            (items.getLastD (Val.tuple [])) 0 (state.reverse ++ items.dropLast.reverse ++ values)
          >>= fun after => (fun next => (next, ())) <$> at? after.2 [0]
      | none => exit .fault)
  have perRound : ∀ round (later : Val I.carrier) (below : round < count),
      roundOf round [later] = (fun out => ([out], ())) <$> step later heard[round] := by
    intro round later below
    have found := itemsAt_rounds heard round (length ▸ below)
    simp only [roundOf, sequence, List.nil_append, found, List.getLastD_eq_getLast?,
      List.getLast?_singleton, Option.getD_some, List.dropLast_singleton, List.reverse_nil,
      List.reverse_singleton, List.append_nil, List.singleton_append, Local.decidesAll,
      Local.decides, entryAt, inScope, orEnd, linked, childSized round,
      List.getElem?_cons_zero, at?, valuesAt, pure_bind]
    simp only [Prod.mk.eta, bind_pure, bind_map_left, List.getElem?_cons_zero, map_pure,
      bind_pure_comp]
    rw [answeredBy_map]
  have folded : ∀ rounds first (later : Val I.carrier), first + rounds = count →
      ((List.range' first rounds).mapM fun round =>
        (StateT.mk fun state => Prod.swap <$> roundOf round state :
          StateT (List (Val I.carrier)) Option Unit)).run [later] =
        (fun last => (List.replicate rounds (), [last])) <$>
          (heard.drop first).foldlM step later := by
    intro rounds
    induction rounds with
    | zero =>
      intro first later counts
      rw [show heard.drop first = [] from List.drop_eq_nil_of_le (by omega)]
      rfl
    | succ rounds ih =>
      intro first later counts
      rw [List.range'_succ, List.mapM_cons, List.drop_eq_getElem_cons (by omega),
        List.foldlM_cons]
      simp only [StateT.run_bind, StateT.run_mk, perRound first later (by omega)]
      cases step later heard[first] with
      | none => rfl
      | some out =>
        show ((List.mapM (fun round => (StateT.mk fun state => Prod.swap <$> roundOf round state :
            StateT (List (Val I.carrier)) Option Unit)) (List.range' (first + 1) rounds)).run
              [out] >>= fun pair => pure (() :: pair.1, pair.2)) =
          (fun last => (List.replicate (rounds + 1) (), [last])) <$>
            (heard.drop (first + 1)).foldlM step out
        rw [ih (first + 1) out (by omega)]
        cases (heard.drop (first + 1)).foldlM step out <;> rfl
  simp only [Local.decides, entryAt, entered, inScope, orEnd, counted, at?, carriedAt, valuesAt,
    claimed, pure_bind]
  rw [answeredBy_bind, rounds_map (fun {_} => answeredBy I answers) (fun _ => answeredBy_pure _)
    (fun x f => answeredBy_bind x f)]
  change (rounds count (ι := fun _ => Unit) (fun round state => roundOf round.val state)
    [claim]).bind (fun final => answeredBy I answers
      (pure (entry + 1, sequence :: final.1.reverse ++ values) : Process I _)) = _
  have reshape : ∀ result : Option (List (Val I.carrier) × ((_ : Fin count) → Unit)),
      result.bind (fun final => answeredBy I answers
        (pure (entry + 1, sequence :: final.1.reverse ++ values) : Process I _)) =
      ((fun result => (result.1, List.ofFn result.2)) <$> result).bind
        fun final => some (entry + 1, sequence :: final.1.reverse ++ values) := by
    intro result
    cases result <;> simp
  rw [reshape, rounds_eq_mapM count roundOf [claim], folded count 0 claim (by omega),
    List.drop_zero]
  cases heard.foldlM step claim <;> rfl

end

end Demonstrandum.Source
