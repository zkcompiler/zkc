module

public import Quod.Description.Tally
public import Demonstrandum.Source.Ties

/-!
# What a tally of a description says of its hearing

A property of a hearing after a tally that keeps the tally's rules (`Tells`) holds of the hearing
of every checked description whose tally has a value: at every reader of messages, at every
claim, through loops at any count of rounds, calls of linked children and branches
(`publicHearing_tells`), and so of the hearer that the compiler gives (`hearer_tells`).

The rules are one for each thing that a view hears or does: a value heard at a type, a coin drawn
of a type, and the join of two arms. The rest is proved once, by an induction over the view of the
public verifiers and the tree of linked descriptions (`Quod.Datum.ResolvedDescription.tells`): a
computation in public, a told check and a call of a slot that performs nothing hear nothing; the
rounds of a loop are folded one after another (`kept_loop`); and a run that ends early is a
rejection, of which the property holds at every tally on the way, since a tally that is within what
the property bounds after a step is so before it (`Quod.Datum.ResolvedDescription.back`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type} {S α : Type}

/-- **What a tally says of a hearing**: a property of a hearing after a tally, kept by the
tally's rules. At a node that hears a type it holds where it holds after the tally of the type,
of a rejection and of every hearing that follows; at a coin alike; and after a join it holds
after each of the two. That it holds of a rejection is that the tally so far is within what the
property bounds, which goes back over a step. -/
structure Tells (t : Tally S) (read : Reader I Message)
    (P : S → Hearing Message (CoinTypeOf v) (CoinOf I) α → Prop) : Prop where
  hearBack : ∀ type s later, t.hear type s = some later → P later .reject → P s .reject
  drawBack : ∀ type s later, t.draw type s = some later → P later .reject → P s .reject
  hears : ∀ type s later (after : El I.carrier type → _), t.hear type s = some later →
    P later .reject → (∀ value, P later (after value)) →
      P s (.hear fun message => match read type message with
        | some value => after value
        | none => .reject)
  draws : ∀ (type : CoinTypeOf v) s later after, t.draw type.val s = some later →
    P later .reject → (∀ value, P later (after value)) → P s (.coin type after)
  joins : ∀ {first second joined} hearing, t.join first second = some joined →
    P joined hearing → P first hearing ∧ P second hearing

/-! ## The nodes -/

theorem sized_of_at? {naturals indices : List Nat} {size : Size} {value : Nat}
    (found : size.at? naturals indices = some value) :
    sized naturals indices size = .ok value := by
  simp [sized, found]

theorem mapM_sized_of_at? {naturals indices : List Nat} : {sizes : List Size} →
    {values : List Nat} → sizes.mapM (Size.at? naturals indices) = some values →
    sizes.mapM (sized naturals indices) = .ok values
  | [], _, found => by cases found; rfl
  | size :: rest, values, found => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found
    obtain ⟨first, here, others, there, rfl⟩ := found
    simp only [List.mapM_cons, sized_of_at? here, mapM_sized_of_at? there]
    rfl

/-- What the node of an operation of no argument is: at its key, at the sizes and the types. -/
theorem nodeAt_spec {families : List (List Nat → GroundTy)} {naturals indices : List Nat}
    {key : OperationKey} {statics : StaticArgs} {operation : Operation I}
    (found : nodeAt families naturals indices key statics = some operation) :
    operation.declaration.key = key ∧
      statics.naturals.mapM (sized naturals indices) = .ok operation.naturals ∧
      operation.types = statics.families.map (·.eval naturals families indices) := by
  unfold nodeAt at found
  split at found
  · rename_i built
    cases found
    cases sizes : statics.naturals.mapM (sized naturals indices) with
    | error _ => simp only [sizes, bind, Except.bind] at built; cases built
    | ok sizes' =>
      simp only [sizes, bind, Except.bind] at built
      unfold Operation.ofValues at built
      split at built
      · cases built
      · rename_i declaration inScope
        split at built
        · split at built
          · cases built
            exact ⟨Vocabulary.operationInScope?_key inScope, rfl, rfl⟩
          · cases built
        · cases built
  · cases found

variable {t : Tally S} {read : Reader I Message}
  {P : S → Hearing Message (CoinTypeOf v) (CoinOf I) α → Prop}

/-- A node that hears a value of a type, and then what follows. -/
theorem Tells.heard (tells : Tells t read P) {operation : Operation I}
    (hears : Core.hearsValue operation.declaration.key = true) {s later : S}
    (after : El I.carrier operation.reply → Hearing Message (CoinTypeOf v) (CoinOf I) α)
    (step : t.hear operation.reply s = some later) (good : P later .reject)
    (rest : ∀ value, P later (after value)) :
    P s (hearingAtBy I read operation after) := by
  unfold hearingAtBy
  rw [ite_eq_left hears]
  have whole := tells.hears _ _ _ after step good rest
  refine Eq.mp (congrArg (P s) (congrArg Hearing.hear (funext fun message => ?_))) whole
  cases read operation.reply message <;> rfl

/-- The step that hears a plain value. -/
theorem Tells.hear (tells : Tells t read P) (environment : Environment I)
    (naturals indices : List Nat) (held : List (Val I.carrier)) (type : Ty) {s later : S}
    (step : t.hear (type.eval naturals environment.families indices) s = some later)
    (good : P later .reject)
    (rest : Val I.carrier → Process I α)
    (follows : ∀ value, P later (hearingOfBy I read (rest value))) :
    P s (hearingOfBy I read
      (evalOperation I environment naturals indices held Core.receive.key ⟨[], [type]⟩ [] >>=
        rest)) := by
  rw [hearing_node]
  split
  · rename_i operation found
    obtain ⟨key, -, types⟩ := nodeAt_spec found
    obtain ⟨declaration, sizes, types', admitted, arguments⟩ := operation
    have same := declaration_of_key Core.receive declaration sizes types' admitted rfl
      (by simp only at key; simp [key])
    subst same
    dsimp only at types
    subst types
    exact tells.heard (by rfl) _ step good fun _ => follows _
  · exact tells.hearBack _ _ _ step good

/-- The step that hears a handle. -/
theorem Tells.hearHandle (tells : Tells t read P) (environment : Environment I)
    (naturals indices : List Nat) (held : List (Val I.carrier)) (kind : Key)
    (statics : StaticArgs) {sizes : List Nat}
    (sizing : statics.naturals.mapM (sized naturals indices) = .ok sizes) {s later : S}
    (step : t.hear (.handle kind sizes
      (statics.families.map (·.eval naturals environment.families indices))) s = some later)
    (good : P later .reject)
    (rest : Val I.carrier → Process I α)
    (follows : ∀ value, P later (hearingOfBy I read (rest value))) :
    P s (hearingOfBy I read
      (evalOperation I environment naturals indices held (.ofKind kind .receive) statics [] >>=
        rest)) := by
  rw [hearing_node]
  split
  · rename_i operation found
    obtain ⟨key, sizes', types⟩ := nodeAt_spec found
    rw [sizing] at sizes'
    have reply := operation.receive_shape key
    refine tells.heard (by rw [key]; rfl) _ ?_ good fun _ => follows _
    rw [reply, types, ← Except.ok.inj sizes']
    exact step
  · exact tells.hearBack _ _ _ step good

/-- The step that draws a coin. -/
theorem Tells.draw (tells : Tells t read P) (environment : Environment I)
    (naturals indices : List Nat) (held : List (Val I.carrier)) (type : Ty) {s later : S}
    (step : t.draw (type.eval naturals environment.families indices) s = some later)
    (good : P later .reject)
    (rest : Val I.carrier → Process I α)
    (follows : ∀ value, P later (hearingOfBy I read (rest value))) :
    P s (hearingOfBy I read
      (evalOperation I environment naturals indices held Core.coin.key ⟨[], [type]⟩ [] >>=
        rest)) := by
  rw [hearing_node]
  split
  · rename_i operation found
    obtain ⟨key, -, types⟩ := nodeAt_spec found
    obtain ⟨declaration, sizes, types', admitted, arguments⟩ := operation
    have same := declaration_of_key Core.coin declaration sizes types' admitted rfl
      (by simp only at key; simp [key])
    subst same
    dsimp only at types
    subst types
    exact tells.draws _ _ _ _ step good fun _ => follows _
  · exact tells.drawBack _ _ _ step good

/-- An end with no operation, and then what follows. -/
theorem kept_orEnd {β : Type} (outcome : Except Ending β) {s : S} (good : P s .reject)
    (rest : β → Process I α) (follows : ∀ value, P s (hearingOfBy I read (rest value))) :
    P s (hearingOfBy I read (orEnd outcome >>= rest)) := by
  cases outcome with
  | ok value =>
    rw [show (Demonstrandum.orEnd (.ok value) : Process I β) = pure value from rfl, pure_bind]
    exact follows value
  | error which =>
    rw [show (Demonstrandum.orEnd (.error which) : Process I β) = exit which from rfl, exit_bind,
      hearingOfBy_exit]
    exact good

theorem kept_exit {β : Type} (which : Ending) {s : S} (good : P s .reject)
    (rest : β → Process I α) :
    P s (hearingOfBy I read (Demonstrandum.exit which >>= rest)) := by
  rw [exit_bind, hearingOfBy_exit]
  exact good

/-- A run that ends with a fault where a condition fails. -/
theorem kept_guarded {β : Type} {condition : Prop} [Decidable condition]
    {process : Process I β} {s : S} (good : P s .reject) {rest : β → Process I α}
    (holds : condition → P s (hearingOfBy I read (process >>= rest))) :
    P s (hearingOfBy I read
      ((if condition then process else Demonstrandum.exit .fault) >>= rest)) := by
  by_cases held : condition
  · rw [ite_eq_left held]; exact holds held
  · rw [ite_eq_right held]; exact kept_exit _ good _

/-! ## Back over the tally -/

/-- Folding over a list goes back, where each step does. -/
theorem foldlM_back {β : Type} {fold : S → β → Option S} {Good : S → Prop}
    (each : ∀ s item later, fold s item = some later → Good later → Good s) :
    (items : List β) → (s last : S) → items.foldlM fold s = some last → Good last → Good s
  | [], _, _, folded, good => by cases folded; exact good
  | item :: rest, s, last, folded, good => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at folded
    obtain ⟨middle, here, there⟩ := folded
    exact each _ _ _ here (foldlM_back each rest middle last there good)

variable {place : TallyPlace S} {run : LocalPlace I}

/-- The children of a place go back over their tallies. -/
def ChildrenBack (P : S → Hearing Message (CoinTypeOf v) (CoinOf I) α → Prop)
    (children : List (ChildTally S)) : Prop :=
  ∀ (protocol : Nat) (child : ChildTally S), children[protocol]? = some child →
    ∀ sizes s later, child.tally sizes s = some later → P later .reject → P s .reject

mutual

/-- A step goes back over its tally. -/
theorem Local.back (tells : Tells t read P) (below : ChildrenBack P place.children) :
    (step : Local) → (indices : List Nat) → (s later : S) →
    step.tally t place indices s = some later → P later .reject → P s .reject
  | .hear _, _, _, _, step, good | .draw _, _, _, _, step, good => by
    first | exact tells.hearBack _ _ _ step good | exact tells.drawBack _ _ _ step good
  | .hearHandle kind statics, indices, s, later, step, good => by
    simp only [Local.tally, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
    obtain ⟨_, _, step⟩ := step
    exact tells.hearBack _ _ _ step good
  | .shared (.compute _ _), _, _, _, step, good | .check _ _ _, _, _, _, step, good => by
    cases step; exact good
  | .shared (.call _ slot _ _), _, _, _, step, good => by
    simp only [Local.tally] at step
    split at step
    · cases step; exact good
    · cases step
  | .branch _ _ _ _ arms, indices, s, later, step, good =>
    LocalBlock.backArms tells below arms indices s later step good
  | .loop bound _ _ (.mk body _), indices, s, later, step, good => by
    simp only [Local.tally, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
    obtain ⟨count, _, folded⟩ := step
    exact foldlM_back (Good := fun s => P s .reject)
      (fun s round later step good => Local.backAll tells below body _ s later step good)
      _ s later folded good
  | .invoke protocol naturals players _ _ _ _ _ _, indices, s, later, step, good => by
    simp only [Local.tally, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
    obtain ⟨child, linked, sizes, _, step⟩ := step
    split at step
    · exact below _ _ linked _ _ _ step good
    · cases step
  | .given _, _, _, _, step, _ | .say _ _, _, _, _, step, _
  | .sayHandle _ _ _, _, _, _, step, _ | .sendTo _ _ _ _, _, _, _, step, _
  | .receiveFrom _ _ _, _, _, _, step, _ | .pass _, _, _, _, step, _
  | .own _, _, _, _, step, _ | .perform _ _ _ _, _, _, _, step, _ => by cases step
termination_by structural step => step

/-- Steps in order go back over their tally. -/
theorem Local.backAll (tells : Tells t read P) (below : ChildrenBack P place.children) :
    (steps : List Local) → (indices : List Nat) → (s later : S) →
    Local.tallies t place steps indices s = some later → P later .reject → P s .reject
  | [], _, _, _, step, good => by cases step; exact good
  | step :: others, indices, s, later, folded, good => by
    simp only [Local.tallies, Option.bind_eq_bind, Option.bind_eq_some_iff] at folded
    obtain ⟨middle, here, there⟩ := folded
    exact Local.back tells below step indices s middle here
      (Local.backAll tells below others indices middle later there good)
termination_by structural steps => steps

/-- The arms of a branch go back over their tally. -/
theorem LocalBlock.backArms (tells : Tells t read P) (below : ChildrenBack P place.children) :
    (arms : List LocalBlock) → (indices : List Nat) → (s later : S) →
    LocalBlock.tallyArms t place arms indices s = some later → P later .reject → P s .reject
  | [], _, _, _, step, good => by cases step; exact good
  | [.mk steps _], indices, s, later, step, good =>
    Local.backAll tells below steps indices s later step good
  | .mk steps _ :: _ :: _, indices, s, later, step, good => by
    simp only [LocalBlock.tallyArms, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
    obtain ⟨first, here, others, there, joined⟩ := step
    exact Local.backAll tells below steps indices s first here (tells.joins _ joined good).1
termination_by structural arms => arms

end

mutual

/-- A linked description goes back over its tally. -/
theorem ResolvedDescription.back (tells : Tells t read P) :
    (root : ResolvedDescription) → (sizes : List Nat) → (s later : S) →
    root.tally t sizes s = some later → P later .reject → P s .reject
  | .mk source own families bindings slots packages protocols, sizes, s, later, folded, good => by
    simp only [ResolvedDescription.tally] at folded
    split at folded
    · split at folded
      · exact Local.backAll tells (childBack tells protocols _) _ _ s later folded good
      · cases folded
    · cases folded

/-- The linked children go back over their tallies. -/
theorem childBack (tells : Tells t read P) :
    (protocols : List (ResolvedDescription × List Size)) → (own : List Nat) →
    ChildrenBack P (childTallies t own protocols)
  | [], _, _, _, linked, _, _, _, _, _ => by simp [childTallies] at linked
  | (described, _) :: _, own, 0, child, linked, sizes, s, later, folded, good => by
    simp only [childTallies, List.getElem?_cons_zero, Option.some.injEq] at linked
    subst linked
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at folded
    obtain ⟨_, _, folded⟩ := folded
    exact ResolvedDescription.back tells described _ s later folded good
  | (_, _) :: others, own, protocol + 1, child, linked, sizes, s, later, folded, good => by
    simp only [childTallies, List.getElem?_cons_succ] at linked
    exact childBack tells others own protocol child linked sizes s later folded good

end

/-! ## The rounds of a loop -/

/-- The rounds of a loop, where the tally is folded over them. -/
theorem tells_rounds {σ B : Type} (body : Nat → σ → Process I (σ × B)) (fold : S → Nat → Option S)
    (back : ∀ s round later, fold s round = some later → P later .reject → P s .reject)
    (each : ∀ round state s later (rest : σ × B → Process I α), fold s round = some later →
      P later .reject → (∀ out, P later (hearingOfBy I read (rest out))) →
        P s (hearingOfBy I read (body round state >>= rest))) :
    (count first : Nat) → (state : σ) → (s last : S) →
    (List.range' first count).foldlM fold s = some last → P last .reject →
    (rest : σ × List B → Process I α) →
    (∀ out, P last (hearingOfBy I read (rest out))) →
    P s (hearingOfBy I read (roundsFrom body count first state >>= rest))
  | 0, _, _, _, _, folded, _, _, follows => by
    cases folded
    simp only [roundsFrom, pure_bind]
    exact follows _
  | count + 1, first, state, s, last, folded, good, rest, follows => by
    simp only [List.range'_succ, List.foldlM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at folded
    obtain ⟨middle, here, there⟩ := folded
    simp only [roundsFrom, bind_assoc, bind_map_left]
    exact each first state s middle _ here
      (foldlM_back (Good := fun s => P s .reject) back _ middle last there good) fun out =>
      tells_rounds body fold back each count (first + 1) out.1 middle last there good _
        fun _ => follows _

/-- **The interpreter's loop**, where the tally is folded over its rounds. -/
theorem kept_loop {σ B : Type} (count : Nat)
    (body : Fin count → σ → Process I (σ × B)) (fold : S → Nat → Option S)
    (back : ∀ s round later, fold s round = some later → P later .reject → P s .reject)
    (each : ∀ (round : Fin count) state s later (rest : σ × B → Process I α),
      fold s round.val = some later → P later .reject →
      (∀ out, P later (hearingOfBy I read (rest out))) →
        P s (hearingOfBy I read (body round state >>= rest)))
    (state : σ) (s last : S) (folded : (List.range count).foldlM fold s = some last)
    (good : P last .reject) (rest : σ × (Fin count → B) → Process I α)
    (follows : ∀ out, P last (hearingOfBy I read (rest out))) :
    P s (hearingOfBy I read (rounds count (ι := fun _ => B) body state >>= rest)) := by
  let whole : Nat → σ → Process I (σ × B) := fun round state =>
    if inside : round < count then body ⟨round, inside⟩ state else Demonstrandum.exit .fault
  let after : σ × List B → Process I α := fun out =>
    if full : out.2.length = count then rest (out.1, fun place => out.2.get (place.cast full.symm))
    else Demonstrandum.exit .fault
  have same : (rounds count (ι := fun _ => B) body state >>= rest) =
      rounds count (ι := fun _ => B) (fun round state => whole round.val state) state >>=
        fun result => after (result.1, List.ofFn result.2) := by
    have bodies : (fun (round : Fin count) state => whole round.val state) = body := by
      funext round state
      simp only [whole, round.isLt, dite_true]
    rw [bodies]
    refine congrArg _ (funext fun result => ?_)
    simp only [after, List.length_ofFn, dite_true]
    refine congrArg rest (Prod.ext rfl (funext fun place => ?_))
    simp
  rw [same, rounds_bind]
  refine tells_rounds whole fold back ?_ count 0 state s last
    (by rwa [List.range_eq_range'] at folded) good after ?_
  · intro round state s later rest step good follows
    by_cases inside : round < count
    · simp only [whole, inside, dite_true]
      exact each ⟨round, inside⟩ state s later rest step good follows
    · simp only [whole, inside, dite_false]
      exact kept_exit _ (back _ _ _ step good) _
  · intro out
    by_cases full : out.2.length = count
    · simp only [after, full, dite_true]
      exact follows _
    · simp only [after, full, dite_false]
      have ended := kept_exit (β := α) (I := I) (read := read) .fault good pure
      rwa [bind_pure] at ended

/-! ## The steps of a view -/

/-- What a tally's place says of the place of a run: the same naturals and families, slots that
perform nothing where it says so, and children that keep the property as their tallies say. -/
structure PlaceTold (read : Reader I Message)
    (P : S → Hearing Message (CoinTypeOf v) (CoinOf I) α → Prop) (place : TallyPlace S)
    (run : LocalPlace I) : Prop where
  naturals : place.naturals = run.naturals
  families : place.families = run.environment.families
  quiet : ∀ slot : Nat, place.quiet[slot]? = some true →
    ∀ filler : Meaning I, run.environment.slots[slot]? = some filler →
      ∀ (naturals : List Nat) (values : List (Val I.carrier)),
        ∃ outcome, filler naturals values = orEnd outcome
  below : ChildrenBack P place.children
  child : ∀ (protocol : Nat) (child : ChildTally S), place.children[protocol]? = some child →
    ∀ players, groupBelow place.group players = child.verifiers →
    ∀ filler : Meaning I, run.child protocol players = some filler →
    ∀ (sizes addresses : List Nat) (values : List (Val I.carrier)) (s later : S)
      (rest : Val I.carrier → Process I α),
      child.tally sizes s = some later → P later .reject →
      (∀ out, P later (hearingOfBy I read (rest out))) →
        P s (hearingOfBy I read (filler (sizes ++ addresses) values >>= rest))

/-- A call of a slot, and then what follows, from what fills the slot. -/
theorem kept_call (environment : Environment I)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (position : Nat)
    (static : List Size) (arguments : List Nat) {s : S} (good : P s .reject)
    (rest : Val I.carrier → Process I α)
    (each : ∀ callee sizes found, environment.slots[position]? = some callee →
      static.mapM (sized naturals indices) = .ok sizes →
      P s (hearingOfBy I read (callee sizes found >>= rest))) :
    P s (hearingOfBy I read
      (callMeaning environment naturals indices values position static arguments >>= rest)) := by
  unfold callMeaning
  split
  · rename_i callee sizes found same
    cases slot : environment.slots[position]? with
    | none => simp [slot, inScope, bind, Except.bind] at same
    | some filler =>
      cases sizing : static.mapM (sized naturals indices) with
      | error _ => simp [slot, sizing, inScope, bind, Except.bind] at same
      | ok given =>
        cases held : valuesAt values arguments with
        | none => simp [slot, sizing, held, inScope, bind, Except.bind] at same
        | some items =>
          simp only [slot, sizing, held, inScope, bind, Except.bind, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at same
          obtain ⟨rfl, rfl, rfl⟩ := same
          exact each _ _ _ slot sizing
  · exact kept_exit _ good _

mutual

/-- **A step keeps what the tally says**: where the property holds of all that follows after
the tally of the step, it holds of the step and what follows. -/
theorem Local.tells (tells : Tells t read P) (told : PlaceTold read P place run) :
    (step : Local) → (indices : List Nat) → (held : List (Val I.carrier)) → (s later : S) →
    step.tally t place indices s = some later → P later .reject →
    (rest : Held I → Process I α) →
    (∀ out, P later (hearingOfBy I read (rest out))) →
    P s (hearingOfBy I read (step.run run indices held >>= rest))
  | .hear type, indices, held, s, later, step, good, rest, follows => by
    simp only [Local.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    simp only [Local.tally, told.naturals, told.families] at step
    exact tells.hear _ _ _ _ _ step good _ fun _ => follows _
  | .hearHandle kind statics, indices, held, s, later, step, good, rest, follows => by
    simp only [Local.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    simp only [Local.tally, told.naturals, told.families, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at step
    obtain ⟨sizes, sizing, step⟩ := step
    exact tells.hearHandle _ _ _ _ _ _ (mapM_sized_of_at? sizing) step good _ fun _ => follows _
  | .draw type, indices, held, s, later, step, good, rest, follows => by
    simp only [Local.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    simp only [Local.tally, told.naturals, told.families] at step
    exact tells.draw _ _ _ _ _ step good _ fun _ => follows _
  | .shared (.compute _ _), indices, held, s, later, step, good, rest, follows => by
    cases step
    simp only [Local.run, LocalPlace.action, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    exact kept_orEnd _ good _ fun _ => follows _
  | .shared (.call _ slot _ _), indices, held, s, later, step, good, rest, follows => by
    simp only [Local.tally] at step
    split at step
    · rename_i silent
      cases step
      simp only [Local.run, LocalPlace.action, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      refine kept_call _ _ _ _ _ _ _ good _ fun callee sizes found slotted _ => ?_
      obtain ⟨outcome, same⟩ := told.quiet _ silent _ slotted sizes found
      rw [same]
      exact kept_orEnd _ good _ fun _ => follows _
    · cases step
  | .check _ _ _, indices, held, s, later, step, good, rest, follows => by
    cases step
    simp only [Local.run, pure_bind]
    exact follows _
  | .branch form subject amongEveryone results arms, indices, held, s, later, step, good, rest,
      follows => by
    simp only [Local.tally] at step
    simp only [Local.run, bind_assoc]
    rw [branchMeaning_selected]
    split
    · refine LocalBlock.tellsArms tells told arms amongEveryone _ _ _ _ s later step good _
        fun yielded => ?_
      refine kept_orEnd _ good _ fun parts => ?_
      split
      · simp only [pure_bind]; exact follows _
      · simp only [pure_bind]; exact follows _
      · exact kept_exit _ good _
    · exact kept_exit _ (LocalBlock.backArms tells told.below arms indices s later step good) _
  | .loop bound carried over (.mk steps positions), indices, held, s, later, step, good, rest,
      follows => by
    have start := Local.back tells told.below _ indices s later step good
    simp only [Local.tally, told.naturals, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
    obtain ⟨count, counted, folded⟩ := step
    simp only [Local.run, bind_assoc]
    refine kept_orEnd _ start _ fun initial => ?_
    dsimp only [loopMeaning, loopRounds]
    split
    · rename_i first count' read' same
      have here : count' = count := by
        have sizing := sized_of_at? counted
        simp only [inScope, sizing, bind, Except.bind, pure, Except.pure] at same
        repeat' split at same
        all_goals first | (cases same; rfl) | cases same
      subst here
      rw [bind_map_left]
      refine kept_loop count' _ (fun before round => Local.tallies t place steps
          (round :: (count' - round - 1) :: indices) before)
        (fun s round later step good => Local.backAll tells told.below steps _ s later step good)
        ?_ first s later folded good _ fun out => kept_orEnd _ good _ fun _ => follows _
      intro round state s later rest step good follows
      have start := Local.backAll tells told.below steps _ s later step good
      split
      · simp only [bind_assoc]
        refine kept_orEnd _ start _ fun current => ?_
        refine Local.tellsAll tells told steps _ _ s later step good _ fun inner => ?_
        simp only [map_eq_bind_pure_comp, bind_assoc]
        refine kept_orEnd _ good _ fun next => ?_
        simp only [Function.comp_apply, pure_bind]
        exact follows _
      · exact kept_exit _ start _
    · exact kept_exit _ start _
  | .invoke protocol naturals players claim witnesses _ _ _ results, indices, held, s, later,
      step, good, rest, follows => by
    have start := Local.back tells told.below _ indices s later step good
    simp only [Local.tally, told.naturals, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
    obtain ⟨child, linked, sizes, sizing, step⟩ := step
    split at step
    · rename_i below
      simp only [Local.run, LocalPlace.call, bind_assoc]
      split
      · rename_i chosen _
        refine kept_call _ _ _ _ _ _ _ start _ fun callee given found slotted given' => ?_
        cases filled : run.child protocol players with
        | none => simp [filled] at slotted
        | some filler =>
          simp only [filled, Option.toList_some, List.getElem?_cons_zero, Option.some.injEq]
            at slotted
          subst slotted
          rw [List.mapM_append, mapM_sized_of_at? sizing, sized_literals] at given'
          simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at given'
          subst given'
          exact told.child _ _ linked _ below _ filled _ _ _ _ _ _ step good fun _ =>
            kept_orEnd _ good _ fun _ => follows _
      · exact kept_exit _ start _
    · cases step
  | .given _, _, _, _, _, step, _, _, _ | .say _ _, _, _, _, _, step, _, _, _
  | .sayHandle _ _ _, _, _, _, _, step, _, _, _ | .sendTo _ _ _ _, _, _, _, _, step, _, _, _
  | .receiveFrom _ _ _, _, _, _, _, step, _, _, _ | .pass _, _, _, _, _, step, _, _, _
  | .own _, _, _, _, _, step, _, _, _ | .perform _ _ _ _, _, _, _, _, step, _, _, _ => by
    cases step
termination_by structural step => step

/-- Steps in order keep what the tally says. -/
theorem Local.tellsAll (tells : Tells t read P) (told : PlaceTold read P place run) :
    (steps : List Local) → (indices : List Nat) → (held : List (Val I.carrier)) →
    (s later : S) → Local.tallies t place steps indices s = some later → P later .reject →
    (rest : Held I → Process I α) → (∀ out, P later (hearingOfBy I read (rest out))) →
    P s (hearingOfBy I read (Local.runs run steps indices held >>= rest))
  | [], _, _, _, _, step, _, rest, follows => by
    cases step
    simp only [Local.runs, pure_bind]
    exact follows _
  | step :: others, indices, held, s, later, folded, good, rest, follows => by
    simp only [Local.tallies, Option.bind_eq_bind, Option.bind_eq_some_iff] at folded
    obtain ⟨middle, here, there⟩ := folded
    simp only [Local.runs, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    exact Local.tells tells told step indices held s middle here
      (Local.backAll tells told.below others indices middle later there good) _ fun _ =>
      Local.tellsAll tells told others indices _ middle later there good _ fun _ => follows _
termination_by structural steps => steps

/-- An arm of a branch keeps what the tally of the branch says. -/
theorem LocalBlock.tellsArms (tells : Tells t read P) (told : PlaceTold read P place run) :
    (arms : List LocalBlock) → (amongEveryone : Bool) → (index position : Nat) →
    (indices : List Nat) → (held : List (Val I.carrier)) → (s later : S) →
    LocalBlock.tallyArms t place arms indices s = some later → P later .reject →
    (rest : Val I.carrier → Process I α) → (∀ out, P later (hearingOfBy I read (rest out))) →
    P s (hearingOfBy I read
      (LocalBlock.runArm run amongEveryone arms index position indices held >>= rest))
  | [], _, _, _, _, _, _, _, step, good, _, _ => by
    cases step
    simp only [LocalBlock.runArm]
    exact kept_exit _ good _
  | [.mk steps positions], amongEveryone, index, 0, indices, held, s, later, step, good, rest,
      follows => by
    simp only [LocalBlock.tallyArms] at step
    simp only [LocalBlock.runArm, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    exact Local.tellsAll tells told steps indices held s later step good _ fun _ =>
      kept_orEnd _ good _ fun _ => follows _
  | [.mk steps _], _, _, _ + 1, indices, _, s, later, step, good, _, _ => by
    simp only [LocalBlock.runArm]
    exact kept_exit _ (Local.backAll tells told.below steps indices s later step good) _
  | .mk steps positions :: next :: arms, amongEveryone, index, position, indices, held, s, later,
      step, good, rest, follows => by
    simp only [LocalBlock.tallyArms, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
    obtain ⟨first, here, others, there, joined⟩ := step
    have both := tells.joins _ joined good
    cases position with
    | zero =>
      simp only [LocalBlock.runArm, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact Local.tellsAll tells told steps indices held s first here both.1 _ fun _ =>
        kept_orEnd _ both.1 _ fun _ => (tells.joins _ joined (follows _)).1
    | succ position =>
      simp only [LocalBlock.runArm]
      exact LocalBlock.tellsArms tells told (next :: arms) amongEveryone (index + 1) position
        indices held s others there both.2 _ fun _ => (tells.joins _ joined (follows _)).2
termination_by structural arms => arms

end

/-! ## The whole description -/

/-- A view keeps what its tally says, and then what follows. -/
theorem View.tells (tells : Tells t read P) (told : PlaceTold read P place run) (view : View)
    (values : List (Val I.carrier)) (s later : S)
    (folded : Local.tallies t place view.body.steps [] s = some later)
    (good : P later .reject) (rest : Val I.carrier → Process I α)
    (follows : ∀ out, P later (hearingOfBy I read (rest out))) :
    P s (hearingOfBy I read (view.run run values >>= rest)) := by
  unfold View.run
  simp only [bind_assoc]
  refine Local.tellsAll tells told view.body.steps [] _ s later folded good _ fun last => ?_
  split
  · exact kept_exit _ good _
  · exact kept_orEnd _ good _ fun _ => follows _

/-- What fills a slot of checked code performs nothing where its interface has no key. -/
theorem quiet_slots {own : List Nat} : {slots : List (Resolved × List Size)} →
    checkedAll v false slots = true → (slot : Nat) →
    (slots.map (·.1.signature.interface.keys.isEmpty))[slot]? = some true →
    ∀ filler, (meanings I own slots)[slot]? = some filler →
      ∀ (naturals : List Nat) (values : List (Val I.carrier)),
        ∃ outcome, filler naturals values = orEnd outcome
  | [], _, slot, silent, _, _, _, _ => by simp at silent
  | (code, leading) :: rest, checks, 0, silent, filler, filled, naturals, values => by
    simp only [checkedAll, Bool.and_eq_true] at checks
    simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq, List.isEmpty_iff]
      at silent
    simp only [meanings_cons, List.getElem?_cons_zero, Option.some.injEq] at filled
    subst filled
    dsimp only
    split
    · rename_i sizes _
      have only := Effects.of_checked I false code checks.1 (sizes ++ naturals) values
      rw [silent] at only
      exact Effects.orEnd_of_only only
    · rename_i which _
      exact ⟨.error which, rfl⟩
  | (code, leading) :: rest, checks, slot + 1, silent, filler, filled, naturals, values => by
    simp only [checkedAll, Bool.and_eq_true] at checks
    simp only [List.map_cons, List.getElem?_cons_succ] at silent
    simp only [meanings_cons, List.getElem?_cons_succ] at filled
    exact quiet_slots checks.2 slot silent filler filled naturals values

mutual

/-- **The one theorem**: the run of the public verifiers of a checked description keeps what the
description's tally says, at every addresses and values. -/
theorem ResolvedDescription.tells (tells : Tells t read P) :
    (root : ResolvedDescription) → root.checked v = true →
    (sizes addresses : List Nat) → (values : List (Val I.carrier)) → (s later : S) →
    root.tally t sizes s = some later → P later .reject →
    (rest : Val I.carrier → Process I α) →
    (∀ out, P later (hearingOfBy I read (rest out))) →
    P s (hearingOfBy I read
      (root.run I root.source.signature.verifiers (sizes ++ addresses) values >>= rest))
  | .mk source own families bindings slots packages protocols, checks, sizes, addresses, values,
      s, later, folded, good, rest, follows => by
    have start := ResolvedDescription.back tells _ sizes s later folded good
    simp only [ResolvedDescription.checked, Bool.and_eq_true] at checks
    simp only [ResolvedDescription.tally] at folded
    split at folded
    · rename_i enough
      obtain ⟨enough, exact⟩ := enough
      simp only [ResolvedDescription.source, ResolvedDescription.run]
      split at folded
      · rename_i view viewed
        rw [viewed]
        dsimp only
        have taken : (sizes ++ addresses).take own = sizes.take own :=
          List.take_append_of_le_length enough
        have dropped : (sizes ++ addresses).drop own = sizes.drop own ++ addresses :=
          List.drop_append_of_le_length enough
        refine kept_guarded start fun _ => kept_guarded start fun _ => ?_
        · refine View.tells tells ⟨?_, ?_, ?_, childBack tells protocols _, ?_⟩ view values s
            later folded good rest follows
          · simp only [dropped]
            rw [← exact, List.take_left']
            rfl
          · simp only [taken]
          · simp only [taken]
            exact quiet_slots checks.1.1.1.1.2
          · simp only [taken]
            intro protocol child linked players below filler filled
            exact childTells tells protocols checks.2 (sizes.take own) _ child linked players
              source.signature.verifiers below filler filled
      · cases folded
    · cases folded

/-- The linked children keep what their tallies say. -/
theorem childTells (tells : Tells t read P) :
    (protocols : List (ResolvedDescription × List Size)) → checkedProtocols v protocols = true →
    (own : List Nat) → (protocol : Nat) → (child : ChildTally S) →
    (childTallies t own protocols)[protocol]? = some child →
    (players group : List Nat) → groupBelow group players = child.verifiers →
    (filler : Meaning I) → (protocolRuns I own protocols)[protocol]?.map
      (· (groupBelow group players)) = some filler →
    (sizes addresses : List Nat) → (values : List (Val I.carrier)) → (s later : S) →
    (rest : Val I.carrier → Process I α) → child.tally sizes s = some later → P later .reject →
    (∀ out, P later (hearingOfBy I read (rest out))) →
    P s (hearingOfBy I read (filler (sizes ++ addresses) values >>= rest))
  | [], _, _, _, _, linked, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [childTallies] at linked
  | (described, leading) :: others, checks, own, 0, child, linked, players, group, below, filler,
      filled, sizes, addresses, values, s, later, rest, folded, good, follows => by
    simp only [checkedProtocols, Bool.and_eq_true] at checks
    simp only [childTallies, List.getElem?_cons_zero, Option.some.injEq] at linked
    simp only [protocolRuns, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
      at filled
    subst linked filled
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at folded
    obtain ⟨leads, leading', folded⟩ := folded
    simp only [mapM_sized_of_at? leading']
    rw [below, ← List.append_assoc]
    exact ResolvedDescription.tells tells described checks.1 (leads ++ sizes) addresses values s
      later folded good rest follows
  | (_, _) :: others, checks, own, protocol + 1, child, linked, players, group, below, filler,
      filled, sizes, addresses, values, s, later, rest, folded, good, follows => by
    simp only [checkedProtocols, Bool.and_eq_true] at checks
    simp only [childTallies, List.getElem?_cons_succ] at linked
    simp only [protocolRuns, List.getElem?_cons_succ] at filled
    exact childTells tells others checks.2 own protocol child linked players group below filler
      filled sizes addresses values s later rest folded good follows

end

/-- **What a tally says of the hearing of a description**: the hearing of the public verifiers of
a checked description, at every reader and claim, has a property that keeps the tally's rules,
where it holds of every end after the description's tally. -/
theorem publicHearing_tells
    {P : S → Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) → Prop}
    (tells : Tells t read P) (root : ResolvedDescription) (checked : root.checked v = true)
    (sizes : List Nat) (claim : Val I.carrier) (s later : S)
    (folded : root.tally t sizes s = some later) (good : P later .reject)
    (ends : ∀ transcript, P later (.done transcript)) :
    P s (publicHearing I read root sizes claim) := by
  rw [publicHearing_eq, ← hearingOfBy_map, map_eq_bind_pure_comp]
  exact ResolvedDescription.tells tells root checked sizes _ _ s later folded good _ fun _ => ends _

/-- The same of the hearer that the compiler gives. No premise speaks of the number of sizes, for
`folded` settles it: a tally is none at another number than the description has naturals. -/
theorem hearer_tells {P : S → Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) → Prop}
    (tells : Tells t read P) {root : ResolvedDescription} (checked : root.checked v = true)
    {hearer : Resolved} (found : root.hearer? v = some hearer) {sizes : List Nat}
    (claim : Val I.carrier) (s later : S)
    (folded : root.tally t sizes s = some later) (good : P later .reject)
    (ends : ∀ transcript, P later (.done transcript)) :
    P s (hearingOfBy I read (meaning I hearer sizes [claim])) := by
  rw [hearing_code read found]
  exact publicHearing_tells tells root checked sizes claim s later folded good ends

end

end Demonstrandum.Source
