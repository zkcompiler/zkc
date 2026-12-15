module

public import Demonstrandum.Source.Compose
public import Demonstrandum.Theory.Compose.InsideSeq
public import Demonstrandum.Theory.Compose.Frame

/-!
# A block is an interaction between frames

A description's hearer and its decision are folds over its steps, each from what it holds. What
the hearer holds and what the decision holds is a frame (`Frame`): the values of each, the
latest first. A block (`Block`) is steps of the hearer and steps of the decision, and it is an
interaction between frames (`Block.interaction`): its hearing is the fold of the hearer's steps
from the hearer's values, with the entries heard as its transcript, and it accepts, with a
frame after, where the hearer's values after are the entries put in front of them and the
decision of its steps on the entries, from the decision's values, gives the decision's values
after, with what it asks answered by a function. The decision's values after an end at which
the decision gives none are the decision's values before (`Block.after`): the hearer goes on
from what it holds, and the decision is made at the end.

Three laws relate a description to its blocks:

- **two blocks in turn** (`Block.append_agree`): the block of two parts agrees with the sequence
  of the two blocks, at the frame after the first, where the first part's decision reads as
  many entries as its hearer hears (`Local.reads`); a first part whose decision reads more
  reads the second part's entries in the whole, and is refused in the sequence
  (`Block.append_not_agree` in the tests); followed by an interaction that hears only what the
  hearer holds, the head block splits off the same way (`Block.append_seq_agree`);
- **a call** (`Block.call_agreeAt`): the block of one call agrees, at a frame, with the linked
  child's interaction carried in the frame (`Interaction.inFrame`), its claim read off the
  frame, its transcript the one entry, its output and transcript put in the frame
  (`Frame.afterCall`), where the child's hearing at the claim read is the hearing of the call
  at the frame and the decision holds the same claim at its position. Where the hearer holds
  its claim, the claim is read off the hearer's values (`Block.call_agreeAt_held`); where it
  holds none, off the decision's, at a child whose hearing does not turn on the claim
  (`Block.call_agreeAt_unheard`). At a frame where the hearer's and the decision's claims are
  two values, the two do not agree (`Block.call_not_agreeAt` in the tests). Whatever the
  decision holds, the hearing of the call is in step with the child's where the hearer holds the
  claim (`Block.call_inStep_linked`), which is what an end at which a block accepts nothing
  needs;
- **a description** (`Exported.interaction_agree`): the interaction of a linked description
  agrees with the block of its whole body from the frame of its claim (`Block.enter`), its
  output read off the decision's values at the end (`Block.leave`).

A child's record carries into a frame by `Export.inFrame` and `Complete.inFrame`. What the laws
ask of a block of a description, that its parts align and that the hearer and the decision hold
a call's claim alike, is derived from the description's projections in
`Demonstrandum.Source.Erasure`.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- **A frame**: what the hearer holds and what the decision holds, the latest first. -/
structure Frame (carrier : Key → Type) where
  /-- The values that the hearer holds. -/
  hearer : List (Val carrier)
  /-- The values that the decision holds. -/
  decision : List (Val carrier)

/-- The frame of a claim: the claim alone, held by the hearer and by the decision. -/
def Frame.ofClaim {carrier : Key → Type} (claim : Val carrier) : Frame carrier :=
  ⟨[claim], [claim]⟩

/-- The frame after a call: the child's transcript put in front of what the hearer holds, and
the child's output and transcript in front of what the decision holds. -/
def Frame.afterCall {carrier : Key → Type} (frame : Frame carrier) (transcript output : Val carrier) :
    Frame carrier :=
  ⟨transcript :: frame.hearer, output :: transcript :: frame.decision⟩

/-- **A block**: steps of the hearer and steps of the decision. -/
structure Block where
  /-- The steps of the hearer. -/
  hears : List Hears
  /-- The steps of the decision. -/
  decides : List Local

/-- Two blocks in turn: the steps of each, the first's first. -/
def Block.append (first second : Block) : Block :=
  ⟨first.hears ++ second.hears, first.decides ++ second.decides⟩

/-- The entries of the transcript that a step of the decision reads: one where it hears, is
given or draws a value, at a branch, a loop and a call, and none at the rest. -/
def Local.entriesRead : Local → Nat
  | .hear _ | .draw _ | .given _ | .hearHandle _ _ => 1
  | .branch .. | .loop .. | .invoke .. => 1
  | _ => 0

/-- The entries of the transcript that steps of the decision read. -/
def Local.reads (steps : List Local) : Nat :=
  (steps.map Local.entriesRead).sum

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

/-! ## The block -/

variable (I) in
/-- **The interaction of a block** at a place of the hearer and a bench of the decision, at the
indices of the rounds that it is in: the hearer's steps from the hearer's values, the entries
heard its transcript; it accepts a frame after whose hearer's values are the entries put in
front, and whose decision's values are those that the decision of its steps, on the entries
and from the decision's values, gives, with what it asks answered by a function. -/
def Block.interaction (place : Place I Message) (bench : Bench I)
    (answers : QueryImpl (Asks I) Id) (indices : List Nat) (block : Block) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) (List (Val I.carrier))
      (Frame I.carrier) where
  hearing frame := (Hears.hearings place block.hears indices frame.hearer).map fun after =>
    (after.take block.hears.length).reverse
  accepts frame entries after :=
    after.hearer = entries.reverse ++ frame.hearer ∧
      (answeredBy I answers (Local.decidesAll bench block.decides indices (.tuple entries) 0
        frame.decision)).map Prod.snd = some after.decision

variable (I) in
/-- **The frame after a block**: the entries put in front of the hearer's values, and the
decision's values that the decision gives, or the decision's values before where it gives
none. -/
def Block.after (bench : Bench I) (answers : QueryImpl (Asks I) Id) (indices : List Nat)
    (block : Block) (frame : Frame I.carrier) (entries : List (Val I.carrier)) :
    Frame I.carrier :=
  ⟨entries.reverse ++ frame.hearer,
    ((answeredBy I answers (Local.decidesAll bench block.decides indices (.tuple entries) 0
      frame.decision)).map Prod.snd).getD frame.decision⟩

/-- The frame after a block is the frame that the block accepts, wherever it accepts one. -/
theorem Block.after_fixes (place : Place I Message) (bench : Bench I)
    (answers : QueryImpl (Asks I) Id) (indices : List Nat) (block : Block) :
    (Block.interaction I place bench answers indices block).Fixes
      (Block.after I bench answers indices block) := by
  rintro frame entries after ⟨hearer, decision⟩
  simp only [Block.after, decision, Option.getD_some, ← hearer]

/-- The hearing of a block reads only what the hearer holds. -/
theorem Block.hearing_hearer (place : Place I Message) (bench : Bench I)
    (answers : QueryImpl (Asks I) Id) (indices : List Nat) (block : Block)
    {frame other : Frame I.carrier} (same : frame.hearer = other.hearer) :
    (Block.interaction I place bench answers indices block).hearing frame =
      (Block.interaction I place bench answers indices block).hearing other := by
  simp only [Block.interaction, same]

/-- What the hearer holds after a block is the entries put in front, whatever the decision
gives. -/
theorem Block.after_hearer (bench : Bench I) (answers : QueryImpl (Asks I) Id)
    (indices : List Nat) (block : Block) (frame : Frame I.carrier)
    (entries : List (Val I.carrier)) :
    (Block.after I bench answers indices block frame entries).hearer =
      entries.reverse ++ frame.hearer :=
  rfl

/-! ## The hearer's values -/

/-- Every end of the hearing of a step of the hearer is the values before it with one value put
in front. -/
theorem Hears.hearingOne_ends (place : Place I Message) (step : Hears) (indices : List Nat)
    (values : List (Val I.carrier)) :
    Hearing.InStep (fun after other => other = after ∧ ∃ value, after = value :: values)
      (Hears.hearingOne place step indices values) (Hears.hearingOne place step indices values) := by
  have ends {Any : Type} (hearing : Hearing Message (CoinTypeOf v) (CoinOf I) Any)
      (put : Any → Val I.carrier) :
      Hearing.InStep (fun after other => other = after ∧ ∃ value, after = value :: values)
        (hearing.bind fun any => .done (put any :: values))
        (hearing.bind fun any => .done (put any :: values)) :=
    (Hearing.InStep.refl hearing).bind fun _ _ same => by
      subst same
      exact .done ⟨rfl, _, rfl⟩
  cases step with
  | hear type => exact ends _ id
  | hearHandle kind statics => exact ends _ id
  | draw type => exact ends _ id
  | branch form subject arms =>
    simp only [Hears.hearingOne]
    split
    · exact ends _ fun wire => .inject _ (.tuple wire)
    · exact .reject
  | loop bound body =>
    simp only [Hears.hearingOne]
    split
    · exact ends _ fun (result : Unit × (Fin _ → Val I.carrier)) => .sequence (Array.ofFn result.2)
    · exact .reject
  | call protocol naturals players claim transcript =>
    simp only [Hears.hearingOne]
    split
    · exact ends _ id
    · exact .reject

/-- Every end of the hearing of steps of the hearer is the values before them with one value
per step put in front. -/
theorem Hears.hearings_ends (place : Place I Message) (steps : List Hears) (indices : List Nat)
    (values : List (Val I.carrier)) :
    Hearing.InStep (fun after other => other = after ∧
        ∃ heard, after = heard ++ values ∧ heard.length = steps.length)
      (Hears.hearings place steps indices values) (Hears.hearings place steps indices values) := by
  induction steps generalizing values with
  | nil => exact .done ⟨rfl, [], rfl, rfl⟩
  | cons step rest inner =>
    simp only [Hears.hearings]
    refine (Hears.hearingOne_ends place step indices values).bind
      fun after other ⟨same, value, put⟩ => ?_
    subst same put
    exact (inner (value :: values)).weaken fun _ _ ⟨same, heard, put, length⟩ =>
      ⟨same, heard ++ [value], by simp [put], by simp [length]⟩

/-- The hearing of two runs of steps in turn: the second from the values after the first. -/
theorem Hears.hearings_append (place : Place I Message) (first second : List Hears)
    (indices : List Nat) (values : List (Val I.carrier)) :
    Hears.hearings place (first ++ second) indices values =
      (Hears.hearings place first indices values).bind fun after =>
        Hears.hearings place second indices after := by
  induction first generalizing values with
  | nil => rfl
  | cons step rest inner =>
    simp only [List.cons_append, Hears.hearings, Hearing.bind_assoc]
    congr 1
    funext after
    exact inner after

/-- A block hears one entry per step of its hearer, at every end that a path reaches. -/
theorem Block.entries_length [DecidableEq (CoinTypeOf v)] (place : Place I Message)
    (bench : Bench I) (answers : QueryImpl (Asks I) Id) (indices : List Nat) (block : Block)
    (frame : Frame I.carrier) {path : Path Message (CoinTypeOf v) (CoinOf I)}
    {entries : List (Val I.carrier)}
    (reached : ((Block.interaction I place bench answers indices block).hearing frame).advance
      path = some (.done entries)) :
    entries.length = block.hears.length := by
  have ends := ((Hears.hearings_ends place block.hears indices frame.hearer).map
    (joined := fun _ entries => entries.length = block.hears.length)
    (change := fun after => (after.take block.hears.length).reverse)
    (changeOther := fun after => (after.take block.hears.length).reverse)
    fun _ _ ⟨same, heard, put, length⟩ => by
      subst same put
      rw [← length, List.take_left, List.length_reverse])
  obtain ⟨_, _, holds⟩ := ends.endAt path reached
  exact holds

/-! ## The decision's values -/

theorem map_exit {α β : Type} (change : α → β) (which : Ending) :
    change <$> (exit which : Process I α) = exit which := by
  rw [map_eq_bind_pure_comp, exit_bind]

/-- A step of the decision ends at the entry after those that it reads. -/
theorem Local.decides_entry (bench : Bench I) (step : Local) (indices : List Nat)
    (transcript : Val I.carrier) (entry : Nat) (values : List (Val I.carrier)) :
    (fun after => (entry + Local.entriesRead step, after.2)) <$>
        Local.decides bench step indices transcript entry values =
      Local.decides bench step indices transcript entry values := by
  cases step
  case loop bound carried over body =>
    cases body
    simp only [Local.decides, Local.entriesRead, map_bind, map_pure]
  all_goals simp only [Local.decides, Local.entriesRead, Functor.map_map, map_bind, map_pure,
    Nat.add_zero]
  case branch =>
    congr 1
    funext case
    split
    · split
      · simp only [map_bind, map_pure]
      · exact map_exit _ _
    · exact map_exit _ _
  case invoke =>
    congr 1
    funext child
    split
    · simp only [Functor.map_map]
    · exact map_exit _ _

/-- The entry at a position below the end of a transcript is the entry of the transcript with
more entries after. -/
theorem entryAt_append_left {items : List (Val I.carrier)} (more : List (Val I.carrier))
    {entry : Nat} (below : entry < items.length) :
    entryAt (I := I) (.tuple (items ++ more)) entry = entryAt (.tuple items) entry := by
  simp only [entryAt, List.getElem?_append_left below]

/-- The entry at a position after entries before is the entry of the transcript without them. -/
theorem entryAt_append_right (before items : List (Val I.carrier)) (entry : Nat) :
    entryAt (I := I) (.tuple (before ++ items)) (before.length + entry) =
      entryAt (.tuple items) entry := by
  simp only [entryAt, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A step of the decision reads no entry past those that it reads: on a transcript with more
entries after, it decides alike. -/
theorem Local.decides_window (bench : Bench I) (step : Local) (indices : List Nat)
    (items more : List (Val I.carrier)) (entry : Nat) (values : List (Val I.carrier))
    (within : entry + Local.entriesRead step ≤ items.length) :
    Local.decides bench step indices (.tuple (items ++ more)) entry values =
      Local.decides bench step indices (.tuple items) entry values := by
  cases step
  case loop bound carried over body =>
    cases body
    simp only [Local.entriesRead] at within
    simp only [Local.decides, entryAt_append_left more (show entry < items.length by omega)]
  all_goals simp only [Local.entriesRead] at within
  all_goals simp only [Local.decides]
  all_goals rw [entryAt_append_left more (by omega)]

/-- A step of the decision on a transcript with entries before, from the entry past them, is
the step on the transcript without them, its entry after past them. -/
theorem Local.decides_shift (bench : Bench I) (step : Local) (indices : List Nat)
    (before items : List (Val I.carrier)) (entry : Nat) (values : List (Val I.carrier)) :
    Local.decides bench step indices (.tuple (before ++ items)) (before.length + entry) values =
      (fun after => (before.length + after.1, after.2)) <$>
        Local.decides bench step indices (.tuple items) entry values := by
  cases step
  case loop bound carried over body =>
    cases body
    simp only [Local.decides, entryAt_append_right, map_bind, map_pure, Nat.add_assoc]
  all_goals simp only [Local.decides, entryAt_append_right, Functor.map_map, map_bind, map_pure,
    Nat.add_assoc]
  case branch =>
    congr 1
    funext case
    split
    · split
      · simp only [map_bind, map_pure]
      · exact (map_exit _ _).symm
    · exact (map_exit _ _).symm
  case invoke =>
    congr 1
    funext child
    split
    · simp only [Functor.map_map]
    · exact (map_exit _ _).symm

/-- The decision of two runs of steps in turn: the second from the entry and the values after
the first. -/
theorem Local.decidesAll_append (bench : Bench I) (first second : List Local) (indices : List Nat)
    (transcript : Val I.carrier) (entry : Nat) (values : List (Val I.carrier)) :
    Local.decidesAll bench (first ++ second) indices transcript entry values =
      Local.decidesAll bench first indices transcript entry values >>= fun after =>
        Local.decidesAll bench second indices transcript after.1 after.2 := by
  induction first generalizing entry values with
  | nil => simp [Local.decidesAll]
  | cons step rest inner =>
    simp only [List.cons_append, Local.decidesAll, bind_assoc]
    congr 1
    funext after
    exact inner _ _

/-- Steps of the decision end at the entry after those that they read. -/
theorem Local.decidesAll_entry (bench : Bench I) (steps : List Local) (indices : List Nat)
    (transcript : Val I.carrier) (entry : Nat) (values : List (Val I.carrier)) :
    (fun after => (entry + Local.reads steps, after.2)) <$>
        Local.decidesAll bench steps indices transcript entry values =
      Local.decidesAll bench steps indices transcript entry values := by
  induction steps generalizing entry values with
  | nil => simp [Local.decidesAll, Local.reads]
  | cons step rest inner =>
    simp only [Local.decidesAll]
    rw [← Local.decides_entry bench step indices transcript entry values]
    simp only [bind_map_left, map_bind]
    congr 1
    funext after
    conv_rhs => rw [← inner]
    simp only [Local.reads, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Steps of the decision read no entry past those that they read. -/
theorem Local.decidesAll_window (bench : Bench I) (steps : List Local) (indices : List Nat)
    (items more : List (Val I.carrier)) (entry : Nat) (values : List (Val I.carrier))
    (within : entry + Local.reads steps ≤ items.length) :
    Local.decidesAll bench steps indices (.tuple (items ++ more)) entry values =
      Local.decidesAll bench steps indices (.tuple items) entry values := by
  induction steps generalizing entry values with
  | nil => rfl
  | cons step rest inner =>
    simp only [Local.reads, List.map_cons, List.sum_cons] at within
    simp only [Local.decidesAll]
    rw [Local.decides_window bench step indices items more entry values (by omega),
      ← Local.decides_entry bench step indices (.tuple items) entry values]
    simp only [bind_map_left]
    congr 1
    funext after
    exact inner _ _ (by simp only [Local.reads]; omega)

/-- Steps of the decision on a transcript with entries before, from the entry past them, are
the steps on the transcript without them, their entry after past them. -/
theorem Local.decidesAll_shift (bench : Bench I) (steps : List Local) (indices : List Nat)
    (before items : List (Val I.carrier)) (entry : Nat) (values : List (Val I.carrier)) :
    Local.decidesAll bench steps indices (.tuple (before ++ items)) (before.length + entry) values =
      (fun after => (before.length + after.1, after.2)) <$>
        Local.decidesAll bench steps indices (.tuple items) entry values := by
  induction steps generalizing entry values with
  | nil => simp [Local.decidesAll]
  | cons step rest inner =>
    simp only [Local.decidesAll, Local.decides_shift, bind_map_left, map_bind]
    congr 1
    funext after
    exact inner after.1 after.2

/-! ## Two blocks in turn -/

section Append

variable (place : Place I Message) (bench : Bench I) (answers : QueryImpl (Asks I) Id)
  (indices : List Nat) (first second : Block)

/-- The hearing of two blocks in turn is in step with the sequence of the two blocks: the
entries of the whole are the first's then the second's. -/
theorem Block.append_hearing (frame : Frame I.carrier) :
    Hearing.InStep (fun whole (pair : List (Val I.carrier) × List (Val I.carrier)) =>
        whole = pair.1 ++ pair.2 ∧ pair.1.length = first.hears.length)
      ((Block.interaction I place bench answers indices (first.append second)).hearing frame)
      (((Block.interaction I place bench answers indices first).seq
        (Block.after I bench answers indices first)
        (Block.interaction I place bench answers indices second)).hearing frame) := by
  simp only [Block.interaction, Interaction.seq, Block.append, Block.after,
    Hears.hearings_append, Hearing.bind_map, Hearing.map_map]
  rw [Hearing.map_eq_bind, Hearing.bind_assoc]
  refine (Hears.hearings_ends place first.hears indices frame.hearer).bind
    fun after other ⟨same, heard, put, length⟩ => ?_
  subst same put
  have back : (List.take first.hears.length (heard ++ frame.hearer)).reverse.reverse ++
      frame.hearer = heard ++ frame.hearer := by
    rw [List.reverse_reverse, ← length, List.take_left]
  simp only [Function.comp_def, back]
  rw [Hearing.map_eq_bind]
  refine (Hears.hearings_ends place second.hears indices (heard ++ frame.hearer)).bind
    fun after other ⟨same, later, put, laterLength⟩ => ?_
  subst same put
  refine .done ⟨?_, ?_⟩
  · simp only [List.length_append, ← length, ← laterLength]
    rw [Nat.add_comm, ← List.length_append, ← List.append_assoc, List.take_left,
      List.append_assoc, List.take_left, List.take_left, List.reverse_append]
  · simp [← length]

/-- What two blocks in turn accept is what the sequence of the two blocks accepts, where the
first part's decision reads as many entries as its hearer hears. -/
theorem Block.append_accepts (aligned : Local.reads first.decides = first.hears.length)
    (frame : Frame I.carrier) (heard later : List (Val I.carrier))
    (length : heard.length = first.hears.length) (after : Frame I.carrier) :
    (Block.interaction I place bench answers indices (first.append second)).accepts frame
        (heard ++ later) after ↔
      ((Block.interaction I place bench answers indices first).seq
        (Block.after I bench answers indices first)
        (Block.interaction I place bench answers indices second)).accepts frame
          (heard, later) after := by
  have shifted := Local.decidesAll_shift bench second.decides indices heard later 0
  simp only [Nat.add_zero] at shifted
  simp only [Block.interaction, Interaction.seq, Block.after, Block.append,
    Local.decidesAll_append,
    Local.decidesAll_window bench first.decides indices heard later 0 frame.decision
      (by omega)]
  rw [← Local.decidesAll_entry bench first.decides indices (.tuple heard) 0 frame.decision]
  simp only [bind_map_left, Nat.zero_add, aligned, ← length, shifted, answeredBy_bind,
    answeredBy_map]
  rcases answeredBy I answers
    (Local.decidesAll bench first.decides indices (.tuple heard) 0 frame.decision) with
    _ | decided
  · simp
  · simp only [Option.bind_some]
    constructor
    · rintro ⟨hearer, decision⟩
      refine ⟨⟨trivial, rfl⟩, ?_, ?_⟩
      · simp [hearer]
      · simpa [Function.comp_def] using decision
    · rintro ⟨_, hearer, decision⟩
      refine ⟨by simp [hearer], ?_⟩
      simpa [Function.comp_def] using decision

/-- **Two blocks in turn** agree with the sequence of the two blocks, at the frame after the
first, where the first part's decision reads as many entries as its hearer hears. -/
theorem Block.append_agree [DecidableEq (CoinTypeOf v)]
    (aligned : Local.reads first.decides = first.hears.length) :
    (Block.interaction I place bench answers indices (first.append second)).Agree
      ((Block.interaction I place bench answers indices first).seq
        (Block.after I bench answers indices first)
        (Block.interaction I place bench answers indices second)) := by
  refine Interaction.agree_of_agreeAt fun frame => Interaction.agreeAt_iff.mpr ?_
  refine (Block.append_hearing place bench answers indices first second frame).weaken
    fun whole pair ⟨joined, length⟩ after => ?_
  subst joined
  exact Block.append_accepts place bench answers indices first second aligned frame _ _ length after

/-- **The head block split off, before what follows**: two blocks in turn followed by an
interaction whose hearing reads only what the hearer holds agree with the first block followed
by the second and then by it. The frame after the whole and the frame after the two parts hold
the same hearer's values; where the first part's decision gives values and the second's gives
none, the decision's values differ, so what follows may read only the hearer's. -/
theorem Block.append_seq_agree [DecidableEq (CoinTypeOf v)]
    (aligned : Local.reads first.decides = first.hears.length) {Later Output : Type}
    (next : Interaction Message (CoinTypeOf v) (CoinOf I) (Frame I.carrier) Later Output)
    (hearer : ∀ frame other : Frame I.carrier, frame.hearer = other.hearer →
      (next.hearing frame).shape = (next.hearing other).shape) :
    ((Block.interaction I place bench answers indices (first.append second)).seq
        (Block.after I bench answers indices (first.append second)) next).Agree
      ((Block.interaction I place bench answers indices first).seq
        (Block.after I bench answers indices first)
        ((Block.interaction I place bench answers indices second).seq
          (Block.after I bench answers indices second) next)) := by
  refine Interaction.Agree.trans ?_ (Interaction.seq_assoc_agree _ _)
  have whole := Block.append_agree place bench answers indices first second aligned
  refine Interaction.agree_of_agreeAt fun frame => (whole.at frame).seq
    (Block.after_fixes place bench answers indices _).selects
    (Interaction.Fixes.seq (Block.after_fixes place bench answers indices second)).selects
    (fun _ _ _ _ _ => .refl next _) ?_
  intro path heard pair reached reachedPair _
  obtain ⟨found, there, related⟩ := (Block.append_hearing place bench answers indices first
    second frame).endAt path reachedPair
  rw [reached] at there
  cases there
  obtain ⟨joined, _⟩ := related
  subst joined
  exact hearer _ _ (by simp [Block.after, List.reverse_append, List.append_assoc])

end Append

/-! ## A call -/

section Call

variable (place : Place I Message) (bench : Bench I) (answers : QueryImpl (Asks I) Id)
  (indices : List Nat)

/-- The claim of a call read off the hearer's values at a position: the value there, or the
empty tuple where there is none. -/
def Frame.heldAt {carrier : Key → Type} (position : Nat) (frame : Frame carrier) : Val carrier :=
  frame.hearer[position]?.getD (.tuple [])

/-- The claim of a call read off the decision's values at a position: the value there, or the
empty tuple where there is none. -/
def Frame.decidedAt {carrier : Key → Type} (position : Nat) (frame : Frame carrier) :
    Val carrier :=
  frame.decision[position]?.getD (.tuple [])

/-- The hearing of a block of one call of the hearer is the child's hearing at the claim that
the hearer holds, its transcript the one entry. -/
theorem Block.call_hearing {protocol : Nat} {naturals : List Size} {players : List Nat}
    {heard : Option Nat} {transcript : Ty} (decides : List Local)
    {hearing : ChildHearing I Message} {sizes : List Nat}
    (linked : place.children[protocol]? = some hearing)
    (sized : naturals.mapM (sized place.naturals indices) = .ok sizes) (frame : Frame I.carrier) :
    (Block.interaction I place bench answers indices
        ⟨[.call protocol naturals players heard transcript], decides⟩).hearing frame =
      (hearing sizes (heard.bind fun position => frame.hearer[position]?)).map
        fun entry => [entry] := by
  simp only [Block.interaction, Hears.hearings, Hears.hearingOne, linked, sized]
  rw [Hearing.bind_done, Hearing.map_eq_bind, Hearing.map_eq_bind, Hearing.bind_assoc]
  rfl

/-- What a block of one call of the decision accepts: the frame after the call at an output
that the child's decision gives on the entry, at the claim that the decision holds. -/
theorem Block.call_accepts (hears : List Hears) {protocol : Nat} {naturals : List Size}
    {players : List Nat} {claimPosition : Nat} {witnesses : List Nat} {played : List Bool}
    {outputType transcriptType : Ty} {results : List Ty}
    {decision : ChildDecision I} {sizes : List Nat}
    (linked : bench.children[protocol]? = some decision)
    (sized : naturals.mapM (sized bench.naturals indices) = .ok sizes)
    (frame : Frame I.carrier) {claim : Val I.carrier}
    (claimed : frame.decision[claimPosition]? = some claim) (entry : Val I.carrier)
    (after : Frame I.carrier) :
    (Block.interaction I place bench answers indices
        ⟨hears, [.invoke protocol naturals players claimPosition witnesses played outputType
          transcriptType results]⟩).accepts frame [entry] after ↔
      ∃ output, answeredBy I answers (decision sizes claim entry) = some output ∧
        after = frame.afterCall entry output := by
  simp only [Block.interaction, Local.decidesAll, Local.decides, entryAt, List.getElem?_cons_zero,
    inScope, orEnd, pure_bind, linked, sized, claimed, Prod.mk.eta, bind_pure, answeredBy_map,
    List.reverse_singleton, List.singleton_append]
  rcases after with ⟨hearer, decided⟩
  simp only [Frame.afterCall, Frame.mk.injEq]
  rcases answeredBy I answers (decision sizes claim entry) with _ | output
  · simp
  · simp only [Option.map_eq_map, Option.map_some, Option.some.injEq]
    constructor
    · rintro ⟨hearer, decided⟩
      exact ⟨output, rfl, hearer, decided.symm⟩
    · rintro ⟨_, same, hearer, decided⟩
      cases same
      exact ⟨hearer, decided.symm⟩

/-- **A call is the child carried in the frame.** The block of one call agrees, at a frame, with
the child's interaction carried in the frame, its claim read off the frame, where the child's
hearing at the claim read is the hearing of the call at the frame and the decision holds the
same claim at its position. -/
theorem Block.call_agreeAt [DecidableEq (CoinTypeOf v)] {protocol : Nat} {naturals : List Size}
    {players : List Nat} {heard : Option Nat} {transcript : Ty} {protocolDecided : Nat}
    {naturalsDecided : List Size} {playersDecided : List Nat} {claimPosition : Nat}
    {witnesses : List Nat} {played : List Bool} {outputType transcriptType : Ty}
    {results : List Ty} {hearing : ChildHearing I Message} {sizes : List Nat}
    {decision : ChildDecision I} {sizesDecided : List Nat}
    (child : Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
      (Val I.carrier))
    (claimOf : Frame I.carrier → Val I.carrier)
    (hearsLinked : place.children[protocol]? = some hearing)
    (hearsSized : naturals.mapM (sized place.naturals indices) = .ok sizes)
    (decidesLinked : bench.children[protocolDecided]? = some decision)
    (decidesSized : naturalsDecided.mapM (sized bench.naturals indices) = .ok sizesDecided)
    (accepts : ∀ claim entry output, child.accepts claim entry output ↔
      answeredBy I answers (decision sizesDecided claim entry) = some output)
    (frame : Frame I.carrier)
    (hears : hearing sizes (heard.bind fun position => frame.hearer[position]?) =
      child.hearing (claimOf frame))
    (claimed : frame.decision[claimPosition]? = some (claimOf frame)) :
    (Block.interaction I place bench answers indices
        ⟨[.call protocol naturals players heard transcript],
          [.invoke protocolDecided naturalsDecided playersDecided claimPosition witnesses played
            outputType transcriptType results]⟩).AgreeAt frame
      (child.inFrame claimOf Frame.afterCall) := by
  refine Interaction.agreeAt_iff.mpr ?_
  rw [Block.call_hearing place bench answers indices _ hearsLinked hearsSized frame, hears]
  refine (Hearing.inStep_map (child.hearing (claimOf frame)) fun entry => [entry]).weaken
    fun entries entry same after => ?_
  subst same
  rw [Block.call_accepts place bench answers indices _ decidesLinked decidesSized frame claimed]
  simp only [Interaction.inFrame, accepts]

/-- **A call of a claim that the hearer holds**: the block agrees with the child carried in the
frame, its claim read off the hearer's values, at a frame where the hearer and the decision
hold the same claim. -/
theorem Block.call_agreeAt_held [DecidableEq (CoinTypeOf v)] {protocol : Nat}
    {naturals : List Size} {players : List Nat} {position : Nat} {transcript : Ty}
    {protocolDecided : Nat} {naturalsDecided : List Size} {playersDecided : List Nat}
    {claimPosition : Nat} {witnesses : List Nat} {played : List Bool}
    {outputType transcriptType : Ty} {results : List Ty} {hearing : ChildHearing I Message}
    {sizes : List Nat} {decision : ChildDecision I} {sizesDecided : List Nat}
    (child : Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
      (Val I.carrier))
    (hearsLinked : place.children[protocol]? = some hearing)
    (hearsSized : naturals.mapM (sized place.naturals indices) = .ok sizes)
    (decidesLinked : bench.children[protocolDecided]? = some decision)
    (decidesSized : naturalsDecided.mapM (sized bench.naturals indices) = .ok sizesDecided)
    (hearsChild : ∀ claim, child.hearing claim = hearing sizes (some claim))
    (accepts : ∀ claim entry output, child.accepts claim entry output ↔
      answeredBy I answers (decision sizesDecided claim entry) = some output)
    (frame : Frame I.carrier) {claim : Val I.carrier}
    (held : frame.hearer[position]? = some claim)
    (claimed : frame.decision[claimPosition]? = some claim) :
    (Block.interaction I place bench answers indices
        ⟨[.call protocol naturals players (some position) transcript],
          [.invoke protocolDecided naturalsDecided playersDecided claimPosition witnesses played
            outputType transcriptType results]⟩).AgreeAt frame
      (child.inFrame (Frame.heldAt position) Frame.afterCall) :=
  Block.call_agreeAt place bench answers indices child _ hearsLinked hearsSized decidesLinked
    decidesSized accepts frame (by simp [Frame.heldAt, held, hearsChild])
    (by simp [Frame.heldAt, held, claimed])

/-- **A call of no claim that the hearer holds**: the block agrees with the child carried in the
frame, its claim read off the decision's values, at a frame where the decision holds a claim,
for a child whose hearing does not turn on its claim. -/
theorem Block.call_agreeAt_unheard [DecidableEq (CoinTypeOf v)] {protocol : Nat}
    {naturals : List Size} {players : List Nat} {transcript : Ty}
    {protocolDecided : Nat} {naturalsDecided : List Size} {playersDecided : List Nat}
    {claimPosition : Nat} {witnesses : List Nat} {played : List Bool}
    {outputType transcriptType : Ty} {results : List Ty} {hearing : ChildHearing I Message}
    {sizes : List Nat} {decision : ChildDecision I} {sizesDecided : List Nat}
    (child : Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
      (Val I.carrier))
    (hearsLinked : place.children[protocol]? = some hearing)
    (hearsSized : naturals.mapM (sized place.naturals indices) = .ok sizes)
    (decidesLinked : bench.children[protocolDecided]? = some decision)
    (decidesSized : naturalsDecided.mapM (sized bench.naturals indices) = .ok sizesDecided)
    (unheard : ∀ claim, child.hearing claim = hearing sizes none)
    (accepts : ∀ claim entry output, child.accepts claim entry output ↔
      answeredBy I answers (decision sizesDecided claim entry) = some output)
    (frame : Frame I.carrier) {claim : Val I.carrier}
    (claimed : frame.decision[claimPosition]? = some claim) :
    (Block.interaction I place bench answers indices
        ⟨[.call protocol naturals players none transcript],
          [.invoke protocolDecided naturalsDecided playersDecided claimPosition witnesses played
            outputType transcriptType results]⟩).AgreeAt frame
      (child.inFrame (Frame.decidedAt claimPosition) Frame.afterCall) :=
  Block.call_agreeAt place bench answers indices child _ hearsLinked hearsSized decidesLinked
    decidesSized accepts frame (by simp [unheard])
    (by simp [Frame.decidedAt, claimed])

/-- **The hearing of a call of a claim that the hearer holds**, whatever the decision holds: in
step with the child carried in the frame, its claim read off the hearer's values. -/
theorem Block.call_inStep_held {protocol : Nat} {naturals : List Size} {players : List Nat}
    {position : Nat} {transcript : Ty} (decides : List Local) {hearing : ChildHearing I Message}
    {sizes : List Nat}
    (child : Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
      (Val I.carrier))
    (hearsLinked : place.children[protocol]? = some hearing)
    (hearsSized : naturals.mapM (sized place.naturals indices) = .ok sizes)
    (hearsChild : ∀ claim, child.hearing claim = hearing sizes (some claim))
    (frame : Frame I.carrier) {claim : Val I.carrier}
    (held : frame.hearer[position]? = some claim) :
    Hearing.InStep (fun entries entry => entries = [entry])
      ((Block.interaction I place bench answers indices
        ⟨[.call protocol naturals players (some position) transcript], decides⟩).hearing frame)
      ((child.inFrame (Frame.heldAt position) Frame.afterCall).hearing frame) := by
  rw [Block.call_hearing place bench answers indices _ hearsLinked hearsSized frame]
  simp only [Interaction.inFrame, Frame.heldAt, Option.bind_some, held, Option.getD_some,
    hearsChild]
  exact Hearing.inStep_map _ _

/-- **The hearing of a call of no claim that the hearer holds**, at every frame: in step with
the child carried in the frame, for a child whose hearing does not turn on its claim. -/
theorem Block.call_inStep_unheard {protocol : Nat} {naturals : List Size} {players : List Nat}
    {transcript : Ty} (decides : List Local) {hearing : ChildHearing I Message}
    {sizes : List Nat}
    (child : Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
      (Val I.carrier))
    (hearsLinked : place.children[protocol]? = some hearing)
    (hearsSized : naturals.mapM (sized place.naturals indices) = .ok sizes)
    (unheard : ∀ claim, child.hearing claim = hearing sizes none)
    (claimOf : Frame I.carrier → Val I.carrier) (frame : Frame I.carrier) :
    Hearing.InStep (fun entries entry => entries = [entry])
      ((Block.interaction I place bench answers indices
        ⟨[.call protocol naturals players none transcript], decides⟩).hearing frame)
      ((child.inFrame claimOf Frame.afterCall).hearing frame) := by
  rw [Block.call_hearing place bench answers indices _ hearsLinked hearsSized frame]
  simp only [Interaction.inFrame, Option.bind_none, unheard]
  exact Hearing.inStep_map _ _

end Call

/-! ## A description -/

variable (I) in
/-- Where the hearer of a linked description is heard, at its naturals: the place that its
hearing builds (`linkedHearing`). -/
def linkedPlace (read : Reader I Message) : ResolvedDescription → List Nat → Place I Message
  | .mk _ n families _ _ _ protocols, given =>
    ⟨read, given.drop n, families.map (Ty.family (given.take n) [] []),
      linkedHearings I read (given.take n) protocols⟩

variable (I) in
/-- Where the decision of a linked description is decided, at its naturals: the bench that its
decision builds (`linkedDecision`). -/
def linkedBench : ResolvedDescription → List Nat → Bench I
  | .mk _ n families _ slots packages protocols, given =>
    ⟨given.drop n, ⟨families.map (Ty.family (given.take n) [] []),
      meanings I (given.take n) slots, packageMeanings I (given.take n) packages⟩,
      linkedDecisions I (given.take n) protocols⟩

/-- The hearing of a linked description is its hearer's at its place. -/
theorem linkedHearing_eq (read : Reader I Message) (description : ResolvedDescription)
    (given : List Nat) (claim : Option (Val I.carrier)) :
    linkedHearing I read description given claim =
      match description.source.hearer with
      | .ok steps => Hears.hearing (linkedPlace I read description given) steps claim
      | .error _ => .reject := by
  cases description
  rfl

/-- The decision of a linked description is its view's at its bench. -/
theorem linkedDecision_eq (description : ResolvedDescription) (given : List Nat)
    (claim transcript : Val I.carrier) :
    linkedDecision I description given claim transcript =
      match description.source.view [] with
      | .ok view => View.decides (linkedBench I description given) view claim transcript
      | .error _ => exit .fault := by
  cases description
  rfl

/-! ## The calls of a linked description -/

/-- The hearing of a linked child at a protocol slot, its leading naturals sized: the hearing of
the child's linked description at them. -/
theorem linkedHearings_getElem? (read : Reader I Message) (own : List Nat) :
    ∀ (protocols : List (ResolvedDescription × List Size)) (index : Nat)
      {child : ResolvedDescription} {leading : List Size} {lead : List Nat},
      protocols[index]? = some (child, leading) → leading.mapM (sized own []) = .ok lead →
      (linkedHearings I read own protocols)[index]? =
        some fun given claim => linkedHearing I read child (lead ++ given) claim
  | [], _, _, _, _, found, _ => by simp at found
  | (child, leading) :: rest, 0, _, _, _, found, sized => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    simp only [linkedHearings, List.getElem?_cons_zero, sized]
  | _ :: rest, index + 1, _, _, _, found, sized => by
    simp only [List.getElem?_cons_succ] at found
    simp only [linkedHearings, List.getElem?_cons_succ]
    exact linkedHearings_getElem? read own rest index found sized

/-- The decision of a linked child at a protocol slot, its leading naturals sized: the decision
of the child's linked description at them. -/
theorem linkedDecisions_getElem? (own : List Nat) :
    ∀ (protocols : List (ResolvedDescription × List Size)) (index : Nat)
      {child : ResolvedDescription} {leading : List Size} {lead : List Nat},
      protocols[index]? = some (child, leading) → leading.mapM (sized own []) = .ok lead →
      (linkedDecisions I own protocols)[index]? =
        some fun given claim transcript => linkedDecision I child (lead ++ given) claim transcript
  | [], _, _, _, _, found, _ => by simp at found
  | (child, leading) :: rest, 0, _, _, _, found, sized => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    simp only [linkedDecisions, List.getElem?_cons_zero, sized]
  | _ :: rest, index + 1, _, _, _, found, sized => by
    simp only [List.getElem?_cons_succ] at found
    simp only [linkedDecisions, List.getElem?_cons_succ]
    exact linkedDecisions_getElem? own rest index found sized

/-- The output function of an export is fixed by its acceptance. -/
theorem Exported.output_fixes (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    (exported : Exported v) (sizes : List Nat) :
    (exported.interaction I read answers sizes).Fixes (exported.output answers sizes) := by
  intro claim transcript result accepted
  simp only [Exported.output]
  rw [show answeredBy I answers (linkedDecision I exported.description sizes claim transcript) =
    some result from accepted]
  rfl

/-- **A call of a linked child of a claim that the hearer holds**: the block of the call, at the
place and the bench of a linked description, agrees with the child's export carried in the
frame, its claim read off the hearer's values, at a frame where the hearer and the decision hold
the same claim. -/
theorem Block.call_agreeAt_linked [DecidableEq (CoinTypeOf v)] (read : Reader I Message)
    (answers : QueryImpl (Asks I) Id) {source : Description} {n : Nat} {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)} (sizes indices : List Nat)
    {protocol : Nat} {naturals : List Size} {players playersDecided : List Nat} {position : Nat}
    {transcript : Ty} {claimPosition : Nat} {witnesses : List Nat} {played : List Bool}
    {outputType transcriptType : Ty} {results : List Ty} {child : Exported v}
    {leading : List Size} {lead callSizes : List Nat}
    (found : protocols[protocol]? = some (child.description, leading))
    (leadSized : leading.mapM (sized (sizes.take n) []) = .ok lead)
    (callSized : naturals.mapM (sized (sizes.drop n) indices) = .ok callSizes)
    (frame : Frame I.carrier) {claim : Val I.carrier}
    (held : frame.hearer[position]? = some claim)
    (claimed : frame.decision[claimPosition]? = some claim) :
    (Block.interaction I
        (linkedPlace I read (.mk source n families interfaces slots packages protocols) sizes)
        (linkedBench I (.mk source n families interfaces slots packages protocols) sizes)
        answers indices
        ⟨[.call protocol naturals players (some position) transcript],
          [.invoke protocol naturals playersDecided claimPosition witnesses played outputType
            transcriptType results]⟩).AgreeAt frame
      ((child.interaction I read answers (lead ++ callSizes)).inFrame (Frame.heldAt position)
        Frame.afterCall) :=
  Block.call_agreeAt_held _ _ answers indices _
    (linkedHearings_getElem? read (sizes.take n) protocols protocol found leadSized) callSized
    (linkedDecisions_getElem? (sizes.take n) protocols protocol found leadSized) callSized
    (fun _ => rfl) (fun _ _ _ => Iff.rfl) frame held claimed

/-- **The hearing of a call of a linked child of a claim that the hearer holds**, whatever the
decision holds: in step with the child's export carried in the frame. -/
theorem Block.call_inStep_linked (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    {source : Description} {n : Nat} {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)} (sizes indices : List Nat)
    {protocol : Nat} {naturals : List Size} {players : List Nat} {position : Nat}
    {transcript : Ty} (decides : List Local) {child : Exported v} {leading : List Size}
    {lead callSizes : List Nat}
    (found : protocols[protocol]? = some (child.description, leading))
    (leadSized : leading.mapM (sized (sizes.take n) []) = .ok lead)
    (callSized : naturals.mapM (sized (sizes.drop n) indices) = .ok callSizes)
    (frame : Frame I.carrier) {claim : Val I.carrier}
    (held : frame.hearer[position]? = some claim) :
    Hearing.InStep (fun entries entry => entries = [entry])
      ((Block.interaction I
        (linkedPlace I read (.mk source n families interfaces slots packages protocols) sizes)
        (linkedBench I (.mk source n families interfaces slots packages protocols) sizes)
        answers indices ⟨[.call protocol naturals players (some position) transcript], decides⟩).hearing
          frame)
      (((child.interaction I read answers (lead ++ callSizes)).inFrame (Frame.heldAt position)
        Frame.afterCall).hearing frame) :=
  Block.call_inStep_held _ _ answers indices decides _
    (linkedHearings_getElem? read (sizes.take n) protocols protocol found leadSized) callSized
    (fun _ => rfl) frame held

variable (I) in
/-- **Entering the frame of a claim**: nothing heard, the frame of the claim. -/
def Block.enter : Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) Unit
    (Frame I.carrier) where
  hearing _ := .done ()
  accepts claim _ frame := frame = Frame.ofClaim claim

variable (I) in
/-- **Leaving a frame** with the value that the decision holds at a position: nothing heard. -/
def Block.leave (position : Nat) : Interaction Message (CoinTypeOf v) (CoinOf I)
    (Frame I.carrier) Unit (Val I.carrier) where
  hearing _ := .done ()
  accepts frame _ output := frame.decision[position]? = some output

/-- The frame of the claim is fixed by entering. -/
theorem Block.enter_fixes :
    (Block.enter (Message := Message) I).Fixes fun claim _ => Frame.ofClaim claim :=
  fun _ _ _ entered => entered.symm

/-- The value that the decision holds at the position is fixed by leaving. -/
theorem Block.leave_fixes (position : Nat) :
    (Block.leave (Message := Message) I position).Fixes fun frame _ =>
      Frame.decidedAt position frame := by
  intro frame _ output found
  simp only [Frame.decidedAt, show frame.decision[position]? = some output from found,
    Option.getD_some]

theorem answeredBy_orEnd_inScope {answers : QueryImpl (Asks I) Id} {α : Type}
    (value : Option α) : answeredBy I answers (orEnd (inScope value)) = value := by
  cases value <;> simp [inScope, orEnd]

variable (I) in
/-- The interaction of a description's body from the frame of its claim, its output read off
the decision's values at the end. -/
def Block.body (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    (description : ResolvedDescription) (sizes : List Nat) (body : Block) (output : Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier)
      (Unit × List (Val I.carrier) × Unit) (Val I.carrier) :=
  (Block.enter I).seq (fun claim _ => Frame.ofClaim claim)
    ((Block.interaction I (linkedPlace I read description sizes) (linkedBench I description sizes)
        answers [] body).seq
      (Block.after I (linkedBench I description sizes) answers [] body) (Block.leave I output))

/-- **The interaction of a description is the block of its body**: from the frame of its
claim, its output read off the decision's values at the position of the view's first result. -/
theorem Exported.interaction_agree [DecidableEq (CoinTypeOf v)] (read : Reader I Message)
    (answers : QueryImpl (Asks I) Id) (exported : Exported v) (sizes : List Nat)
    {hears : List Hears} {decides : List Local} {output : Nat}
    {results : List Nat} (hearer : exported.description.source.hearer = .ok hears)
    (view : (exported.description.source.view []).map View.body =
      .ok (.mk decides (output :: results))) :
    (exported.interaction I read answers sizes).Agree
      (Block.body I read answers exported.description sizes ⟨hears, decides⟩ output) := by
  refine Interaction.agree_of_agreeAt fun claim => Interaction.agreeAt_iff.mpr ?_
  have heard : (exported.interaction I read answers sizes).hearing claim =
      (Hears.hearings (linkedPlace I read exported.description sizes) hears [] [claim]).map
        fun after => Val.tuple (after.take hears.length).reverse := by
    simp only [Exported.interaction, publicHearing, linkedHearing_eq, hearer, Hears.hearing,
      Option.toList_some]
  have bodyHeard : (Block.body I read answers exported.description sizes ⟨hears, decides⟩
      output).hearing claim =
      (Hears.hearings (linkedPlace I read exported.description sizes) hears [] [claim]).map
        fun after => ((), (after.take hears.length).reverse, ()) := by
    simp only [Block.body, Interaction.seq, Block.enter, Block.leave, Block.interaction,
      Frame.ofClaim, Hearing.map_eq_bind, Hearing.bind_assoc]
    rfl
  rw [heard, bodyHeard]
  refine ((Hearing.InStep.refl _).map
    (joined := fun transcript (later : Unit × List (Val I.carrier) × Unit) =>
      transcript = .tuple later.2.1) fun _ _ same => by subst same; rfl).weaken ?_
  rintro _ ⟨⟨⟩, entries, ⟨⟩⟩ rfl result
  obtain ⟨⟨start, body⟩, found, rfl⟩ : ∃ found, exported.description.source.view [] = .ok found ∧
      found.body = .mk decides (output :: results) := by
    cases found : exported.description.source.view [] with
    | error => simp [found, Except.map] at view
    | ok found' =>
      simp only [found, Except.map, Except.ok.injEq] at view
      exact ⟨found', rfl, view⟩
  simp only [Exported.interaction, linkedDecision_eq, found, View.decides, Block.body,
    Interaction.seq, Block.enter, Block.leave, Block.interaction, Block.after, answeredBy_bind,
    answeredBy_orEnd_inScope, Frame.ofClaim]
  rcases answeredBy I answers (Local.decidesAll (linkedBench I exported.description sizes) decides
    [] (.tuple entries) 0 [claim]) with _ | decided
  · simp
  · simp

end

end Demonstrandum.Source
