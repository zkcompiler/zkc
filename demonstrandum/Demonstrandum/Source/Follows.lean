module

public import Demonstrandum.Source.Kept
public import Demonstrandum.Theory.Compose.Seq

/-!
# Steps that follow an interaction

A description is read by two folds of its views: the run of a group of roles
(`Quod.Datum.Local.runs`), which is what hears, and the decision of the view of no role
(`Local.decidesAll`), which reads the transcript. A statement about a description is about an
interaction of the theory. This module has the one relation between the three, and its rules.

A list of steps of the group's view and the list of the same steps of the view of no role
*follow* a part, an interaction over logical frames (`FollowsAt`), where:

- the run of the group's steps at the values that the group holds at a frame has the part's
  hearing;
- at each end it holds the values of the frame after, and it has put on the wire the fields of
  the part's transcript;
- it has kept of what it heard what the frame after says is kept;
- the reader of the other steps, whose queries are answered by what is kept at the frame after,
  takes exactly those fields wherever they stand in a transcript, and ends with the values that
  the reader holds at the frame after exactly where the part accepts. It asks nothing that has
  not been heard by then, so its verdict is the same at every later frame (`Reads.mono`).

The frame after is the one that the run reaches (`next`), at every end, whether or not the
reader accepts there: a later step runs on what the run holds, not on what a decision gives. So
steps in sequence follow the sequence of their parts over frames (`FollowsAt.seq`), with the
later steps owed only at the frames that the earlier part reaches.

The steps of a whole view close (`FollowsAt.view`): the run of the group's view ends with the
packet of the wire, the output claim and the results, and the decision of the reader's view on
the wire gives its output exactly where the part accepts.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Inner Message Kept : Type}

/-- An interaction over logical frames, at the coins of an interpretation. -/
abbrev Part (I : Interpretation v) (Message Before Transcript After : Type) :=
  Interaction Message (CoinTypeOf v) (CoinOf I) Before Transcript After

/-- **What a logical frame is to each fold**: the values that the group holds there, and the
values that the reader holds there, each the latest first; and what is kept there of what was
heard, which answers the reader's queries. -/
structure Frame (I : Interpretation v) (Kept Logical : Type) where
  /-- The values that the group holds. -/
  live : Logical → List (Val I.carrier)
  /-- The values that the reader holds. -/
  shown : Logical → List (Val I.carrier)
  /-- What is kept of what was heard. -/
  kept : Logical → Kept

/-- **Where steps stand**: the place of their run, the bench of their reader, the public
naturals in scope of both, the reader of messages and what is kept of the messages heard. -/
structure Site (I : Interpretation v) (Inner Message Kept : Type) where
  /-- Where the group's steps run. -/
  place : LocalPlace I
  /-- Where the reader's steps decide. -/
  bench : Bench I
  /-- The public naturals in scope. -/
  indices : List Nat
  /-- The reader of a message as a typed value. -/
  read : Reader I Inner
  /-- What is kept of what is heard, and what it answers. -/
  keeping : Keeping I Inner Message Kept

variable {Before Middle After Transcript Later : Type} {site : Site I Inner Message Kept}

/-- **The reader takes fields at what is kept**: wherever the fields stand in a transcript, after
any entries and before any, the steps read from the first of them and end with a value where
`accepts` holds, having read all of them and holding `exit`, and reject where it does not. Every
query on the way is of a message that is kept. -/
def Reads (site : Site I Inner Message Kept) (kept : Kept) (steps : List Local)
    (entry fields exit : List (Val I.carrier)) (accepts : Prop) : Prop :=
  ∀ before after,
    Judges (judgedBy I (site.keeping.answers kept)
      (Local.decidesAll site.bench steps site.indices (.tuple (before ++ fields ++ after))
        before.length entry)) accepts ((before ++ fields).length, exit)

/-- **Steps follow a part at a frame**: the run of the group's steps, at what is kept at the
frame, has the part's hearing; at each end it holds the frame after, has put the fields of the
part's transcript on the wire and has kept what the frame after says; and the reader's steps, at
what is kept there, take those fields, ending with the frame after exactly where the part
accepts. -/
def FollowsAt (site : Site I Inner Message Kept) (first : Frame I Kept Before)
    (last : Frame I Kept After)
    (group reader : List Local) (part : Part I Message Before Transcript After)
    (next : Before → Transcript → After) (fields : Before → Transcript → List (Val I.carrier))
    (frame : Before) : Prop :=
  Hearing.InStep (fun held transcript =>
      held = ((last.live (next frame transcript), fields frame transcript),
        last.kept (next frame transcript)) ∧
      Reads site (last.kept (next frame transcript)) reader (first.shown frame)
        (fields frame transcript) (last.shown (next frame transcript))
        (part.accepts frame transcript (next frame transcript)))
    (site.keeping.hearing (first.kept frame)
      (hearingOfBy I site.read (Local.runs site.place group site.indices (first.live frame))))
    (part.hearing frame)

end

public section

variable {v : Vocabulary} {I : Interpretation v} {Inner Message Kept : Type}
  {Before Middle After Transcript Later : Type} {site : Site I Inner Message Kept}

/-- The entry of a transcript after the entries before it. -/
theorem entryAt_slice (before after : List (Val I.carrier)) (value : Val I.carrier) :
    entryAt (I := I) (.tuple (before ++ [value] ++ after)) before.length = pure value := by
  simp only [entryAt, List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  rfl

/-! ## Steps in sequence -/

/-- The run of steps in sequence is the run of the first, then the run of the rest at what the
first leaves, the fields of the two on the wire in order. -/
theorem Local.runs_append (place : LocalPlace I) (first rest : List Local) (indices : List Nat)
    (held : List (Val I.carrier)) :
    Local.runs place (first ++ rest) indices held =
      Local.runs place first indices held >>= fun middle =>
        (fun last => (last.1, middle.2 ++ last.2)) <$> Local.runs place rest indices middle.1 := by
  induction first generalizing held with
  | nil => simp only [List.nil_append, Local.runs, pure_bind, Prod.mk.eta, id_map']
  | cons step others ih =>
    simp only [List.cons_append, Local.runs, ih, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply, List.append_assoc]
    rfl

/-- The decision of steps in sequence is the decision of the first, then of the rest from the
entry and the values that the first leaves. -/
theorem Local.decidesAll_append (bench : Bench I) (first rest : List Local) (indices : List Nat)
    (transcript : Val I.carrier) (entry : Nat) (values : List (Val I.carrier)) :
    Local.decidesAll bench (first ++ rest) indices transcript entry values =
      Local.decidesAll bench first indices transcript entry values >>= fun middle =>
        Local.decidesAll bench rest indices transcript middle.1 middle.2 := by
  induction first generalizing entry values with
  | nil => simp [Local.decidesAll]
  | cons step others ih => simp only [List.cons_append, Local.decidesAll, ih, bind_assoc]

/-- The reader takes the fields of steps in sequence, accepting where both accept. -/
theorem Reads.seq {kept : Kept} {first rest : List Local}
    {entry middle exit fields more : List (Val I.carrier)}
    {accepts later : Prop} (left : Reads site kept first entry fields middle accepts)
    (right : Reads site kept rest middle more exit later) :
    Reads site kept (first ++ rest) entry (fields ++ more) exit (accepts ∧ later) := by
  intro before after
  rw [Local.decidesAll_append, judgedBy_bind]
  have here := left before (more ++ after)
  have there := right (before ++ fields) after
  simp only [List.append_assoc] at here there ⊢
  exact here.bind fun _ => there

/-- **What the reader takes at a point it takes at every later one**: where more is kept, its
queries have the answers that they had. -/
theorem Reads.mono {kept later : Kept} {steps : List Local}
    {entry fields exit : List (Val I.carrier)} {accepts : Prop}
    (reads : Reads site kept steps entry fields exit accepts)
    (grows : (site.keeping.answers kept).Grows (site.keeping.answers later)) :
    Reads site later steps entry fields exit accepts :=
  fun before after => (reads before after).mono grows

/-- **Steps in sequence follow the sequence of their parts.** The later steps are owed at the
frame that the run holds at each end that the earlier part reaches, whether or not the reader
accepts there. -/
theorem FollowsAt.seq {first : Frame I Kept Before} {middle : Frame I Kept Middle}
    {last : Frame I Kept After}
    {group reader others readers : List Local}
    {part : Part I Message Before Transcript Middle} {later : Part I Message Middle Later After}
    {next : Before → Transcript → Middle} {after : Middle → Later → After}
    {fields : Before → Transcript → List (Val I.carrier)}
    {more : Middle → Later → List (Val I.carrier)} {frame : Before}
    (left : FollowsAt site first middle group reader part next fields frame)
    (right : ∀ path transcript, (part.hearing frame).advance path = some (.done transcript) →
      FollowsAt site middle last others readers later after more (next frame transcript)) :
    FollowsAt site first last (group ++ others) (reader ++ readers) (part.seq next later)
      (fun frame transcript => after (next frame transcript.1) transcript.2)
      (fun frame transcript =>
        fields frame transcript.1 ++ more (next frame transcript.1) transcript.2) frame := by
  unfold FollowsAt
  rw [Local.runs_append, hearingOfBy_bind, Keeping.hearing_bind]
  simp only [Interaction.seq, map_eq_bind_pure_comp, hearingOfBy_bind, hearingOfBy_pure,
    Function.comp_apply, ← Hearing.map_eq_bind, Keeping.hearing_map]
  refine left.reached.bind ?_
  rintro held transcript ⟨⟨rfl, taken⟩, path, _, reached⟩
  refine ((site.keeping.grows_hearing _ _).trans (right path transcript reached)
    (joined := fun rest further => _ ∧ _) fun _ _ _ ⟨same, grown⟩ holds =>
      ⟨same ▸ holds, grown⟩).map ?_
  rintro rest further ⟨⟨rfl, alsoTaken⟩, grown⟩
  exact ⟨rfl, (taken.mono grown).seq alsoTaken⟩

/-! ## A whole view -/

/-- **The steps of a whole view close.** Where the steps of a group's view and of the reader's
view follow a part from the frame of the start, the run of the group's view ends with the
packet of the wire, the output claim and the results that the frame after holds, having kept
what that frame says, and the decision of the reader's view on the wire, at what is kept there,
gives the output that the reader holds where the part accepts and rejects where it does not. -/
theorem FollowsAt.view {first : Frame I Kept Before} {last : Frame I Kept After}
    {group reader : View}
    {part : Part I Message Before Transcript After} {next : Before → Transcript → After}
    {fields : Before → Transcript → List (Val I.carrier)} {frame : Before}
    (rooted : site.indices = [])
    (follows : FollowsAt site first last group.body.steps reader.body.steps part next fields
      frame)
    {inputs : List (Val I.carrier)} (given : first.live frame = inputs.reverse)
    {claim : Val I.carrier} (claimed : first.shown frame = [claim])
    {position : Nat} {results : List Nat} (ends : group.body.results = position :: results)
    {output : After → Val I.carrier} {kept : After → List (Val I.carrier)}
    (outputAt : ∀ after, (last.live after)[position]? = some (output after))
    (keptAt : ∀ after, valuesAt (last.live after) results = some (kept after))
    {decided : Nat} {others : List Nat} (decides : reader.body.results = decided :: others)
    {gives : After → Val I.carrier}
    (givesAt : ∀ after, (last.shown after)[decided]? = some (gives after)) :
    Hearing.InStep (fun packet transcript =>
        packet = (.tuple [.tuple (fields frame transcript), output (next frame transcript),
          .tuple (kept (next frame transcript))], last.kept (next frame transcript)) ∧
        Judges (judgedBy I (site.keeping.answers packet.2)
            (View.decides site.bench reader claim (wireOf packet.1)))
          (part.accepts frame transcript (next frame transcript))
          (gives (next frame transcript)))
      (site.keeping.hearing (first.kept frame)
        (hearingOfBy I site.read (group.run site.place inputs))) (part.hearing frame) := by
  unfold FollowsAt at follows
  rw [rooted, given] at follows
  unfold View.run
  rw [hearingOfBy_bind, Keeping.hearing_bind, ← Hearing.bind_done (part.hearing frame)]
  refine follows.bind ?_
  rintro held transcript ⟨rfl, taken⟩
  simp only [ends, keptAt, outputAt, inScope, bind, Except.bind, pure, Except.pure, orEnd]
  refine .done ⟨rfl, ?_⟩
  have read := taken [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, rooted, claimed] at read
  obtain ⟨start, ⟨steps, positions⟩⟩ := reader
  simp only [LocalBlock.results] at decides
  subst decides
  simp only [View.decides, wireOf, judgedBy_bind]
  refine (read.bind (other := True) fun _ => ?_).congr (iff_of_eq (and_true _))
  simp only [givesAt, inScope, orEnd]
  exact (judgedBy_pure _).symm ▸ .pure _

/-- **What the run of a view returns has three parts**: the fields of its wire, its output claim
and its results, which are as many as the view yields after the output claim. -/
theorem View.run_shaped (place : LocalPlace I) (read : Reader I Inner) (view : View)
    (inputs : List (Val I.carrier)) :
    Hearing.InStep (fun returned (_ : Val I.carrier) =>
      ∃ fields given kept, returned = .tuple [fields, given, .tuple kept] ∧
        kept.length + 1 = view.body.results.length)
      (hearingOfBy I read (view.run place inputs))
      (hearingOfBy I read (view.run place inputs)) := by
  simp only [View.run, hearingOfBy_bind]
  refine (Hearing.InStep.refl _).bind ?_
  rintro last _ rfl
  cases results : view.body.results with
  | nil => simpa using Hearing.InStep.reject
  | cons claim rest =>
    cases kept : valuesAt last.1 rest with
    | none => simpa [kept, inScope, orEnd, bind, Except.bind] using Hearing.InStep.reject
    | some values =>
      cases output : last.1[claim]? with
      | none =>
        simpa [kept, output, inScope, orEnd, bind, Except.bind] using Hearing.InStep.reject
      | some given =>
        simp only [kept, output, inScope, orEnd, bind, Except.bind, pure, Except.pure]
        exact Hearing.InStep.done ⟨_, _, _, rfl, by
          simp [valuesAt_length _ _ _ kept]⟩

end

end Demonstrandum.Source
