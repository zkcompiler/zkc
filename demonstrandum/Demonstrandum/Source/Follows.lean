module

public import Demonstrandum.Source.Compose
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
- the reader of the other steps takes exactly those fields wherever they stand in a transcript,
  and ends with the values that the reader holds at the frame after exactly where the part
  accepts.

The frame after is the one that the run reaches (`next`), at every end, whether or not the
reader accepts there: a later step runs on what the run holds, not on what a decision gives. So
steps in sequence follow the sequence of their parts over frames (`FollowsAt.seq`), with the
later steps owed only at the frames that the earlier part reaches.

The steps of a whole view close (`FollowsAt.view`): the run of the group's view ends with the
packet of the wire, the output claim and the results, and the decision of the reader's view on
the wire gives its output exactly where the part accepts. What the run of any view returns has
these three parts, with as many results as the view yields (`View.run_shaped`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

/-- An interaction over logical frames, at the coins of an interpretation. -/
abbrev Part (I : Interpretation v) (Message Before Transcript After : Type) :=
  Interaction Message (CoinTypeOf v) (CoinOf I) Before Transcript After

/-- **What a logical frame is to each fold**: the values that the group holds there, and the
values that the reader holds there, each the latest first. -/
structure Frame (I : Interpretation v) (Logical : Type) where
  /-- The values that the group holds. -/
  live : Logical → List (Val I.carrier)
  /-- The values that the reader holds. -/
  shown : Logical → List (Val I.carrier)

/-- **Where steps stand**: the place of their run, the bench of their reader, the public
naturals in scope of both, the reader of messages and what answers the reader's queries. -/
structure Site (I : Interpretation v) (Message : Type) where
  /-- Where the group's steps run. -/
  place : LocalPlace I
  /-- Where the reader's steps decide. -/
  bench : Bench I
  /-- The public naturals in scope. -/
  indices : List Nat
  /-- The reader of a message as a typed value. -/
  read : Reader I Message
  /-- What answers the queries of a decision. -/
  answers : QueryImpl (Asks I) Id

variable {Before Middle After Transcript Later : Type} {site : Site I Message}

/-- **The reader takes fields**: wherever the fields stand in a transcript, after any entries
and before any, the steps read from the first of them and end with a value exactly where
`accepts` holds, having read all of them and holding `exit`. -/
def Reads (site : Site I Message) (steps : List Local) (entry fields exit : List (Val I.carrier))
    (accepts : Prop) : Prop :=
  ∀ before after result,
    answeredBy I site.answers
      (Local.decidesAll site.bench steps site.indices (.tuple (before ++ fields ++ after))
        before.length entry) = some result ↔
    accepts ∧ result = ((before ++ fields).length, exit)

/-- **Steps follow a part at a frame**: the run of the group's steps has the part's hearing; at
each end it holds the frame after and has put the fields of the part's transcript on the wire;
and the reader's steps take those fields, ending with the frame after exactly where the part
accepts. -/
def FollowsAt (site : Site I Message) (first : Frame I Before) (last : Frame I After)
    (group reader : List Local) (part : Part I Message Before Transcript After)
    (next : Before → Transcript → After) (fields : Before → Transcript → List (Val I.carrier))
    (frame : Before) : Prop :=
  Hearing.InStep (fun held transcript =>
      held = (last.live (next frame transcript), fields frame transcript) ∧
      Reads site reader (first.shown frame) (fields frame transcript)
        (last.shown (next frame transcript))
        (part.accepts frame transcript (next frame transcript)))
    (hearingOfBy I site.read (Local.runs site.place group site.indices (first.live frame)))
    (part.hearing frame)

/-- **Steps follow a part**: at every frame. -/
def Follows (site : Site I Message) (first : Frame I Before) (last : Frame I After)
    (group reader : List Local) (part : Part I Message Before Transcript After)
    (next : Before → Transcript → After) (fields : Before → Transcript → List (Val I.carrier)) :
    Prop :=
  ∀ frame, FollowsAt site first last group reader part next fields frame

end

public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}
  {Before Middle After Transcript Later : Type} {site : Site I Message}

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

/-- The reader takes fields under a condition that holds exactly where another does. -/
theorem Reads.congr {steps : List Local} {entry fields exit : List (Val I.carrier)}
    {accepts other : Prop} (reads : Reads site steps entry fields exit accepts)
    (same : accepts ↔ other) : Reads site steps entry fields exit other :=
  fun before after result => (reads before after result).trans (and_congr_left' same)

/-- The reader takes the fields of steps in sequence, accepting where both accept. -/
theorem Reads.seq {first rest : List Local} {entry middle exit fields more : List (Val I.carrier)}
    {accepts later : Prop} (left : Reads site first entry fields middle accepts)
    (right : Reads site rest middle more exit later) :
    Reads site (first ++ rest) entry (fields ++ more) exit (accepts ∧ later) := by
  intro before after result
  rw [Local.decidesAll_append, answeredBy_bind, Option.bind_eq_some_iff]
  have here := left before (more ++ after)
  have there := right (before ++ fields) after result
  simp only [List.append_assoc] at here there ⊢
  constructor
  · rintro ⟨reached, found, rest⟩
    obtain ⟨holds, rfl⟩ := (here reached).mp found
    obtain ⟨also, same⟩ := there.mp rest
    exact ⟨⟨holds, also⟩, same⟩
  · rintro ⟨⟨holds, also⟩, same⟩
    exact ⟨_, (here _).mpr ⟨holds, rfl⟩, there.mpr ⟨also, same⟩⟩

/-- **Steps in sequence follow the sequence of their parts.** The later steps are owed at the
frame that the run holds at each end that the earlier part reaches, whether or not the reader
accepts there. -/
theorem FollowsAt.seq {first : Frame I Before} {middle : Frame I Middle} {last : Frame I After}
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
  rw [Local.runs_append, hearingOfBy_bind]
  simp only [Interaction.seq, map_eq_bind_pure_comp, hearingOfBy_bind, hearingOfBy_pure,
    Function.comp_apply, ← Hearing.map_eq_bind]
  refine left.reached.bind ?_
  rintro held transcript ⟨⟨rfl, taken⟩, path, _, reached⟩
  refine (right path transcript reached).map ?_
  rintro rest further ⟨rfl, alsoTaken⟩
  exact ⟨rfl, taken.seq alsoTaken⟩

/-- Steps in sequence follow the sequence of their parts, where each follows at every frame. -/
theorem Follows.seq {first : Frame I Before} {middle : Frame I Middle} {last : Frame I After}
    {group reader others readers : List Local}
    {part : Part I Message Before Transcript Middle} {later : Part I Message Middle Later After}
    {next : Before → Transcript → Middle} {after : Middle → Later → After}
    {fields : Before → Transcript → List (Val I.carrier)}
    {more : Middle → Later → List (Val I.carrier)}
    (left : Follows site first middle group reader part next fields)
    (right : Follows site middle last others readers later after more) :
    Follows site first last (group ++ others) (reader ++ readers) (part.seq next later)
      (fun frame transcript => after (next frame transcript.1) transcript.2)
      (fun frame transcript =>
        fields frame transcript.1 ++ more (next frame transcript.1) transcript.2) :=
  fun frame => (left frame).seq fun _ transcript _ => right (next frame transcript)

/-! ## A whole view -/

/-- **The steps of a whole view close.** Where the steps of a group's view and of the reader's
view follow a part from the frame of the start, the run of the group's view ends with the
packet of the wire, the output claim and the results that the frame after holds, and the
decision of the reader's view on the wire gives the output that the reader holds exactly where
the part accepts. -/
theorem FollowsAt.view {first : Frame I Before} {last : Frame I After} {group reader : View}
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
        packet = .tuple [.tuple (fields frame transcript), output (next frame transcript),
          .tuple (kept (next frame transcript))] ∧
        ∀ result,
          answeredBy I site.answers (View.decides site.bench reader claim (wireOf packet)) =
              some result ↔
            part.accepts frame transcript (next frame transcript) ∧
              result = gives (next frame transcript))
      (hearingOfBy I site.read (group.run site.place inputs)) (part.hearing frame) := by
  unfold FollowsAt at follows
  rw [rooted, given] at follows
  unfold View.run
  rw [hearingOfBy_bind, ← Hearing.bind_done (part.hearing frame)]
  refine follows.bind ?_
  rintro held transcript ⟨rfl, taken⟩
  simp only [ends, keptAt, outputAt, inScope, bind, Except.bind, pure, Except.pure, orEnd]
  refine .done ⟨rfl, fun result => ?_⟩
  have read := taken [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, rooted, claimed] at read
  obtain ⟨start, ⟨steps, positions⟩⟩ := reader
  simp only [LocalBlock.results] at decides
  subst decides
  simp only [View.decides, wireOf, LocalBlock.steps, answeredBy_bind,
    Option.bind_eq_some_iff] at read ⊢
  constructor
  · rintro ⟨reached, found, last⟩
    obtain ⟨accepted, rfl⟩ := (read reached).mp found
    simp only [givesAt, inScope, orEnd, answeredBy_pure, Option.some.injEq] at last
    exact ⟨accepted, last.symm⟩
  · rintro ⟨accepted, rfl⟩
    exact ⟨_, (read _).mpr ⟨accepted, rfl⟩, by simp [givesAt, inScope, orEnd]⟩

/-- As many values as positions. -/
theorem valuesAt_length {α : Type} (values : List α) :
    (positions : List Nat) → (found : List α) → valuesAt values positions = some found →
    found.length = positions.length
  | [], found, same => by cases same; rfl
  | position :: rest, found, same => by
    rw [valuesAt] at same
    split at same
    · rename_i value others _ inner
      cases same
      simp [valuesAt_length values rest others inner]
    · cases same

/-- **What the run of a view returns has three parts**: the fields of its wire, its output claim
and its results, which are as many as the view yields after the output claim. -/
theorem View.run_shaped (place : LocalPlace I) (read : Reader I Message) (view : View)
    (inputs : List (Val I.carrier)) (path : Path Message (CoinTypeOf v) (CoinOf I))
    (packet : Val I.carrier)
    (reached : (hearingOfBy I read (view.run place inputs)).advance path = some (.done packet)) :
    ∃ fields given kept, packet = .tuple [fields, given, .tuple kept] ∧
      kept.length + 1 = view.body.results.length := by
  have shaped : Hearing.InStep (fun returned (_ : Val I.carrier) =>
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
  obtain ⟨returned, same, found⟩ := shaped.endAt path reached
  rw [reached] at same
  cases same
  exact found

end

end Demonstrandum.Source
