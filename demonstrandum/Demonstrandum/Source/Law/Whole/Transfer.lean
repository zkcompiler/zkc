module

public import Demonstrandum.Source.Follows

/-!
# A rule carried to one scope

`FollowsAt.transfer`: steps that follow a part at any types of frames and of transcripts follow a
part over other frames, where the two agree along a map of the transcripts. Every rule of
`Source/Follows` is carried by it to one scope and one type of transcript.
-/

namespace Demonstrandum.Source.Law

open Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}
  {Before Transcript After Whole Told Ends : Type}

/-- **A rule carried to other frames**, where the two hearings are in step and at related ends
the frames after, the fields and the acceptance agree. -/
theorem FollowsAt.along {site : Site I Inner Message Kept}
    {first : Frame I Kept Before} {last : Frame I Kept After}
    {group reader : List Local} {part : Part I Message Before Transcript After}
    {next : Before → Transcript → After} {fields : Before → Transcript → List (Val I.carrier)}
    {frame : Before}
    (follows : FollowsAt site first last group reader part next fields frame)
    (start : Frame I Kept Whole) (finish : Frame I Kept Ends)
    (whole : Part I Message Whole Told Ends) (scope : Whole)
    (onward : Whole → Told → Ends) (wire : Whole → Told → List (Val I.carrier))
    (live : first.live frame = start.live scope) (shown : first.shown frame = start.shown scope)
    (kept : first.kept frame = start.kept scope)
    (inStep : Hearing.InStep (fun transcript told =>
        last.live (next frame transcript) = finish.live (onward scope told) ∧
        last.shown (next frame transcript) = finish.shown (onward scope told) ∧
        last.kept (next frame transcript) = finish.kept (onward scope told) ∧
        fields frame transcript = wire scope told ∧
        (part.accepts frame transcript (next frame transcript) ↔
          whole.accepts scope told (onward scope told)))
      (part.hearing frame) (whole.hearing scope)) :
    FollowsAt site start finish group reader whole onward wire scope := by
  unfold FollowsAt at follows ⊢
  rw [← live, ← kept, ← shown]
  refine follows.trans inStep ?_
  rintro held transcript told ⟨rfl, reads⟩ ⟨lives, shows, keeps, wires, accepts⟩
  rw [← lives, ← shows, ← keeps, ← wires, ← propext accepts]
  exact ⟨rfl, reads⟩

/-- **A rule carried to other frames** along a map of the transcripts. -/
theorem FollowsAt.transfer {site : Site I Inner Message Kept}
    {first : Frame I Kept Before} {last : Frame I Kept After}
    {group reader : List Local} {part : Part I Message Before Transcript After}
    {next : Before → Transcript → After} {fields : Before → Transcript → List (Val I.carrier)}
    {frame : Before}
    (follows : FollowsAt site first last group reader part next fields frame)
    (start : Frame I Kept Whole) (finish : Frame I Kept Ends)
    (whole : Part I Message Whole Told Ends) (scope : Whole) (through : Transcript → Told)
    (onward : Whole → Told → Ends) (wire : Whole → Told → List (Val I.carrier))
    (live : first.live frame = start.live scope) (shown : first.shown frame = start.shown scope)
    (kept : first.kept frame = start.kept scope)
    (hears : whole.hearing scope = (part.hearing frame).map through)
    (ends : ∀ path transcript, (part.hearing frame).advance path = some (.done transcript) →
      last.live (next frame transcript) = finish.live (onward scope (through transcript)) ∧
      last.shown (next frame transcript) = finish.shown (onward scope (through transcript)) ∧
      last.kept (next frame transcript) = finish.kept (onward scope (through transcript)) ∧
      fields frame transcript = wire scope (through transcript) ∧
      (part.accepts frame transcript (next frame transcript) ↔
        whole.accepts scope (through transcript) (onward scope (through transcript)))) :
    FollowsAt site start finish group reader whole onward wire scope := by
  refine FollowsAt.along follows start finish whole scope onward wire live shown kept ?_
  rw [hears]
  refine ((Hearing.inStep_map (part.hearing frame) through).swap.reached).weaken ?_
  rintro transcript _ ⟨rfl, path, reached, _⟩
  exact ends path transcript reached

end

end Demonstrandum.Source.Law
