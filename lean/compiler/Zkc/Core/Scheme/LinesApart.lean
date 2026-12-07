module

public import Zkc.Core.Scheme.LinesQuestion

@[expose] public section

/-!
No two coins of one run of the verifier ask one question.

Where a scheme's coins are asked of a service, the question of a coin is the session's bytes
and the transcript of the statement and of what the verifier has seen, with the coin
(`Scheme/LinesQuestion.lean`). A transcript of a statement has an entry for each input of the
statement and one for each element of the view, so two views with one transcript have as many
elements (`Lines.Derived.transcriptOf_length`). Along a path the view does not get shorter
(`Lines.seenAlong_length_le`), and the line's request for a coin adds the coin
(`Lines.Seen.length_afterDraw`). So on one path of the verifier under its own
lines, two of the line's requests for a coin, at two steps, do not have the same operands
(`Lines.Derived.verifier_questions_apart`), and the operands of those requests, in order,
have no two the same (`Lines.Derived.verifier_questions_nodup`).

It needs no law of the suite's unit layout and no condition on the values: it counts the
entries. So it holds where the transcript does not name its statement and its view.

It is of the verifier, in the world that asks a service, of the line's requests for a coin,
on one path. A request of the program's own with the operands of the line's is not excluded;
nothing is said of two runs, of the prover's line, or of the world in which the coins are
derived, except through `Lines.Derived.deployed_draws` (`Scheme/LinesReplay.lean`), whose
asked path this holds of.
-/

namespace Zkc.Core

/-- The elements of a list that a test keeps are pairwise related, where every two of them, in
the list's order, are. -/
theorem List.pairwise_filter_of_apart {α : Type} {R : α → α → Prop} {keep : α → Bool} :
    ∀ (l : List α),
      (∀ pre a mid b post, l = pre ++ a :: (mid ++ b :: post) → keep a = true → keep b = true →
        R a b) →
      (l.filter keep).Pairwise R
  | [], _ => .nil
  | head :: rest, apart => by
      have tail := List.pairwise_filter_of_apart rest fun pre a mid b post same ka kb =>
        apart (head :: pre) a mid b post (by rw [same]; rfl) ka kb
      rw [List.filter_cons]
      cases kept : keep head with
      | false => exact tail
      | true =>
          refine List.Pairwise.cons (fun b inside => ?_) tail
          obtain ⟨inRest, kb⟩ := List.mem_filter.mp inside
          obtain ⟨mid, post, same⟩ := List.append_of_mem inRest
          exact apart [] head mid b post (by rw [same]; rfl) kept kb

namespace Lines

section
variable {V : Vocabulary} (M : Model V)

variable {M}

/-- **The line's request for a coin adds one element to the view.** -/
theorem Seen.length_afterDraw (q : List (Seen M)) (at_ : Occurrence) (reach : Nat) :
    (Seen.afterDraw M q at_ reach).length = q.length + 1 :=
  List.length_append

end

section
variable {V : Vocabulary} {M : Model V} {L : Lines V}

/-- The entries of a view are as many as its elements. -/
theorem Derived.entriesOf_length {d : L.DerivedPart} :
    ∀ (view : List (Seen M)) (entries : List (List (M.Val d.unitTy) × (List Nat × Unit))),
      d.entriesOf M L view = some entries → entries.length = view.length
  | [], entries, made => by
      cases made
      rfl
  | seen :: rest, entries, made => by
      unfold Derived.entriesOf at made
      split at made
      · next entry others one more =>
          cases made
          exact congrArg (· + 1) (Derived.entriesOf_length rest others more)
      · cases made

/-- **Two views with one transcript of one statement have as many elements.** -/
theorem Derived.transcriptOf_length {d : L.DerivedPart}
    {statement : List ((τ : V.Ty) × M.Val τ)} {view view' : List (Seen M)}
    {transcript : M.Val (transcriptTy d.unitTy)}
    (made : d.transcriptOf M L statement view = some transcript)
    (made' : d.transcriptOf M L statement view' = some transcript) :
    view.length = view'.length := by
  unfold Derived.transcriptOf at made made'
  cases began : d.firstAsked M L statement with
  | error why => rw [began] at made; cases made
  | ok first =>
      cases listed : d.entriesOf M L view with
      | none => rw [began, listed] at made; cases made
      | some entries =>
          cases listed' : d.entriesOf M L view' with
          | none => rw [began, listed'] at made'; cases made'
          | some entries' =>
              rw [began, listed] at made
              rw [began, listed'] at made'
              have one : some (first ++ entries) = some transcript := made
              have other : some (first ++ entries') = some transcript := made'
              have same : first ++ entries = first ++ entries' :=
                (Option.some.inj one).trans (Option.some.inj other).symm
              rw [← Derived.entriesOf_length view entries listed,
                ← Derived.entriesOf_length view' entries' listed',
                List.append_cancel_left same]

/-- An event below the verifier's asking line takes no element from the view. -/
theorem seenAfter_length_le (prover : Role) (own : Key) (q : List (Seen M)) :
    ∀ (op : ROp M) (reply : (RSig M).Reply op),
      q.length ≤ (seenAfter M prover own q op reply).length
  | .get _ giver at_ τ, x => by
      simp only [seenAfter]
      split
      · rw [List.length_append]
        exact Nat.le_add_right _ _
      · exact Nat.le_refl _
  | .own (.request _) _ at' _ _ τ', _ => by
      simp only [seenAfter]
      split
      · rw [Seen.length_afterDraw]
        exact Nat.le_add_right _ _
      · exact Nat.le_refl _
  | .give _ _ _ _ _, _ => Nat.le_refl _
  | .own (.coin _) _ _ _ _ _, _ => Nat.le_refl _
  | .hear _ _ _ _, _ => Nat.le_refl _
  | .begin _, _ => Nat.le_refl _
  | .settle _, _ => Nat.le_refl _

/-- Along steps the view does not get shorter. -/
theorem seenAlong_length_le (prover : Role) (own : Key) :
    ∀ (steps : List (Process.Step (RSig M))) (q : List (Seen M)),
      q.length ≤ (Process.stateAlong (seenAfter M prover own) q steps).length
  | [], _ => Nat.le_refl _
  | step :: rest, q =>
      Nat.le_trans (seenAfter_length_le prover own q step.1 step.2)
        (seenAlong_length_le prover own rest _)

/-- **No two coins of one run of the verifier ask one question**: on a path of the verifier of
a derived scheme under its own lines in the asked world, two of the line's requests for a coin,
at two steps of the path, do not have the same operands. The second's view has at least one
element more than the first's. No hypothesis beyond that the scheme is derived. -/
theorem Derived.verifier_questions_apart {d : L.DerivedPart} (some_ : L.derived = some d)
    (service : Key) {ins : HList (RV M L.verifier) L.entry.ins}
    {pre mid post : List (Process.Step (RSig M))} {asked asked' : Key}
    {hearers hearers' : List Role} {at' at'' at_ at_' : Occurrence}
    {operands : List V.Ty} {payload : HList M.Val operands} {τ' τ'' : V.Ty}
    {reply : M.Val τ'} {reply' : M.Val τ''}
    {e : PathEnd (RSig M) Stop (HList (RV M L.verifier) L.entry.outs)}
    (path : Process.Path
      (L.constructedVerifier M (.asked service) ins)
      (pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ ::
        (mid ++ ⟨.own (.request asked') hearers' at'' operands payload τ'', reply'⟩ :: post))
      e)
    (draw : coinOf Lines.tells at' = some at_)
    (draw' : coinOf Lines.tells at'' = some at_') : False := by
  have follows := Derived.verifier_asks some_ service ins
  have first := Process.Follows.at_path _ follows (Process.Path.arrives path)
    (fun _ _ => trivial)
  have path₂ : Process.Path
      (L.constructedVerifier M (.asked service) ins)
      ((pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ :: mid) ++
        ⟨.own (.request asked') hearers' at'' operands payload τ'', reply'⟩ :: post) e := by
    rw [List.append_assoc]
    exact path
  have second := Process.Follows.at_path _ follows (Process.Path.arrives path₂)
    (fun _ _ => trivial)
  obtain ⟨_, _, _, transcript, made, same⟩ := first at_ draw
  obtain ⟨_, _, _, transcript', made', same'⟩ := second at_' draw'
  have pair := same.symm.trans same'
  have carried := eq_of_heq (Sigma.mk.inj pair).2
  injection carried with _ _ _ rest
  injection rest with _ _ one _
  subst one
  have same_length : (Seen.afterDraw M (seenAlong M L pre) at_ (countOf τ')).length =
      (Seen.afterDraw M
        (seenAlong M L (pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ ::
          mid)) at_' (countOf τ'')).length := Derived.transcriptOf_length made made'
  have after : seenAlong M L
      (pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ :: mid) =
      Process.stateAlong (seenAfter M L.prover Lines.tells)
        (Seen.afterDraw M (seenAlong M L pre) at_ (countOf τ')) mid := by
    show Process.stateAlong _ [] _ = _
    rw [Process.stateAlong_append]
    show Process.stateAlong _
      (seenAfter M L.prover Lines.tells _
        (.own (.request asked) hearers at' operands payload τ') reply) mid = _
    simp only [seenAfter, draw]
    rfl
  have mono := seenAlong_length_le L.prover Lines.tells mid
    (Seen.afterDraw M (seenAlong M L pre) at_ (countOf τ'))
  rw [Seen.length_afterDraw, Seen.length_afterDraw, after] at same_length
  rw [Seen.length_afterDraw] at mono
  omega

variable (M) in
/-- Whether a step is the line's request for a coin. -/
def drawRequest (own : Key) (step : Process.Step (RSig M)) : Bool :=
  match step.1 with
  | .own (.request _) _ at' _ _ _ => (coinOf own at').isSome
  | .own (.coin _) _ _ _ _ _ => false
  | .get .. => false
  | .give .. => false
  | .hear .. => false
  | .begin _ => false
  | .settle _ => false

variable (M) in
/-- The operands of a step that is a request. -/
def requestOperands (step : Process.Step (RSig M)) : Option ((ins : List V.Ty) × HList M.Val ins) :=
  match step.1 with
  | .own (.request _) _ _ ins payload _ => some ⟨ins, payload⟩
  | .own (.coin _) _ _ _ _ _ => none
  | .get .. => none
  | .give .. => none
  | .hear .. => none
  | .begin _ => none
  | .settle _ => none

/-- **The questions of the coins of one run of the verifier are all different**: on a path of
the verifier of a derived scheme under its own lines in the asked world, the operands of its
line's requests for a coin, in order, have no two the same. No hypothesis beyond that the
scheme is derived. -/
theorem Derived.verifier_questions_nodup {d : L.DerivedPart} (some_ : L.derived = some d)
    (service : Key) {ins : HList (RV M L.verifier) L.entry.ins}
    {steps : List (Process.Step (RSig M))}
    {e : PathEnd (RSig M) Stop (HList (RV M L.verifier) L.entry.outs)}
    (path : Process.Path
      (L.constructedVerifier M (.asked service) ins)
      steps e) :
    ((steps.filter (drawRequest M Lines.tells)).map (requestOperands M)).Nodup := by
  refine List.Pairwise.map _ (fun a b differ => differ) (List.pairwise_filter_of_apart steps ?_)
  intro pre a mid b post same ka kb carried
  subst same
  obtain ⟨op, reply⟩ := a
  obtain ⟨op', reply'⟩ := b
  cases op with
  | own kind hearers at' operands payload τ' =>
      cases kind with
      | coin law => cases ka
      | request asked =>
          cases op' with
          | own kind' hearers' at'' operands' payload' τ'' =>
              cases kind' with
              | coin law => cases kb
              | request asked' =>
                  have ka' : (coinOf Lines.tells at').isSome = true := ka
                  have kb' : (coinOf Lines.tells at'').isSome = true := kb
                  obtain ⟨at_, draw⟩ := Option.isSome_iff_exists.mp ka'
                  obtain ⟨at_', draw'⟩ := Option.isSome_iff_exists.mp kb'
                  have operands_ : (⟨operands, payload⟩ : (ins : List V.Ty) × HList M.Val ins) =
                      ⟨operands', payload'⟩ := Option.some.inj carried
                  cases operands_
                  exact Derived.verifier_questions_apart some_ service path draw draw'
          | get => cases kb
          | give => cases kb
          | hear => cases kb
          | «begin» => cases kb
          | settle => cases kb
  | get => cases ka
  | give => cases ka
  | hear => cases ka
  | «begin» => cases ka
  | settle => cases ka

end

end Lines

end Zkc.Core
