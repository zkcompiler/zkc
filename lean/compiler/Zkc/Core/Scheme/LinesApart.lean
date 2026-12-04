module

public import Zkc.Core.Scheme.LinesQuestion

@[expose] public section

/-!
No two draws of one run of the verifier ask one question.

Where a scheme's coins are asked of a service, the question of a draw is the session's bytes
and the transcript of the statement and of what the verifier has seen, with the draw
(`Scheme/LinesQuestion.lean`). A transcript records, at each coin's entry, the counts of the
draws made of it. So it records how many draws were made in all (`Lines.drawsOf`), which is
what the view has (`Lines.Seen.draws`, by `Lines.Derived.transcriptOf_draws`). Along a path the
view's draws do not go down (`Lines.seenAlong_draws_le`), and a draw that the automaton allows
adds one (`Lines.Seen.draws_afterDraw`). So on one path of the verifier under its own lines,
two requests at a draw's occurrence, at two steps, do not have the same operands
(`Lines.Derived.verifier_questions_apart`), and the operands of its draws' requests, in order,
have no two the same (`Lines.Derived.verifier_questions_nodup`).

It needs no law of the suite's unit layout and no condition on the values: the counts are in
the transcript as they are, beside the units. So it holds where the transcript does not name
its statement and its view.

It is of the verifier, in the world that asks a service, of requests at a draw's occurrence,
on one path. A request of the program's own with the operands of a draw's is not excluded;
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

/-- The draws that a view has: the counts of its coins, counted. -/
def Seen.draws : List (Seen M) → Nat
  | [] => 0
  | .message _ _ _ :: rest => Seen.draws rest
  | .coin _ counts :: rest => counts.length + Seen.draws rest

/-- The draws that a transcript records: the counts of its entries, counted. -/
def drawsOf {U : Type} : List (List U × (List Nat × Unit)) → Nat
  | [] => 0
  | entry :: rest => entry.2.1.length + drawsOf rest

variable {M}

theorem Seen.draws_append :
    ∀ (first rest : List (Seen M)),
      Seen.draws M (first ++ rest) = Seen.draws M first + Seen.draws M rest
  | [], rest => (Nat.zero_add _).symm
  | .message _ _ _ :: first, rest => Seen.draws_append first rest
  | .coin _ counts :: first, rest => by
      show counts.length + Seen.draws M (first ++ rest) = counts.length + Seen.draws M first + _
      rw [Seen.draws_append first rest, Nat.add_assoc]

theorem drawsOf_append {U : Type} :
    ∀ (first rest : List (List U × (List Nat × Unit))),
      drawsOf (first ++ rest) = drawsOf first + drawsOf rest
  | [], rest => (Nat.zero_add _).symm
  | entry :: first, rest => by
      show entry.2.1.length + drawsOf (first ++ rest) = entry.2.1.length + drawsOf first + _
      rw [drawsOf_append first rest, Nat.add_assoc]

/-- A view whose last element is a message has no draw more after a count. -/
theorem Seen.drawn_message (site : Site) (τ : V.Ty) (x : M.Val τ) (count : Nat) :
    ∀ (base : List (Seen M)),
      Seen.drawn M (base ++ [.message site τ x]) count = base ++ [.message site τ x]
  | [] => rfl
  | [one] => by
      show one :: Seen.drawn M [.message site τ x] count = _
      rfl
  | first :: second :: rest => by
      show first :: Seen.drawn M ((second :: rest) ++ [.message site τ x]) count = _
      rw [Seen.drawn_message site τ x count (second :: rest)]
      rfl

/-- A count at the last element of a view takes no draw away. -/
theorem Seen.draws_drawn_le (count : Nat) (view : List (Seen M)) :
    Seen.draws M view ≤ Seen.draws M (Seen.drawn M view count) := by
  rcases List.eq_nil_or_concat view with none_ | ⟨base, last, same⟩
  · subst none_
    exact Nat.le_refl _
  · rw [List.concat_eq_append] at same
    subst same
    cases last with
    | message site τ x => rw [Seen.drawn_message]; exact Nat.le_refl _
    | coin site counts =>
        rw [Seen.drawn_append, Seen.draws_append, Seen.draws_append]
        show _ + (counts.length + 0) ≤ _ + ((counts ++ [count]).length + 0)
        rw [List.length_append]
        omega

/-- **A draw that leaves the view ending with a coin adds one draw to it.** -/
theorem Seen.draws_afterDraw {q : List (Seen M) × Bool} {at_ : Occurrence} {n count : Nat}
    {base : List (Seen M)} {site : Site} {counts : List Nat}
    (ends : (Seen.afterDraw M q at_ n count).1 = base ++ [.coin site counts]) :
    Seen.draws M (Seen.afterDraw M q at_ n count).1 = Seen.draws M q.1 + 1 := by
  unfold Seen.afterDraw at ends ⊢
  by_cases zero : n = 0
  · rw [ite_eq_left zero]
    show Seen.draws M (q.1 ++ [.coin at_.site [count]]) = _
    rw [Seen.draws_append]
    rfl
  · rw [ite_eq_right zero] at ends ⊢
    have ends' : Seen.drawn M q.1 count = base ++ [.coin site counts] := ends
    show Seen.draws M (Seen.drawn M q.1 count) = _
    rcases List.eq_nil_or_concat q.1 with none_ | ⟨before, last, same⟩
    · rw [none_] at ends'
      exact absurd ends'.symm (by simp [Seen.drawn])
    · rw [List.concat_eq_append] at same
      rw [same] at ends' ⊢
      cases last with
      | message site' τ x =>
          rw [Seen.drawn_message] at ends'
          have last := (List.append_inj' ends' rfl).2
          cases last
      | coin site' counts' =>
          rw [Seen.drawn_append, Seen.draws_append, Seen.draws_append]
          show _ + ((counts' ++ [count]).length + 0) = _ + (counts'.length + 0) + 1
          rw [List.length_append]
          rfl

end

section
variable {V : Vocabulary} {M : Model V} {L : Lines V}

/-- The entry of an element of a view records the element's draws. -/
theorem Derived.entryOf_draws {d : L.DerivedPart} :
    ∀ {seen : Seen M} {entry : List (M.Val d.unitTy) × (List Nat × Unit)},
      d.entryOf M L seen = some entry → entry.2.1.length = Seen.draws M [seen]
  | .message _ _ _, _, made => by
      obtain ⟨units, _, rfl⟩ := Derived.entryOf_message made
      rfl
  | .coin _ counts, _, made => by
      obtain ⟨units, _, rfl⟩ := Derived.entryOf_coin made
      exact (Nat.add_zero _).symm

/-- The entries of a view record the view's draws. -/
theorem Derived.entriesOf_draws {d : L.DerivedPart} :
    ∀ (view : List (Seen M)) (entries : List (List (M.Val d.unitTy) × (List Nat × Unit))),
      d.entriesOf M L view = some entries → drawsOf entries = Seen.draws M view
  | [], entries, made => by
      cases made
      rfl
  | seen :: rest, entries, made => by
      unfold Derived.entriesOf at made
      split at made
      · next entry others one more =>
          cases made
          have here := Derived.entryOf_draws one
          have there := Derived.entriesOf_draws rest others more
          show entry.2.1.length + drawsOf others = Seen.draws M ([seen] ++ rest)
          rw [Seen.draws_append, here, there]
      · cases made

/-- Entries with no draw record none. -/
theorem drawsOf_undrawn {U : Type} :
    ∀ (inputs : List (List U)),
      drawsOf (inputs.map fun units => (units, (([] : List Nat), ()))) = 0
  | [] => rfl
  | _ :: rest => by
      show 0 + drawsOf (rest.map fun units => (units, (([] : List Nat), ()))) = 0
      rw [drawsOf_undrawn rest]

/-- The transcript before the run records no draw. -/
theorem Derived.firstAsked_draws {d : L.DerivedPart} {statement : List ((τ : V.Ty) × M.Val τ)}
    {first : M.Val (transcriptTy d.unitTy)} (began : d.firstAsked M L statement = .ok first) :
    drawsOf first = 0 := by
  unfold Derived.firstAsked at began
  split at began
  · cases began
    exact drawsOf_undrawn _
  · cases began

/-- **A transcript records the draws of its view.** -/
theorem Derived.transcriptOf_draws {d : L.DerivedPart}
    {statement : List ((τ : V.Ty) × M.Val τ)} {view : List (Seen M)}
    {transcript : M.Val (transcriptTy d.unitTy)}
    (made : d.transcriptOf M L statement view = some transcript) :
    drawsOf transcript = Seen.draws M view := by
  unfold Derived.transcriptOf at made
  split at made
  · next first entries began listed =>
      cases made
      show drawsOf (first ++ entries) = _
      rw [drawsOf_append, Derived.firstAsked_draws began,
        Derived.entriesOf_draws view entries listed, Nat.zero_add]
  · cases made

/-- An event below the verifier's asking line takes no draw from the view. -/
theorem seenAfter_draws_le (prover : Role) (tell own : Key) (q : List (Seen M) × Bool) :
    ∀ (op : ROp M) (reply : (RSig M).Reply op),
      Seen.draws M q.1 ≤ Seen.draws M (seenAfter M prover tell own q op reply).1
  | .get _ giver at_ τ, x => by
      simp only [seenAfter]
      split
      · show _ ≤ Seen.draws M (q.1 ++ [.message at_.site τ x])
        rw [Seen.draws_append]
        exact Nat.le_add_right _ _
      · exact Nat.le_refl _
  | .own (.request _) _ at' _ _ τ', _ => by
      simp only [seenAfter]
      split
      · next at_ n _ =>
          unfold Seen.afterDraw
          split
          · show _ ≤ Seen.draws M (q.1 ++ [.coin at_.site [countOf τ']])
            rw [Seen.draws_append]
            exact Nat.le_add_right _ _
          · exact Seen.draws_drawn_le _ _
      · exact Nat.le_refl _
  | .give _ _ at' _ _, _ => by
      simp only [seenAfter]
      split
      · next at_ _ =>
          split
          · exact Nat.le_refl _
          · show _ ≤ Seen.draws M (q.1 ++ [.coin at_.site []])
            rw [Seen.draws_append]
            exact Nat.le_add_right _ _
      · exact Nat.le_refl _
  | .own (.coin _) _ _ _ _ _, _ => Nat.le_refl _
  | .hear _ _ _ _, _ => Nat.le_refl _
  | .begin _, _ => Nat.le_refl _
  | .settle _, _ => Nat.le_refl _

/-- Along steps the view's draws do not go down. -/
theorem seenAlong_draws_le (prover : Role) (tell own : Key) :
    ∀ (steps : List (Process.Step (RSig M))) (q : List (Seen M) × Bool),
      Seen.draws M q.1 ≤
        Seen.draws M (Process.stateAlong (seenAfter M prover tell own) q steps).1
  | [], _ => Nat.le_refl _
  | step :: rest, q =>
      Nat.le_trans (seenAfter_draws_le prover tell own q step.1 step.2)
        (seenAlong_draws_le prover tell own rest _)

/-- **No two draws of one run of the verifier ask one question**: on a path of the verifier of
a derived scheme under its own lines in the asked world, two requests at a draw's occurrence,
at two steps of the path, do not have the same operands. The second's transcript records at
least one draw more than the first's. No hypothesis beyond that the scheme is derived. -/
theorem Derived.verifier_questions_apart {d : L.DerivedPart} (some_ : L.derived = some d)
    (service : Key) {ins : HList (RV M L.verifier) L.entry.ins}
    {pre mid post : List (Process.Step (RSig M))} {asked asked' : Key}
    {hearers hearers' : List Role} {at' at'' at_ at_' : Occurrence} {n n' : Nat}
    {operands : List V.Ty} {payload : HList M.Val operands} {τ' τ'' : V.Ty}
    {reply : M.Val τ'} {reply' : M.Val τ''}
    {e : PathEnd (RSig M) Stop (HList (RV M L.verifier) L.entry.outs)}
    (path : Process.Path
      (underRoles (L.verifierLines M (.asked service) ins)
        (roleMeaning M L.admitted.program L.callee L.verifier [] ins))
      (pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ ::
        (mid ++ ⟨.own (.request asked') hearers' at'' operands payload τ'', reply'⟩ :: post))
      e)
    (draw : drawOf Lines.tells at' = some (at_, n))
    (draw' : drawOf Lines.tells at'' = some (at_', n')) : False := by
  have follows := Derived.verifier_asks some_ service ins
  have first := Process.Follows.at_path _ follows (Process.Path.arrives path)
    (fun _ _ => trivial)
  have path₂ : Process.Path
      (underRoles (L.verifierLines M (.asked service) ins)
        (roleMeaning M L.admitted.program L.callee L.verifier [] ins))
      ((pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ :: mid) ++
        ⟨.own (.request asked') hearers' at'' operands payload τ'', reply'⟩ :: post) e := by
    rw [List.append_assoc]
    exact path
  have second := Process.Follows.at_path _ follows (Process.Path.arrives path₂)
    (fun _ _ => trivial)
  obtain ⟨_, _, ⟨base, counts, ends, _⟩, _, transcript, made, same⟩ := first at_ n draw
  obtain ⟨_, _, ⟨base', counts', ends', _⟩, _, transcript', made', same'⟩ :=
    second at_' n' draw'
  have pair := same.symm.trans same'
  have carried := eq_of_heq (Sigma.mk.inj pair).2
  injection carried with _ _ _ rest
  injection rest with _ _ one _
  subst one
  have recorded := Derived.transcriptOf_draws made
  have recorded' := Derived.transcriptOf_draws made'
  have up := Seen.draws_afterDraw ends
  have up' := Seen.draws_afterDraw ends'
  have after : Process.stateAlong (seenAfter M L.prover Lines.tellsVerifier Lines.tells)
      ([], false)
      (pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ :: mid) =
      Process.stateAlong (seenAfter M L.prover Lines.tellsVerifier Lines.tells)
        (Seen.afterDraw M
          (Process.stateAlong (seenAfter M L.prover Lines.tellsVerifier Lines.tells) ([], false)
            pre) at_ n (countOf τ')) mid := by
    rw [Process.stateAlong_append]
    show Process.stateAlong _
      (seenAfter M L.prover Lines.tellsVerifier Lines.tells _
        (.own (.request asked) hearers at' operands payload τ') reply) mid = _
    simp only [seenAfter, draw]
  have mono := seenAlong_draws_le L.prover Lines.tellsVerifier Lines.tells mid
    (Seen.afterDraw M
      (Process.stateAlong (seenAfter M L.prover Lines.tellsVerifier Lines.tells) ([], false)
        pre) at_ n (countOf τ'))
  have up'' : Seen.draws M (Seen.afterDraw M
      (Process.stateAlong (seenAfter M L.prover Lines.tellsVerifier Lines.tells) ([], false)
        (pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ :: mid))
      at_' n' (countOf τ'')).1 =
      Seen.draws M (Process.stateAlong (seenAfter M L.prover Lines.tellsVerifier Lines.tells)
        ([], false)
        (pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ :: mid)).1 + 1 :=
    up'
  rw [after] at up''
  have same_draws : Seen.draws M (Seen.afterDraw M (seenAlong M L pre) at_ n (countOf τ')).1 =
      Seen.draws M (Seen.afterDraw M
        (seenAlong M L (pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ ::
          mid)) at_' n' (countOf τ'')).1 := recorded.symm.trans recorded'
  have same_draws' : Seen.draws M (Seen.afterDraw M
      (Process.stateAlong (seenAfter M L.prover Lines.tellsVerifier Lines.tells) ([], false) pre)
      at_ n (countOf τ')).1 =
      Seen.draws M (Seen.afterDraw M
        (Process.stateAlong (seenAfter M L.prover Lines.tellsVerifier Lines.tells) ([], false)
          (pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ :: mid))
        at_' n' (countOf τ'')).1 := same_draws
  rw [after] at same_draws'
  omega

variable (M) in
/-- Whether a step is a request at the occurrence of a draw of the line. -/
def drawRequest (own : Key) (step : Process.Step (RSig M)) : Bool :=
  match step.1 with
  | .own (.request _) _ at' _ _ _ => (drawOf own at').isSome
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

/-- **The questions of the draws of one run of the verifier are all different**: on a path of
the verifier of a derived scheme under its own lines in the asked world, the operands of its
requests at a draw's occurrence, in order, have no two the same. No hypothesis beyond that the
scheme is derived. -/
theorem Derived.verifier_questions_nodup {d : L.DerivedPart} (some_ : L.derived = some d)
    (service : Key) {ins : HList (RV M L.verifier) L.entry.ins}
    {steps : List (Process.Step (RSig M))}
    {e : PathEnd (RSig M) Stop (HList (RV M L.verifier) L.entry.outs)}
    (path : Process.Path
      (underRoles (L.verifierLines M (.asked service) ins)
        (roleMeaning M L.admitted.program L.callee L.verifier [] ins))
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
                  have ka' : (drawOf Lines.tells at').isSome = true := ka
                  have kb' : (drawOf Lines.tells at'').isSome = true := kb
                  obtain ⟨⟨at_, n⟩, draw⟩ := Option.isSome_iff_exists.mp ka'
                  obtain ⟨⟨at_', n'⟩, draw'⟩ := Option.isSome_iff_exists.mp kb'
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
