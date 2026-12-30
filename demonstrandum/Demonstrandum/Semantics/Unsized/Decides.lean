module

public import Demonstrandum.Semantics.Unsized.Decision
import Demonstrandum.Semantics.Checked.Larger
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Types.Instantiate

/-!
# A decision means the function that it is as typed code
-/

namespace Demonstrandum.Unsized

open Quod.Datum

section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- A process that gives a good value, ends with a fault, or rejects where `refused` holds. -/
def Judges {α : Type} (refused : Prop) (good : α → Prop) (process : Process I α) : Prop :=
  (∃ value, process = pure value ∧ good value) ∨ process = exit .fault ∨
    (process = exit .reject ∧ refused)

/-- What holds of a run by parts holds of the run. -/
def judging (refused : Prop) : ProcessRule I where
  holds := Judges refused
  pure good := .inl ⟨_, rfl, good⟩
  bind := by
    rintro α β p q process rest (⟨value, rfl, good⟩ | rfl | ⟨rfl, holds⟩) next
    · rw [pure_bind]
      exact next value good
    · exact .inr (.inl (exit_bind _ _))
    · exact .inr (.inr ⟨exit_bind _ _, holds⟩)

theorem Gives.judges {α : Type} {refused : Prop} {good : α → Prop} {process : Process I α}
    (gives : Gives good process) : Judges refused good process :=
  gives.imp_right .inl

theorem Judges.mono {α : Type} {refused other : Prop} {good : α → Prop} {process : Process I α}
    (judged : Judges refused good process) (weaker : refused → other) :
    Judges other good process :=
  judged.imp_right (·.imp_right (·.imp_right weaker))

/-- A run that follows a value or none: it gives the value where there is one and rejects where
there is none, or ends with a fault. -/
abbrev Follows {β : Type} (is : Val I.carrier → β → Prop) (known : Option β)
    (process : Process I (Val I.carrier)) : Prop :=
  Judges (known = none) (fun found => ∃ value, known = some value ∧ is found value) process

theorem Follows.bind {β γ : Type} {first : Val I.carrier → β → Prop} {is : Val I.carrier → γ → Prop}
    {known : Option β} {next : β → Option γ} {process : Process I (Val I.carrier)}
    {rest : Val I.carrier → Process I (Val I.carrier)} (follows : Follows first known process)
    (after : ∀ found value, first found value → Follows is (next value) (rest found)) :
    Follows is (known.bind next) (process >>= rest) := by
  rcases follows with ⟨found, rfl, value, rfl, isValue⟩ | rfl | ⟨rfl, rfl⟩
  · rw [pure_bind]
    exact after found value isValue
  · exact .inr (.inl (exit_bind _ _))
  · exact .inr (.inr ⟨exit_bind _ _, rfl⟩)

theorem Gives.follows {β : Type} {first : Val I.carrier → Prop} {is : Val I.carrier → β → Prop}
    {result : Option β} {process : Process I (Val I.carrier)}
    {rest : Val I.carrier → Process I (Val I.carrier)} (gives : Gives first process)
    (after : ∀ found, first found → Follows is result (rest found)) :
    Follows is result (process >>= rest) :=
  (judging _).bind gives.judges after

/-! ## Loops whose rounds may reject -/

theorem passAt_none {σ : Type} {step : Nat → σ → Option σ} {first : σ} {done : Nat}
    (ended : passAt step first done = none) :
    (more : Nat) → passAt step first (done + more) = none
  | 0 => ended
  | more + 1 => by
    rw [← Nat.add_assoc, passAt, passAt_none ended more]
    rfl

theorem follows_loop {state : Shape} {naturals indices : List Nat}
    {values read : List (Val I.carrier)} {bound : Size} {initial : Nat} {over : List Nat}
    {round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)}
    {start : Val I.carrier} (begins : values[initial]? = some start)
    (taken : valuesAt values over = some read)
    (step : Nat → state.Value I.carrier → Option (state.Value I.carrier))
    (first : state.Value I.carrier) (is : state.Is start first)
    (each : ∀ (done : Nat) (items : List (Val I.carrier)) (held : Val I.carrier)
      (known : state.Value I.carrier), itemsAt read done = some items → state.Is held known →
        Follows (fun found next => (Shape.tuple [state, .tuple []]).Is found (next, (), ()))
          (step done known) (round done (bound.tidy naturals indices - done - 1) held items)) :
    Follows (fun found last => (Shape.tuple [state, .sequence (.tuple [])]).Is found
        (last, fun _ => (), ())) (passAt step first (bound.tidy naturals indices))
      (loopMeaning naturals indices values bound initial over round) := by
  dsimp only [loopMeaning, loopRounds]
  rw [begins, taken, sized_eq, ← Size.tidy_eq]
  by_cases within : bound.wellScoped naturals.length indices.length = true
  · rw [ite_eq_left within]
    refine (judging _).map ((judging _).rounds_hold (bound.tidy naturals indices) _
      (fun done held => ∃ known, passAt step first done = some known ∧ state.Is held known)
      (fun done one => (Shape.tuple []).Is one ()) (fun done held isGood => ?_) start
        ⟨first, rfl, is⟩) ?_
    · obtain ⟨known, reached, isKnown⟩ := isGood
      cases same : itemsAt read done.val with
      | none => exact .inr (.inl rfl)
      | some items =>
        refine (judging _).bind ((each done.val items held known same isKnown).mono ?_) ?_
        · intro ended
          have now : passAt step first (done.val + 1) = none := by
            rw [passAt, reached]
            exact ended
          have later := passAt_none now (bound.tidy naturals indices - (done.val + 1))
          rwa [Nat.add_sub_cancel' (Nat.succ_le_of_lt done.isLt)] at later
        · rintro _ ⟨next, goes, _, rfl, one, _, rfl, isNext, _, _, rfl, two, rfl⟩
          exact .inl ⟨_, rfl, ⟨next, by rw [passAt, reached]; exact goes, isNext⟩, two⟩
    · rintro ⟨last, items⟩ ⟨⟨known, reached, isKnown⟩, all⟩
      exact ⟨known, reached, _, rfl, _, _, rfl, isKnown, _, _, rfl, is_ofFn all, rfl⟩
  · rw [ite_eq_right within]
    exact .inr (.inl rfl)

/-! ## Statements and definitions -/

/-- A check gives the empty tuple where the truth value is true, and rejects where it is false. -/
theorem evalStatement_check {environment : Environment I} {naturals indices : List Nat}
    {values : List (Val I.carrier)} {statement : Statement} {place : Nat}
    (is : checkOf statement = some place) {holds : Bool}
    (here : values[place]? = some (.bool holds)) :
    evalStatement I environment naturals statement indices values =
      if holds = true then pure (.tuple []) else exit .reject := by
  unfold checkOf at is
  split at is
  · cases is
    rw [evalStatement_branch, here]
    cases holds with
    | false => exact exit_bind _ _
    | true => rfl
  · cases is

variable {table : List Primitive} {functions : Primitive.Values I.carrier table}

theorem Judged.follows (agree : Interprets I table functions) {scope : List Shape} {shape : Shape}
    (judged : Judged table scope shape) :
    ∀ {β : Type} (is : Val I.carrier → β → Prop) (environment : Environment I) (own : List Nat)
      (slots : List (Resolved × List Size)), environment.slots = meanings I own slots →
        ∀ (statements : List Statement) (last : Nat), judged.fits slots statements last = true →
          ∀ (naturals indices : List Nat) (values : List (Val I.carrier))
            (known : Shape.Values I.carrier scope), Shape.AllAre scope values known →
              ∀ (next : shape.Value I.carrier → Option β)
                (rest : Val I.carrier → Process I (Val I.carrier)),
                (∀ found value, shape.Is found value → Follows is (next value) (rest found)) →
                  Follows is (judged.value functions I.equal naturals indices known next)
                    (evalStatements I environment naturals statements last indices values >>=
                      rest) := by
  induction judged with
  | result place =>
    intro β is environment own slots _ statements last fits naturals indices values known are next
      rest after
    cases statements with
    | cons => cases fits
    | nil =>
      obtain rfl := of_decide_eq_true fits
      obtain ⟨value, here, isValue⟩ := place.found are
      rw [evalStatements_nil, here]
      exact after value _ isValue
  | compute value more more_follows =>
    intro β is environment own slots filled statements last fits naturals indices values known are
      next rest after
    cases statements with
    | nil => cases fits
    | cons statement others =>
      cases statement with
      | compute type written =>
        obtain ⟨here, there⟩ := Bool.and_eq_true_iff.mp fits
        rw [evalStatements_cons, evalStatement_compute, bind_assoc]
        exact (gives_orEnd
          (value.right agree environment naturals indices are written here)).follows
            fun found isFound => more_follows is environment own slots filled others last there
              naturals indices _ _ ⟨_, _, rfl, isFound, are⟩ next rest after
      | _ => cases fits
  | call callee sizes arguments more more_follows =>
    intro β is environment own slots filled statements last fits naturals indices values known are
      next rest after
    cases statements with
    | nil => cases fits
    | cons statement others =>
      cases statement with
      | call type slot given positions =>
        obtain ⟨both, there⟩ := Bool.and_eq_true_iff.mp fits
        obtain ⟨here, same⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨rfl, rfl⟩ := of_decide_eq_true same
        rw [evalStatements_cons, evalStatement_call, bind_assoc]
        split at here
        · rename_i body place inner called
          obtain ⟨found, taken, those⟩ := arguments.found are
          exact (call_holds filled called taken (holds := Gives _) (.inr rfl)
            fun environment filled => callee.gives agree environment [] inner filled body place here
              _ [] _ _ (onto_are _ those rfl)).follows fun found isFound =>
                more_follows is environment own slots filled others last there naturals indices _ _
                  ⟨_, _, rfl, isFound, are⟩ next rest after
        · cases here
      | _ => cases fits
  | ask callee sizes arguments more callee_follows more_follows =>
    intro β is environment own slots filled statements last fits naturals indices values known are
      next rest after
    cases statements with
    | nil => cases fits
    | cons statement others =>
      cases statement with
      | call type slot given positions =>
        obtain ⟨both, there⟩ := Bool.and_eq_true_iff.mp fits
        obtain ⟨here, same⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨rfl, rfl⟩ := of_decide_eq_true same
        rw [evalStatements_cons, evalStatement_call, bind_assoc]
        split at here
        · rename_i body place inner called
          obtain ⟨found, taken, those⟩ := arguments.found are
          refine (call_holds filled called taken (holds := Follows (Shape.Is _) _) (.inr (.inl rfl))
            fun environment filled => ?_).bind fun found value isFound =>
              more_follows is environment own slots filled others last there naturals indices _ _
                ⟨_, _, rfl, isFound, are⟩ next rest after
          rw [← bind_pure (evalStatements _ _ _ _ _ _ _)]
          exact callee_follows _ environment [] inner filled body place here _ [] _ _
            (onto_are _ those rfl) some pure fun found value isFound =>
              .inl ⟨found, rfl, value, rfl, isFound⟩
        · cases here
      | _ => cases fits
  | demand subject more more_follows =>
    intro β is environment own slots filled statements last fits naturals indices values known are
      next rest after
    cases statements with
    | nil => cases fits
    | cons statement others =>
      obtain ⟨here, there⟩ := Bool.and_eq_true_iff.mp fits
      obtain ⟨_, stands, rfl⟩ := subject.found are
      rw [evalStatements_cons, evalStatement_check (of_decide_eq_true here) stands]
      unfold Judged.value
      by_cases holds : (show Bool from subject.value known) = true
      · rw [ite_eq_left holds, ite_eq_left holds, pure_bind]
        exact more_follows is environment own slots filled others last there naturals indices _ _
          ⟨_, _, rfl, ⟨_, rfl, rfl⟩, are⟩ next rest after
      · rw [ite_eq_right holds, ite_eq_right holds, exit_bind, exit_bind]
        exact .inr (.inr ⟨rfl, rfl⟩)
  | loop bound initial over body more body_follows more_follows =>
    intro β is environment own slots filled statements last fits naturals indices values known are
      next rest after
    cases statements with
    | nil => cases fits
    | cons statement others =>
      cases statement with
      | loop type rounds carried start read item inner =>
        obtain ⟨statements, place⟩ := inner
        obtain ⟨both, there⟩ := Bool.and_eq_true_iff.mp fits
        obtain ⟨same, here⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true same
        obtain ⟨first, begins, isFirst⟩ := initial.found are
        obtain ⟨found, taken, each⟩ := over.found are
        rw [evalStatements_cons, evalStatement_loop, bind_assoc]
        refine (follows_loop begins taken _ _ isFirst fun done items held value same isHeld =>
          ?_).bind fun found value isFound => more_follows is environment own slots filled others
            last there naturals indices _ _ ⟨_, _, rfl, isFound, are⟩ next rest after
        rw [evalBody_mk, ← bind_pure (evalStatements _ _ _ _ _ _ _)]
        exact body_follows _ environment own slots filled statements place here naturals _ _ _
          ⟨_, _, rfl, isHeld, each done items same⟩ _ pure fun found value isFound =>
            .inl ⟨found, rfl, value.1, rfl, isFound⟩
      | _ => cases fits

end

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {table : List Primitive}
  {functions : Primitive.Values I.carrier table}

/-- The process that gives a value, or rejects where there is none. -/
@[expose] def orReject {α : Type} (found : Option α) : Process I α :=
  found.elim (exit .reject) pure

/-- **The code of a decision means the decision.** Where a decision as typed code is a definition in
hand that the check passes, the definition at typed arguments gives the value of the decision,
written at the type of the result, and rejects where there is none. The check is asked at a
vocabulary that the interpretation's holds. -/
theorem Judgement.meaning_eq {part : Vocabulary} (holds : vocabulary.holds part = true)
    (agree : Interprets I table functions) (missing : (key : Key) → I.carrier key)
    {judgement : Judgement table} {program : Resolved} (is : judgement.is program = true)
    {statement : Bool} (checked : program.checked part statement = true) (given : List Nat)
    (counted : given.length = program.signature.naturals)
    (arguments : ElAll I.carrier (Ty.tidyAll given [] [] program.signature.parameters)) :
    meaning I program given (encodeAll I.carrier _ arguments) =
      orReject ((judgement.value functions I.equal given
        (Shape.loosenAll missing judgement.parameters _ arguments)).map
          (judgement.result.write (program.signature.result.tidy given [] []))) := by
  have types := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp is).1
  revert arguments
  rw [Ty.tidyAll_eq, Ty.tidy_eq]
  intro arguments
  have safe := meaning_safe I statement program (program.checked_of_holds holds checked) given
    (encodeAll I.carrier _ arguments) counted
    (by rw [groundAll, ← Ty.evalAll_eq_map]; exact readsAll_encodeAll I _ arguments)
  have follows : Follows (judgement.result.Is) (judgement.value functions I.equal given
      (Shape.loosenAll missing judgement.parameters _ arguments))
      (meaning I program given (encodeAll I.carrier _ arguments)) := by
    have same := (Bool.and_eq_true_iff.mp is).2
    split at same
    · rename_i statements last slots of_program
      refine meaning_holds of_program (.inr (.inl rfl)) fun environment filled => ?_
      rw [← bind_pure (evalStatements _ _ _ _ _ _ _)]
      exact judgement.body.follows agree _ environment [] slots filled statements last same given []
        _ _ (onto_are _ (Shape.are_loosenAll missing judgement.parameters _
          (Shape.atAll_eval given [] _ _ types.1 []) arguments) rfl) some pure
            fun found value isFound => .inl ⟨found, rfl, value, rfl, isFound⟩
    · cases same
  rcases follows with ⟨value, same, known, reached, right⟩ | fault | ⟨same, none⟩
  · rw [same] at safe ⊢
    have reads : Reads I (program.signature.result.eval given [] []) value := safe
    obtain ⟨typed, _, rfl⟩ := written_of_reads I _ _ reads
    rw [reached]
    exact congrArg pure
      (Shape.encode_eq_write _ _ (Shape.at_eval given [] _ _ types.2 []) typed _ right)
  · rw [fault] at safe
    exact absurd rfl (show Ending.fault ≠ .fault from safe)
  · rw [same, none]
    rfl

end

end Demonstrandum.Unsized
