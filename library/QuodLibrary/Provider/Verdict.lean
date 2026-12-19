module

public import QuodLibrary.Provider.Checks
public import QuodLibrary.Provider.Handlers
public import QuodLibrary.Provider.Wrapper

/-!
# The decision under the answers and the verdict after the hearing, on typed states

After the hearing, the verifier in hand runs the stage's decision under the provider's answers,
from the state that the hearing gave, and then checks what was opened. This module says what
those two definitions of code mean at what the hearing gives with a typed state written: the
stage's decision with its queries answered from the state, and then the walk of the checks of
the same state.

**The answers at a state** (`answersAt`) are the typed answers as a handler without a state: at
the kind's query, the typed lookup of the state at the name and the position of the typed
request, read at the node's reply type, and a rejection where the lookup finds nothing; every
other operation and every end passed on. The typed answers keep the state at every operation
(`typedAnswers_keeps`), so a run under them ends at the state it started from and is the
program under the answers at that state (`typedAnswers_run`). That is what lets the checks
walk the state that the hearing gave.

**The law of the code** (`providerDecisionCode_run`, `providerVerdictCode_run`): in an
environment whose first slot is the stage's decision and whose first package is installed as a
handler that the typed answers simulate, the run of the decision's code at what the hearing
gave, a transcript with a typed state written, is the stage's decision under the answers at the
state, with the state written beside its output. In an environment whose first slot gives that
and whose second is the typed check, the run of the verdict's code is that decision and then
the checks of the state, with the decision's output.

**At a share of a commitment** (`CommitmentShare.deciding_meaning`,
`CommitmentShare.verdict_meaning`) the two are the meanings of the decision under the answers
(`decidingUnder`), which the verifier in hand gives the line's reader as its decision, and of
the verdict after the hearing (`verdictUnder`), which the law of a provider's code is stated
at: where the interpretation's vocabulary holds the description's, the naturals are as many as
the description's, and the answers are installed.

SKELETON: real. Owed and not stated here: that what the hearing under the provider gives is a
transcript with a typed state written; what the answers at that state and the walk of its
checks read as in the theory; and the same law of the wrapper around the line's verifier. Each
is a part of the law of a provider's code (`QuodLibrary.Provider.providerCodeLaw`).
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp

public section

/-! ## The answers at a state -/

section Answers

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  {handles openings : Nat}

/-- **The answers at a typed state**, at a kind, as a handler without a state: at the kind's
query, the typed lookup of the state at the name and the position of the typed request, read at
the node's reply type, and a rejection where the lookup finds nothing. Every other operation
and every end is passed on. -/
@[expose] def answersAt (agree : El I.carrier comG → El I.carrier comG → Bool) (key : Key)
    (state : El I.carrier (stateG comG itemG more handles openings)) :
    QueryImpl (signature I) (Process I) :=
  ⟨fun
    | .inl operation =>
      if operation.declaration.key = .ofKind key .query then
        match operation.query? with
        | none => exit .fault
        | some request =>
          match stateAnswer agree state request.2.1
              (askedOf (encode I.carrier _ request.2.2.val)) with
          | none => exit .reject
          | some answer =>
            orEnd (inScope (decode I.carrier operation.reply (encode I.carrier itemG answer)))
      else perform operation
    | .inr which => (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which))⟩

/-- The typed answers keep the state at every operation: from a state, an operation is answered
as the answers at the state answer it, with the state beside the answer. -/
theorem typedAnswers_keeps (agree : El I.carrier comG → El I.carrier comG → Bool) (key : Key)
    (state : El I.carrier (stateG comG itemG more handles openings))
    (query : (signature I).Domain) :
    (typedAnswers agree key query).run state =
      (·, state) <$> answersAt agree key state query := by
  match query with
  | .inl operation =>
    simp only [typedAnswers, answersAt, StateT.run_mk]
    by_cases asks : operation.declaration.key = .ofKind key .query
    · simp only [asks, ↓reduceIte]
      cases operation.query? with
      | none => exact ((map_eq_bind_pure_comp _ _ _).trans (exit_bind _ _)).symm
      | some request =>
        dsimp only
        generalize stateAnswer agree state request.2.1
          (askedOf (encode I.carrier _ request.2.2.val)) = found
        cases found with
        | none => exact ((map_eq_bind_pure_comp _ _ _).trans (exit_bind _ _)).symm
        | some answer => rfl
    · simp only [asks, ↓reduceIte]
  | .inr which =>
    simp [typedAnswers, answersAt]

/-- **A run under the typed answers ends at the state it started from**: it is the program
under the answers at that state, with the state beside its value. -/
theorem typedAnswers_run (agree : El I.carrier comG → El I.carrier comG → Bool) (key : Key)
    {α : Type} (program : Process I α)
    (state : El I.carrier (stateG comG itemG more handles openings)) :
    (simulateQ (typedAnswers agree key) program).run state =
      (·, state) <$> simulateQ (answersAt agree key state) program :=
  run_of_keeps _ state _ (typedAnswers_keeps agree key state) program

end Answers

/-! ## The law of the code -/

section Law

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  {handles openings : Nat}
  (agree : El I.carrier comG → El I.carrier comG → Bool) (key : Key)
  (environment : Environment I) (naturals : List Nat)

/-- **The run of the decision's code at what the hearing gave**, a transcript with a typed
state written, is the stage's decision under the answers at the state, with the state written
beside its output: in an environment whose first slot is the stage's decision and whose first
package is installed as a handler that the typed answers simulate. -/
theorem providerDecisionCode_run (decide : Meaning I)
    (slot : environment.slots[0]? = some decide)
    (install : PackageMeaning I) (package : environment.packages[0]? = some install)
    (handler : QueryImpl.Stateful (signature I) (Demonstrandum.operations I) (Val I.carrier))
    (installed : install [] [] = .ok handler)
    (law : Simulates (underPackage I handler) (typedAnswers agree key)
      (encode I.carrier (stateG comG itemG more handles openings)))
    (transcript output written : Ty) (claim said : Val I.carrier)
    (state : El I.carrier (stateG comG itemG more handles openings)) :
    (providerDecisionCode naturals.length transcript output written claim
        (.tuple [said, encode I.carrier _ state])).run I environment naturals [] =
      (fun out => Val.tuple [out, encode I.carrier _ state]) <$>
        simulateQ (answersAt agree key state) (decide naturals [claim, said]) := by
  unfold providerDecisionCode
  simp only [Code.run_compute, Code.run_ret, Expression.value, projectAt, inScope, orEnd,
    pure_bind, bind_pure, List.getElem?_cons_zero, List.getElem?_cons_succ, Code.run_under,
    Code.run_call]
  rw [callAt_known environment naturals [] 0 _ _ decide naturals slot
      (sized_parameters naturals),
    underAt_known environment naturals [] 0 [] [] _ _ install [] handler package rfl installed,
    ← law.run, typedAnswers_run, Functor.map_map, Functor.map_map]
  rfl

/-- **The run of the verdict's code** is the decision under the provider and then the checks of
the state, with the decision's output: in an environment whose first slot, at the claim and
what the hearing gave, gives a process's output with a typed state written, and whose second
slot is the typed check. -/
theorem providerVerdictCode_run
    (checks : El I.carrier comG → El I.carrier (openedG itemG more) → Process I Bool)
    (deciding : Meaning I) (first : environment.slots[0]? = some deciding)
    (statics : List Size) (sizes : List Nat) (callee : Meaning I)
    (found : environment.slots[1]? = some callee)
    (counted : ∀ indices, statics.mapM (sized naturals indices) = .ok sizes)
    (called : ∀ root opening,
      callee sizes [encode I.carrier comG root, encode I.carrier _ opening] =
        Val.bool <$> checks root opening)
    (output com opening : Ty) (claim heard : Val I.carrier)
    (state : El I.carrier (stateG comG itemG more handles openings))
    (decided : Process I (Val I.carrier))
    (gives : deciding naturals [claim, heard] =
      (fun out => Val.tuple [out, encode I.carrier _ state]) <$> decided) :
    (providerVerdictCode naturals.length output com opening statics handles openings claim
        heard).run I environment naturals [] =
      decided >>= fun out => stateChecks checks state >>= fun _ => pure out := by
  unfold providerVerdictCode
  rw [Code.run_call, callAt_known environment naturals [] 0 _ _ deciding naturals first
    (sized_parameters naturals), gives, bind_map_left]
  exact bind_congr fun out => checkedAfter_run checks environment naturals statics sizes callee
    found counted called [] output com opening out state

end Law

/-! ## At a share of a commitment -/

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [DecidableEq D] [SampleableType D]
  {a : ProviderTable v X Seed A D} {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The decision under the answers, at what the hearing gave**, a transcript with a typed
state written: the stage's decision with its queries answered from the state, where two
commitments agree as they read as one commitment of the theory, and the state written beside
its output. -/
theorem CommitmentShare.deciding_meaning {kind : KindDecl}
    (share : CommitmentShare a code C label) (vocabulary : Vocabulary)
    (signature : DescriptionSignature) (decision : Resolved) (handles openings : Nat)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (held : v.holds vocabulary = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals)
    {handler : QueryImpl.Stateful (Demonstrandum.signature a.library.interpretation)
      (Demonstrandum.operations a.library.interpretation)
      (Val a.library.interpretation.carrier)}
    (installed : packageMeaning a.library.interpretation
      (answersOf code vocabulary handles openings kind item length) [] [] = .ok handler)
    (claim said : Val a.library.interpretation.carrier)
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings)) :
    meaning a.library.interpretation
        (decidingUnder code vocabulary signature decision
          (answersOf code vocabulary handles openings kind item length) handles openings)
        naturals [claim, .tuple [said, encode a.library.interpretation.carrier _ state]] =
      (fun out => Val.tuple [out, encode a.library.interpretation.carrier _ state]) <$>
        simulateQ (answersAt share.agree kind.key state)
          (meaning a.library.interpretation decision naturals [claim, said]) := by
  rw [decidingUnder, meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, List.map_nil, eval,
    providerDecision, held, counted, List.length_cons, List.length_nil, beq_self_eq_true,
    Bool.and_self, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine (providerDecision_run a.library.interpretation _ naturals [] vocabulary
    signature.naturals signature.claim signature.transcript signature.output decision.signature
    (answersOf code vocabulary handles openings kind item length).signature
    (stateOf code handles openings) claim _).trans ?_
  rw [← counted]
  exact providerDecisionCode_run share.agree kind.key _ naturals
    (meaning a.library.interpretation decision) rfl _ rfl handler installed
    (share.answersSimulates vocabulary handles openings kind item length shaped installed)
    _ _ _ claim said state

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The verdict after the hearing, at what the hearing gave**, a transcript with a typed
state written: the stage's decision with its queries answered from the state, and then the
theory's check of each opening of each handle made against the handle's commitment, with the
decision's output. -/
theorem CommitmentShare.verdict_meaning {kind : KindDecl}
    (share : CommitmentShare a code C label) (vocabulary : Vocabulary)
    (signature : DescriptionSignature) (decision : Resolved) (handles openings : Nat)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (held : v.holds vocabulary = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals)
    {handler : QueryImpl.Stateful (Demonstrandum.signature a.library.interpretation)
      (Demonstrandum.operations a.library.interpretation)
      (Val a.library.interpretation.carrier)}
    (installed : packageMeaning a.library.interpretation
      (answersOf code vocabulary handles openings kind item length) [] [] = .ok handler)
    (claim said : Val a.library.interpretation.carrier)
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings)) :
    meaning a.library.interpretation
        (verdictUnder code vocabulary signature
          (decidingUnder code vocabulary signature decision
            (answersOf code vocabulary handles openings kind item length) handles openings)
          handles openings)
        naturals [claim, .tuple [said, encode a.library.interpretation.carrier _ state]] =
      simulateQ (answersAt share.agree kind.key state)
          (meaning a.library.interpretation decision naturals [claim, said]) >>= fun out =>
        stateChecks share.checks state >>= fun _ => pure out := by
  rw [verdictUnder, meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, List.map_nil, eval,
    providerVerdict, held, counted, List.length_cons, List.length_nil, beq_self_eq_true,
    Bool.and_self, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine (providerVerdict_run a.library.interpretation _ naturals [] vocabulary
    signature.naturals signature.claim signature.transcript signature.output
    (decidingUnder code vocabulary signature decision
      (answersOf code vocabulary handles openings kind item length) handles openings).signature
    code.check.signature code.com code.opening code.statics handles openings claim _).trans ?_
  rw [← counted]
  exact providerVerdictCode_run _ naturals share.checks
    (meaning a.library.interpretation (decidingUnder code vocabulary signature decision
      (answersOf code vocabulary handles openings kind item length) handles openings)) rfl
    code.statics share.sizes (meaning a.library.interpretation code.check) rfl
    (share.sized naturals)
    (fun root opening => (share.check_law root opening).trans (Functor.map_map _ _ _).symm)
    _ _ _ claim _ state _
    (share.deciding_meaning vocabulary signature decision handles openings item length shaped
      held naturals counted installed claim said state)

end Share

end

end QuodLibrary.Provider
