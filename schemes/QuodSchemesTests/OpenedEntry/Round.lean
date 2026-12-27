module

public import Demonstrandum.Source.Round.Each
public import Demonstrandum.Source.Round.Ideal
public import Demonstrandum.Source.Round.Means
public import Demonstrandum.Source.Round.Steps
public import QuodSchemes.OpenedEntry.Evidence
public import QuodSchemes.OpenedEntry.Generated
public import Demonstrandum.Source.Round.Programs
import Demonstrandum.Semantics.Steps

/-!
# The opened entry as a round

The opening of an entry commits to a message, draws a block of three challenges, and decides by a
told check that asks the commitment at a position. It is in the class of rounds and it is no
plain one, so it is where the statements on a round meet a committed message.

- **They are true there.** The code of the opening is its round (`code`), by its author's own
  proofs of the hearing and of the decision. So no statement on a round is false at a committed
  message. With it the scheme's generated hearer, read at chunks, is in step with the round
  (`Demonstrandum.Source.Round.Code.hearer_inStep`).
- **The author's part** is what the check means behind the handle (`opening_judged`), and from it
  what the decision gives (`opening_gives`), the conditions with one error for the block
  (`openingArgument`), and the same with an error for each challenge (`openingEach`).
- **They reach the library.** The premise of the library's rule for a part, the number of blocks
  and the bound on an error come from the statements on a round (`route`), and the error is the
  one that the author's own proofs give.
- **Against what the author proves by hand**: the hearing of the round at payloads is the
  author's closed form (`round_idealHearing`), and the round accepts what the author's ideal
  decision accepts (`round_accepts_iff`).
- **The two cases that the theorem for the class takes.** The case of a committed message holds
  at the opening (`opening_committed`), by the node of its author, and the case of a row of
  challenges asks nothing of it (`opening_rows`). So the theorem for the class
  (`Demonstrandum.Source.Round.Code.of_cases`) gives its code (`code_of_cases`), and what a caller
  asks of it at the payloads heard (`opening_callable`). Neither takes a premise.
-/

namespace QuodSchemesTests.OpenedEntry.Round

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Commitment OracleSpec OracleComp
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Evidence

variable {I : Interpretation vocabulary}

/-! ## In the class, and what is read off -/

example : Round.isRound Opening.linked = true := by decide +kernel
example : Round.isPlain Opening.linked = false := by decide +kernel

/-- The wire of the opening. -/
theorem opening_wire : Round.wire Opening.linked [] =
    [.committed entriesLabel, .drawn (.bounded length), .drawn (.bounded length),
      .drawn (.bounded size)] := rfl

/-! ## The code of the opening is its round, by the proofs of its author -/

/-- What the run of the opening's public verifier returns, by its own hearing. -/
def packetHearing {Message : Type} (read : Reader I Message) :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  .hear fun message =>
    match read handleType message with
    | none => .reject
    | some name => .coin positionCoin fun first => .coin positionCoin fun second =>
      .coin targetCoin fun drawn =>
        .done (.tuple [.tuple [encode I.carrier handleType name, .nat first.val,
          .nat second.val, .nat drawn.val], .tuple [], .tuple [.tuple []]])

theorem packet_hearing {Message : Type} (read : Reader I Message) (claim : Val I.carrier) :
    hearingOfBy I read (openingExport.verifiersRun I [] claim) = packetHearing read := by
  change hearingOfBy I read (Opening.linked.run I Opening.linked.source.signature.verifiers
    ([] ++ List.range Opening.linked.source.signature.roles.length)
    (claim :: Opening.linked.source.signature.verifiers.map fun _ => .tuple [])) = _
  rw [show Opening.linked.source.signature.verifiers = [1] from rfl,
    show Opening.linked.source.signature.roles.length = 2 from rfl]
  simp only [Opening.linked, ResolvedDescription.run, opening_view]
  rw [ite_eq_left (Nat.zero_le _), ite_eq_left (by rfl)]
  simp only [View.run, LocalBlock.steps, LocalBlock.results, Local.runs, Local.run,
    LocalPlace.operation, LocalPlace.action, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, hearing_node, handle_at, position_at, target_at]
  rw [hearingAtBy_handleNode]
  refine congrArg Hearing.hear (funext fun message => ?_)
  cases read handleType message <;> rfl

/-- What the round gives at the entries of a transcript: the told check passed, the empty tuple. -/
theorem opening_outputAt (known : Known I) (claim handle first second drawn : Val I.carrier) :
    Round.outputAt I known Opening.linked [] claim [handle, first, second, drawn] =
      judgedBy I known
          (meaning I accepts.linked [] [handle, first, second, drawn, claim] >>= checked) >>=
        fun _ => pure (.tuple []) := by
  let bench : Bench I :=
    ⟨[], ⟨[], meanings I [] [(accepts.linked, [])], packageMeanings I [] []⟩, []⟩
  have unfolded : Round.outputAt I known Opening.linked [] claim [handle, first, second, drawn] =
      Round.settles known bench [.hearHandle entries.key ⟨[], []⟩, .given position,
        .given position, .given target, .check 0 [] [3, 2, 1, 0, 4],
        .shared (.compute unit (.tuple []))] [claim] [handle, first, second, drawn] >>= fun held =>
          OptionT.mk (some held[0]?) := rfl
  rw [unfolded]
  simp only [Round.settles, actionMeaning, callMeaning, inScope, orEnd, List.getElem?_cons_zero,
    List.getElem?_cons_succ, pure_bind, bench, meanings_cons, meanings_nil, valuesAt,
    List.mapM_nil, evalExpression, bind_assoc]
  rfl

/-- The hearing of the round that is read off the description. -/
def openingRound {Message : Type} (read : Reader I Message) :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf I)
      (Round.Values I (Name OracleLabel) (Round.wire Opening.linked [])) :=
  .hear fun message =>
    match read handleType message with
    | none => .reject
    | some name => .coin positionCoin fun first => .coin positionCoin fun second =>
      .coin targetCoin fun drawn => .done (Handle.name name, first, second, drawn, ())

theorem openingRound_heard {Message : Type} (read : Reader I Message) (claim : Val I.carrier) :
    (Round.interaction (Round.Reading.names read) (Round.Behind.names (Round.nothingKnown I)) []
      Opening.linked []).hearing claim = openingRound read := by
  refine congrArg Hearing.hear (funext fun message => ?_)
  change ((read handleType message).map Handle.name).elim Hearing.reject _ = _
  cases read handleType message <;> rfl

theorem returned {α β : Type} {process : OptionT Option α} {value result : β}
    (found : (process >>= fun _ => pure value) = pure result) : value = result := by
  rcases process with _ | _ | _ <;> cases found
  rfl

/-- **The code of the opening is the round read off its description**, by its author's own
proofs. -/
theorem code : Round.Code I openingExport [] where
  runs read claim := by
    rw [packet_hearing]
    change Hearing.InStep _ _ ((Round.interaction (Round.Reading.names read)
      (Round.Behind.names (Round.nothingKnown I)) [] Opening.linked []).hearing claim)
    rw [openingRound_heard]
    refine .hear fun message => ?_
    cases read handleType message with
    | none => exact .reject
    | some name =>
      refine .coin positionCoin fun first => .coin positionCoin fun second =>
        .coin targetCoin fun drawn => .done ⟨.tuple [], [.tuple []], rfl, rfl, ?_⟩
      intro known result found
      change Round.outputAt I known Opening.linked [] claim [_, _, _, _] = _ at found
      rw [opening_outputAt] at found
      exact returned found
  decides known claim values := by
    obtain ⟨name, first, second, drawn, ⟨⟩⟩ := values
    change judgedBy I known (linkedDecision I Opening.linked [] claim (.tuple [_, _, _, _])) =
      Round.outputAt I known Opening.linked [] claim [_, _, _, _]
    rw [opening_decision, opening_outputAt]
    simp only [judgedBy_bind, judgedBy_pure, bind_assoc]
  typed known claim values output found := by
    obtain ⟨name, first, second, drawn, ⟨⟩⟩ := values
    change Round.outputAt I known Opening.linked [] _ [_, _, _, _] = _ at found
    rw [opening_outputAt] at found
    exact ⟨(), (returned found).symm⟩

/-- **The generated hearer of the scheme, read at chunks, is in step with the round**: the
general statement on a generated hearer (`Round.Code.hearer_inStep`) at the opening. The scheme's
own `hearing_same` ends at the hearing that it writes by hand. -/
example (profile : Nat) (claim : Val I.carrier) :
    Hearing.InStep (fun transcript values =>
        transcript = Val.tuple (Round.fields Round.byName _ [] values))
      (hearingOfBy I (heardChunk I profile) (meaning I hearer [] [claim]))
      (Round.hears (Round.Reading.names (heardChunk I profile)) Round.byName
        (benchOf I Opening.linked []) (Round.scaleOf Opening.linked [])
        (Round.publicView Opening.linked).body.steps [] [claim]) :=
  code.hearer_inStep stagePrograms.heard rfl (heardChunk I profile) claim

/-! ## The author's part -/

section Author

variable {Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-- **What the check of the opening means behind its handle**: whether the payload's answer at the
sum of the positions passes. The check asks the handle at that position, and the payload answers. -/
theorem opening_judged (claim : Bool) (payload : Payload entriesLabel) (first second : Fin length)
    (drawn : Fin size) :
    judgedBy I ((Round.Behind.payloads read).answers [⟨entriesLabel, payload⟩])
      (meaning I accepts.linked [] [encode I.carrier handleType ⟨0⟩, .nat first.val,
        .nat second.val, .nat drawn.val, .bool claim]) =
      pure (.bool (passes (answerNat (read entriesLabel payload (positionAt (first + second))))
        drawn claim)) := by
  refine (congrArg (judgedBy I _) (accepts_meaning claim ⟨0⟩ first second drawn)).trans ?_
  refine (judgedBy_query (value := read entriesLabel payload (positionAt (first + second)))
    (queryNode_query ⟨0⟩ (first + second)) (by simp [Round.Behind.payloads]) rfl _).trans ?_
  exact judgedBy_pure _

/-- **What the decision of the opening gives** at a claim, a payload, two positions and a natural:
the empty tuple, where the payload's answer at the sum of the positions passes the check. -/
theorem opening_gives (claim : Bool) (payload : Payload entriesLabel) (first second : Fin length)
    (drawn : Fin size) :
    Round.gives (Round.Behind.payloads read) Opening.linked [] claim
        (payload, first, second, drawn, ()) =
      if passes (answerNat (read entriesLabel payload (positionAt (first + second)))) drawn claim
        then some () else none :=
  Round.gives_of_outcomes (Round.Behind.payloads read)
    [some (.bool (passes (answerNat (read entriesLabel payload (positionAt (first + second))))
      drawn claim)), some (.tuple [])]
    (And.intro (Round.valueOf_eq_some.mpr (opening_judged read claim payload first second drawn))
      fun _ => And.intro (Round.valueOf_pure _ _) trivial)
    (by
      generalize passes (answerNat (read entriesLabel payload (positionAt (first + second))))
        drawn claim = passed
      cases passed <;> rfl)

/-- **The decision of the opening asks nothing that the payload behind its handle does not
answer**, at a Boolean claim. -/
theorem opening_settles (claim : Bool)
    (values : Round.Values I Payload (Round.wire Opening.linked [])) :
    Settled (Round.outputAt I ((Round.Behind.payloads read).answers (Round.committed _ [] values))
      Opening.linked [] (.bool claim)
      (Round.fields (Round.Behind.payloads read).name _ [] values)) :=
  match values with
  | ((payload : Payload entriesLabel), (first : Fin length), (second : Fin length),
      (drawn : Fin size), ()) =>
    Round.settled_of_outcomes
      [some (.bool (passes (answerNat (read entriesLabel payload (positionAt (first + second))))
        drawn claim)), some (.tuple [])]
      (And.intro (Round.valueOf_eq_some.mpr (opening_judged read claim payload first second drawn))
        fun _ => And.intro (Round.valueOf_pure _ _) trivial)
      (by simp)

/-- The conditions of the opening: the claim is true, and after the block of the two positions and
the natural the claim is true or the natural is the payload's answer at the sum of the positions. -/
def openingPoints (claim : Bool) :
    Round.Points I Payload false (Round.wire Opening.linked []) :=
  (claim = true, fun payload : Payload entriesLabel => (claim = true,
    fun (first second : Fin length) (drawn : Fin size) =>
      claim = true ∨
        answerNat (read entriesLabel payload (positionAt (first + second))) = drawn.val))

variable [∀ type, SampleableType (CoinOf I type)]

/-- **The author's part**, with one error for the block of three challenges. Of the code it says
what the check gives (`opening_gives`), and nothing else. -/
noncomputable def openingArgument : Round.Argument (Round.Behind.payloads read) Opening.linked []
    (fun claim : Bool => claim = true) (fun _ => True) where
  points := openingPoints read
  errors := (1 / (size : ENNReal), ())
  start _ held := held
  sound claim payload := ⟨id, fun coins fails => Round.Points.after_le coins fun first =>
      Round.Points.after_le coins.2 fun second => (Round.prEvent_after_last _ _).trans_le
        ((prEvent_mono _ _ _ fun _ held => held.resolve_left fails).trans (guess_le _)),
    fun _ _ _ => trivial⟩
  finish claim := fun (payload, first, second, drawn, ()) output accepted _ => by
    have given := (opening_gives read claim payload first second drawn).symm.trans accepted
    split at given
    · rename_i passed
      exact ((passes_iff _ _ _).mp passed).symm.imp_left And.left
    · cases given

/-- The same with an error for each challenge: the two positions cost nothing, for no condition
stands on them. -/
noncomputable def openingEach : Round.Argument (Round.Behind.payloads read) Opening.linked []
    (fun claim : Bool => claim = true) (fun _ => True) :=
  Round.Each.argument
    (points := fun claim : Bool => (claim = true, fun payload : Payload entriesLabel =>
      (claim = true, fun first : Fin length => (claim = true, fun second : Fin length =>
        (claim = true, fun drawn : Fin size => claim = true ∨
          answerNat (read entriesLabel payload (positionAt (first + second))) = drawn.val)))))
    (errors := (0, 0, 1 / (size : ENNReal), ())) (start := fun _ held => held)
    (sound := fun _ _ => ⟨id,
      fun _ fails => (prEvent_eq_zero_of_forall_not _ _ fun _ => fails).le, fun _ =>
      ⟨fun _ fails => (prEvent_eq_zero_of_forall_not _ _ fun _ => fails).le, fun _ =>
        ⟨fun _ fails => (prEvent_mono _ _ _ fun _ held => held.resolve_left fails).trans
          (guess_le _), fun _ => trivial⟩⟩⟩)
    (finish := (openingArgument read).finish)

end Author

/-! ## The library's route, from the round -/

section Route

variable {Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-- **The premise of the library's rule for a part** (`Exported.ideal_inside`), from the statements
on a round: the opening at the payloads heard is in step with its round. -/
example (profile : Nat) (Salt : OracleLabel → Type) :
    ∀ claim : Val I.carrier, Hearing.InStep (fun packet values => ∀ output,
        (openingExport.detailedAt I (heardChunk I profile) (payloadsHeard (List UInt8) Salt read)
          []).accepts (claim, []) packet output →
        (Round.part (Round.Reading.payloads Salt (heardChunk I profile))
          (Round.Behind.payloads read) Opening.linked []
            (Handles OracleLabel (Salted Salt Payload))).accepts (claim, []) values
              (Round.outputClaim (Round.Behind.payloads read) Opening.linked [] claim values) ∧
          output.1 = Round.outputClaim (Round.Behind.payloads read) Opening.linked [] claim values)
      ((openingExport.detailedAt I (heardChunk I profile) (payloadsHeard (List UInt8) Salt read)
        []).hearing (claim, []))
      ((Round.part (Round.Reading.payloads Salt (heardChunk I profile))
        (Round.Behind.payloads read) Opening.linked []
          (Handles OracleLabel (Salted Salt Payload))).hearing (claim, [])) :=
  code.ideal_inStep rfl (Round.hearsHandles_heardChunk I profile)
    (Round.hearsPlain_heardChunk I profile) Salt

/-- The opening is one block of challenges, read off its wire. -/
example : Round.blocks false (Round.wire Opening.linked []) = 1 := rfl

variable [∀ type, SampleableType (CoinOf I type)] [DecidableEq (Val I.carrier)]
  {ι : Type} {prim : OracleSpec.{0, 0} ι} {Com Evidence : OracleLabel → Type}
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  (provider : Opening.Rules prim Com Payload (QueryPosition I) (AnswerOf I) Evidence)
  (drawing : Drawing (CoinTypeOf vocabulary) (CoinOf I))

/-- **The author's route of the opening**: the three premises of the library's route, that
acceptance closes the output relation, the number of blocks and the bound on an error, come from
the statements on a round. -/
noncomputable def route (profile : Nat) :
    Route ((openingExport.names I (heardChunk I profile) []).idealGame Com provider.read drawing
      (fun claim => ∃ witness,
        Round.reads I .bool (fun claim : Bool => claim = true) claim witness)) [] :=
  (openingArgument provider.read).route provider drawing code rfl
    (Round.hearsHandles_heardChunk I profile) (Round.hearsPlain_heardChunk I profile)
    (fun _ => trivial) (largest := 1 / (size : ENNReal)) ⟨le_rfl, trivial⟩

/-- Its error is the one that the author's own proofs give (`evidence_error`). -/
example (profile : Nat) (budget : Budget) : (route provider drawing profile).error budget [] =
    ((budget cells + 1 : Nat) : ENNReal) * (drawing.ratio * (1 / (size : ENNReal))) := rfl

end Route

/-! ## The two cases of the theorem for the class, at the opening -/

/-- **The case of a committed message holds at the opening**: the step that hears the commitment
stands at the node of its author, whose reply is a handle of the label. -/
theorem opening_committed : Round.CommittedStands I Opening.linked [] :=
  Round.committedStands_of_each fun message member => by
    rw [show Round.commitments (Round.publicView Opening.linked).body.steps =
      [(entries.key, ⟨[], []⟩)] from rfl] at member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨handleNode, handle_at _ _, rfl, rfl⟩

/-- **The case of a row of challenges asks nothing of the opening**, which has none. -/
theorem opening_rows : Round.RowFollows I Opening.linked [] :=
  Round.rows_of_none (by decide +kernel)

/-- **The code of the opening is its round, by the theorem for the class**: of the two cases
that it takes, the first holds here and the second asks nothing. -/
theorem code_of_cases : Round.Code I openingExport [] :=
  .of_cases openingExport rfl (by decide +kernel) opening_committed opening_rows

section Callable

variable {Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-- **What a caller asks of the opening**, at the payloads heard and a Boolean claim, before any
message is committed. -/
theorem opening_callable (profile : Nat) (Salt : OracleLabel → Type) (claim : Bool) :
    openingExport.CallableAt I (heardChunk I profile) (payloadsHeard (List UInt8) Salt read) []
      (.bool claim, []) :=
  Round.callableAt_of_cases openingExport rfl (by decide +kernel) opening_committed opening_rows
    (Round.keeps_payloads (Round.hearsHandles_heardChunk I profile)
      (Round.hearsPlain_heardChunk I profile) read) (before := []) rfl
    (opening_settles read claim)

end Callable

/-! ## Against what the author proves by hand -/

section Hand

variable {Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-- **The hearing of the round at payloads is the author's closed form** (`idealHearing`), with the
author's transcript. -/
theorem round_idealHearing (profile : Nat) (Salt : OracleLabel → Type) (claim : Val I.carrier) :
    Hearing.InStep (fun values transcript => ∃ held : Salted Salt Payload entriesLabel,
        ∃ (first second : Fin length) (drawn : Fin size),
          values = (held.2, first, second, drawn, ()) ∧
            transcript = (openedView first second drawn, [⟨entriesLabel, held⟩]))
      ((Round.atPayloads Salt (heardChunk I profile) read Opening.linked []).hearing claim)
      idealHearing := by
  refine .hear fun message => ?_
  cases message with
  | plain _ => exact .reject
  | oracle label held =>
    by_cases same : label = entriesLabel
    · subst same
      have taken : (Round.Reading.payloads Salt (heardChunk I profile)).committed []
          entriesLabel (.oracle entriesLabel held) = some held.2 := by
        simp only [Round.Reading.payloads, dite_true]
        rfl
      change Hearing.InStep _ (((Round.Reading.payloads Salt (heardChunk I profile)).committed []
        entriesLabel (.oracle entriesLabel held)).elim Hearing.reject _) _
      rw [taken]
      simp only [dite_true]
      exact .coin positionCoin fun first => .coin positionCoin fun second =>
        .coin targetCoin fun drawn => .done ⟨held, first, second, drawn, rfl, rfl⟩
    · have missed : (Round.Reading.payloads Salt (heardChunk I profile)).committed []
          entriesLabel (.oracle label held) = none := by
        simp only [Round.Reading.payloads, same, dite_false]
      change Hearing.InStep _ (((Round.Reading.payloads Salt (heardChunk I profile)).committed []
        entriesLabel (.oracle label held)).elim Hearing.reject _) _
      rw [missed]
      simp only [same, dite_false]
      exact .reject

/-- **What the round accepts is what the author's ideal decision accepts** (`ideal_accepts_iff`). -/
theorem round_accepts_iff (profile : Nat) (claim : Bool) (held : Unit × Payload entriesLabel)
    (first second : Fin length) (drawn : Fin size) :
    (∃ output, (Round.atPayloads Unsalted (heardChunk I profile) read Opening.linked []).accepts
        (.bool claim) (held.2, first, second, drawn, ()) output) ↔
      ((idealNames I profile).acceptance.ideal (fun _ => Unit) read).accepts ([], claim)
        (openedView first second drawn, [⟨entriesLabel, held⟩]) () := by
  refine Iff.trans ?_ (ideal_accepts_iff read profile ([], claim) held first second drawn).symm
  have accepts_iff (output : Val I.carrier) := code.accepts_iff_gives (I := I)
    (Round.Reading.payloads Unsalted (heardChunk I profile)) (Round.Behind.payloads read) claim
    (held.2, first, second, drawn, ()) output
  have given := opening_gives read claim held.2 first second drawn
  constructor
  · rintro ⟨output, accepted⟩
    obtain ⟨result, gave, -⟩ := (accepts_iff output).mp accepted
    have passed := given.symm.trans gave
    by_contra fails
    rw [ite_eq_right fails] at passed
    cases passed
  · intro passed
    exact ⟨_, (accepts_iff _).mpr ⟨(), given.trans (ite_eq_left passed), rfl⟩⟩

end Hand

end QuodSchemesTests.OpenedEntry.Round
