module

public import Demonstrandum.Source.Total
public import Demonstrandum.Theory.Compose.Complete
public import QuodSchemes.RepeatedRound.Datum
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Frame
import Quod.Bytes.Natural.Laws

/-!
# A round repeated: the round and its records

The records of the protocol are computed from the records of one round, through the protocol's
blocks (`QuodSchemes.RepeatedRound.Loop`); this module is the round.

A round is at a top value, and its challenge is a natural below the size, one more than the top
value (`challengeSize`). One round, as what the scheme exports, is an interaction computed from
its description: its hearing is the fold of its hearer, a said value and then a drawn value
(`round_hearing`). Its decision is its check (`round_decision`): where the claim is true the
output claim is true, and where it is false the check compares the bytes of the two values by the
unit's equality of bytes, so where the interpretation applies that equality as its law
(`SameBytes`), the output claim is that the claim holds or the two values are the same
(`round_decides`, from the injectivity of the format of a natural); at a claim that is no Boolean
it gives nothing. Its record is at the relation that the claim is true, in and out, with the
error one in the size at its one block: a false claim becomes true only where the value said is
the coin drawn after it (`roundSound`), and the round exports it (`roundEvidence`).

The record of completeness of a round needs no law of the unit: at a true claim the check gives
true before it compares anything. The prover of a round says its value, and the round's output
claim is true whatever the coin, so the round is complete with no error at the relation that the
claim is true, of the prover's value (`roundComplete`).
-/

namespace QuodSchemes.RepeatedRound.Protocol

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

@[expose] public section

attribute [local instance] emptyTupleDefault

/-! ## What the scheme exports -/

/-- What the scheme exports of one round. -/
def roundExport : Exported vocabulary := ⟨roundLinked, by decide +kernel⟩

/-- What the scheme exports of the loop of rounds. -/
def repeatedExport : Exported vocabulary := ⟨repeatedLinked, by decide +kernel⟩

variable {I : Interpretation vocabulary}

/-- What a decision of the scheme asks: nothing, since the vocabulary has no kind of oracle
message, so every answer is the empty tuple. -/
def noAnswers : QueryImpl (Asks I) Id := ⟨fun _ => ()⟩

/-! ## The challenge -/

/-- The size of a challenge at a top value, as the descriptions compute it at that value. -/
def challengeSize (top : Nat) : Nat := (sizeAt 0).eval [top] []

/-- The size of a challenge is one more than the top value. -/
theorem challengeSize_eq (top : Nat) : challengeSize top = top + 1 := by
  simp [challengeSize, sizeAt, Size.eval_add, Size.eval_parameter, Size.eval_literal]

theorem challengeSize_pos (top : Nat) : 0 < challengeSize top := by
  rw [challengeSize_eq]
  omega

/-- The coin type of a challenge at a top value. -/
def challengeCoin (top : Nat) : CoinTypeOf vocabulary :=
  ⟨.bounded (challengeSize top), decide_eq_true (challengeSize_pos top)⟩

/-! ## The hearing of a round -/

theorem said_admitted (top : Nat) :
    admits vocabulary Core.receive [] [.bounded (challengeSize top)] = true := by
  rw [challengeSize_eq]
  rfl

theorem drawn_admitted (top : Nat) :
    admits vocabulary Core.coin [] [.bounded (challengeSize top)] = true := by
  rw [challengeSize_eq]
  rfl

/-- The node at which a round hears the value said. -/
def saidNode (top : Nat) : Operation I :=
  ⟨Core.receive, [], [.bounded (challengeSize top)], said_admitted top, ()⟩

/-- The node at which a round draws its coin. -/
def drawnNode (top : Nat) : Operation I :=
  ⟨Core.coin, [], [.bounded (challengeSize top)], drawn_admitted top, ()⟩

/-- At the top value, the step of a round that hears stands at the node of the value said. -/
theorem said_at (top : Nat) (families : List (List Nat → GroundTy)) (addresses : List Nat) :
    nodeAt (I := I) families (top :: addresses) [] Core.receive.key ⟨[], [challenge 0]⟩ =
      some (saidNode top) := by
  have typed : Ty.eval (top :: addresses) families [] (challenge 0) =
      .bounded (challengeSize top) := rfl
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind,
    show vocabulary.operationInScope? Core.receive.key = some Core.receive from rfl]
  rw [dite_eq_left_of_eq_true (eq_true (said_admitted top))]
  rfl

/-- At the top value, the step of a round that draws stands at the node of the coin. -/
theorem drawn_at (top : Nat) (families : List (List Nat → GroundTy)) (addresses : List Nat) :
    nodeAt (I := I) families (top :: addresses) [] Core.coin.key ⟨[], [challenge 0]⟩ =
      some (drawnNode top) := by
  have typed : Ty.eval (top :: addresses) families [] (challenge 0) =
      .bounded (challengeSize top) := rfl
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind,
    show vocabulary.operationInScope? Core.coin.key = some Core.coin from rfl]
  rw [dite_eq_left_of_eq_true (eq_true (drawn_admitted top))]
  rfl

/-- The hearing of a round at a top value and a reader: a value below the size is said, and then
a coin below the size is drawn; the transcript is the two. A message that does not read as such
a value is a rejection. -/
def roundHearing {Message : Type} (top : Nat) (read : Reader I Message) :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  .hear fun said =>
    match read (.bounded (challengeSize top)) said with
    | none => .reject
    | some value => .coin (challengeCoin top) fun drawn =>
      .done (.tuple [.nat value.val, .nat drawn.val])

/-- The node of a said value, read as a hearing: a message read as a value below the size. -/
theorem hearingAtBy_saidNode {Message α : Type} (top : Nat) (read : Reader I Message)
    (after : El I.carrier (saidNode (I := I) top).reply →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α) :
    hearingAtBy I read (saidNode top) after = .hear fun message =>
      match read (.bounded (challengeSize top)) message with
      | none => .reject
      | some value => after value := by
  unfold hearingAtBy
  refine (ite_eq_left
    (rfl : Core.hearsValue (saidNode (I := I) top).declaration.key = true)).trans ?_
  congr 1
  funext message
  split
  · rename_i value found
    rw [show read (.bounded (challengeSize top)) message = some value from found]
  · rename_i found
    rw [show read (.bounded (challengeSize top)) message = none from found]

/-- The view of a round's public verifier: it hears the value said and draws the coin, and
then computes the check of the claim and the two, which is its output claim. -/
theorem round_view : round.view [1] = .ok ⟨[unit, .bool], .mk
    [.hear (challenge 0), .draw (challenge 0), .shared (.call .bool 0 [.parameter 0] [3, 1, 0]),
      .shared (.compute unit (.tuple []))] [1, 0]⟩ :=
  rfl

/-- The run of a round's public verifier at a claim: the meaning of its view at the top value
and the addresses of the two roles, of the claim and no witness. -/
abbrev roundRun (I : Interpretation vocabulary) (top : Nat) (claim : Val I.carrier) :
    Process I (Val I.carrier) :=
  roundLinked.run I [1] [top, 0, 1] [claim, .tuple []]

/-- **What the run of a round's verifier hears**, at any reader, top value and claim: a value
is said and a coin drawn, and then the verifier computes its check of the claim and the two;
where the check gives a value, the run gives the two as its transcript, that value as its
output claim, and the empty result of its role. -/
theorem roundRun_hearing {Message : Type} (top : Nat) (read : Reader I Message)
    (claim : Val I.carrier) :
    hearingOfBy I read (roundRun I top claim) = .hear fun message =>
      match read (.bounded (challengeSize top)) message with
      | none => .reject
      | some said => .coin (challengeCoin top) fun drawn =>
        (hearingOfBy I read (meaning I (.mk passes 0 [] [] [] []) [top]
            [claim, .nat said.val, .nat drawn.val])).map fun output =>
          .tuple [.tuple [.nat said.val, .nat drawn.val], output, .tuple [.tuple []]] := by
  simp only [roundRun, roundLinked, ResolvedDescription.run, round_view]
  rw [ite_eq_left (Nat.zero_le _), ite_eq_left (by rfl)]
  simp only [View.run, LocalBlock.steps, LocalBlock.results, Local.runs, Local.run,
    LocalPlace.operation, LocalPlace.action, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, hearing_node, List.drop_zero, List.nil_append, List.cons_append,
    said_at, drawn_at]
  rw [hearingAtBy_saidNode]
  refine congrArg Hearing.hear (funext fun message => ?_)
  cases read (.bounded (challengeSize top)) message with
  | none => rfl
  | some said =>
    have sizes : List.mapM (sized [top, 0, 1] []) [Size.parameter 0] =
        (Except.ok [top] : Except Ending (List Nat)) := by
      simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
    simp only [callMeaning, meanings_cons, meanings_nil, sizes, valuesAt, inScope, orEnd,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.mapM_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.take_zero, Bytes.ok_bind,
      evalExpression, hearingOfBy_bind, Hearing.map_eq_bind]
    rfl

/-- **The hearing of a round at a claim**, at any reader and top value: a value is said and a
coin drawn, and then the round's verifier computes its check of the claim and the two; the
transcript is the two where the check gives a value. -/
theorem round_hearing_check {Message : Type} (top : Nat) (read : Reader I Message)
    (claim : Val I.carrier) :
    publicHearing I read roundLinked [top] claim = .hear fun message =>
      match read (.bounded (challengeSize top)) message with
      | none => .reject
      | some said => .coin (challengeCoin top) fun drawn =>
        (hearingOfBy I read
          (meaning I (.mk passes 0 [] [] [] []) [top]
            [claim, .nat said.val, .nat drawn.val])).map fun _ =>
            .tuple [.nat said.val, .nat drawn.val] := by
  have run : publicHearing I read roundLinked [top] claim =
      (hearingOfBy I read (roundRun I top claim)).map wireOf := publicHearing_eq ..
  rw [run, roundRun_hearing]
  refine congrArg Hearing.hear (funext fun message => ?_)
  beta_reduce
  cases read (.bounded (challengeSize top)) message with
  | none => rfl
  | some said =>
    refine congrArg (Hearing.coin (challengeCoin top)) (funext fun drawn => ?_)
    simp only [Hearing.map_eq_bind, Hearing.bind_assoc]
    rfl

/-- A path that a round's hearing follows to an end: a message that reads as a value below the
size, and a coin; the transcript is the two. -/
theorem roundHearing_done {Message : Type} {top : Nat} {read : Reader I Message}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)} {transcript : Val I.carrier}
    (found : (roundHearing top read).advance path = some (.done transcript)) :
    ∃ (message : Message) (said drawn : Fin (challengeSize top)),
      path = [.heard message, .coin (challengeCoin top) drawn] ∧
        read (.bounded (challengeSize top)) message = some said ∧
        transcript = .tuple [.nat said.val, .nat drawn.val] := by
  rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
  · cases found
  · rename_i message
    simp only [roundHearing, Hearing.advance] at found
    split at found
    · rcases rest with _ | ⟨_, _⟩ <;> cases found
    · rename_i said reads
      rcases rest with _ | ⟨_ | ⟨type, drawn⟩, rest⟩
      · cases found
      · cases found
      · simp only [Hearing.advance] at found
        split at found
        · rename_i same
          subst same
          rcases rest with _ | ⟨_, _⟩
          · cases found
            exact ⟨message, said, drawn, rfl, reads, rfl⟩
          · cases found
        · cases found
  · cases found

/-- A path along which a round's hearing stands at a coin: one message that reads as a value
below the size. -/
theorem roundHearing_atCoin {Message : Type} {top : Nat} {read : Reader I Message}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)}
    {hearing : Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)}
    (found : (roundHearing top read).advance path = some hearing)
    (coin : hearing.atCoin = true) :
    ∃ (message : Message) (said : Fin (challengeSize top)), path = [.heard message] ∧
      read (.bounded (challengeSize top)) message = some said ∧
        hearing = .coin (challengeCoin top) fun drawn =>
          .done (.tuple [.nat said.val, .nat drawn.val]) := by
  rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
  · cases found
    cases coin
  · rename_i message
    simp only [roundHearing, Hearing.advance] at found
    split at found
    · rcases rest with _ | ⟨_, _⟩
      · cases found
        cases coin
      · cases found
    · rename_i said reads
      rcases rest with _ | ⟨_ | ⟨type, drawn⟩, rest⟩
      · cases found
        exact ⟨message, said, rfl, reads, rfl⟩
      · cases found
      · simp only [Hearing.advance] at found
        split at found
        · rename_i same
          subst same
          rcases rest with _ | ⟨_, _⟩
          · cases found
            cases coin
          · cases found
        · cases found
  · cases found

/-- A round's hearing has one block. -/
theorem roundHearing_blocks {Message : Type} (top : Nat) (read : Reader I Message) :
    (roundHearing top read).blocksAtMost 1 := by
  intro message
  change (match read (.bounded (challengeSize top)) message with
    | none => .reject
    | some value => .coin (challengeCoin top) fun drawn =>
      .done (.tuple [.nat value.val, .nat drawn.val]) :
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)).blocksAtMost 1
  split
  · trivial
  · exact fun _ => trivial

/-- What a round hears at a claim that is no Boolean: a value and a coin, and then a rejection,
since the check of the round's verifier branches on the claim. -/
def roundRefusal {Message : Type} (top : Nat) (read : Reader I Message) :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  .hear fun said =>
    match read (.bounded (challengeSize top)) said with
    | none => .reject
    | some _ => .coin (challengeCoin top) fun _ => .reject

/-- No path takes a round at a claim that is no Boolean to an end. -/
theorem roundRefusal_done {Message : Type} {top : Nat} {read : Reader I Message}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)} {transcript : Val I.carrier}
    (found : (roundRefusal top read).advance path = some (.done transcript)) : False := by
  rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
  · cases found
  · simp only [roundRefusal, Hearing.advance] at found
    split at found
    · rcases rest with _ | ⟨_, _⟩ <;> cases found
    · rcases rest with _ | ⟨_ | ⟨type, drawn⟩, rest⟩
      · cases found
      · cases found
      · simp only [Hearing.advance] at found
        split at found
        · rcases rest with _ | ⟨_, _⟩ <;> cases found
        · cases found
  · cases found

/-- A path along which a round at a claim that is no Boolean stands at a coin: one message that
reads as a value below the size. -/
theorem roundRefusal_atCoin {Message : Type} {top : Nat} {read : Reader I Message}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)}
    {hearing : Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)}
    (found : (roundRefusal top read).advance path = some hearing)
    (coin : hearing.atCoin = true) :
    ∃ (message : Message) (said : Fin (challengeSize top)), path = [.heard message] ∧
      read (.bounded (challengeSize top)) message = some said ∧
        hearing = .coin (challengeCoin top) fun _ => .reject := by
  rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
  · cases found
    cases coin
  · rename_i message
    simp only [roundRefusal, Hearing.advance] at found
    split at found
    · rcases rest with _ | ⟨_, _⟩
      · cases found
        cases coin
      · cases found
    · rename_i said reads
      rcases rest with _ | ⟨_ | ⟨type, drawn⟩, rest⟩
      · cases found
        exact ⟨message, said, rfl, reads, rfl⟩
      · cases found
      · simp only [Hearing.advance] at found
        split at found
        · rcases rest with _ | ⟨_, _⟩
          · cases found
            cases coin
          · cases found
        · cases found
  · cases found

/-- The block at the coin of a round at a claim that is no Boolean: one uniform coin below the
size. -/
theorem block_refused [∀ type, SampleableType (CoinOf I type)] {Message : Type} (top : Nat) :
    Hearing.block (.coin (challengeCoin top) fun _ => .reject :
        Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)) =
      (fun drawn => ([.coin (challengeCoin top) drawn], .reject)) <$>
        ($ᵗ (CoinOf I (challengeCoin top))) := by
  simp only [Hearing.block, map_eq_bind_pure_comp]
  rfl

/-- The block at the coin of a round: one uniform coin below the size. -/
theorem block_drawn [∀ type, SampleableType (CoinOf I type)] {Message : Type} (top : Nat)
    (said : Fin (challengeSize top)) :
    Hearing.block (.coin (challengeCoin top) fun drawn =>
        .done (.tuple [.nat said.val, .nat drawn.val]) :
        Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)) =
      (fun drawn => ([.coin (challengeCoin top) drawn],
          .done (.tuple [.nat said.val, .nat drawn.val]))) <$>
        ($ᵗ (CoinOf I (challengeCoin top))) := by
  simp only [Hearing.block, map_eq_bind_pure_comp]
  rfl

/-! ## The decision of a round -/

/-- The law of the unit's equality of bytes as an interpretation applies it: the field `same`
of `QuodLibrary.Transport.LineFunctions`, which an installation of the unit gives. -/
def SameBytes (I : Interpretation vocabulary) : Prop :=
  ∀ left right : ByteArray, I.apply QuodLibrary.Transport.same.key ⟨[], []⟩
    [.bytes left, .bytes right] = .ok (.bool (decide (left.data.toList = right.data.toList)))

/-- The bytes of a challenge in the core format: the bytes of its natural. -/
theorem written_challenge (top : Nat) (value : Fin (challengeSize top)) :
    I.apply Core.formatWrite.key ⟨[0], [Ty.family [top] [] [] (challenge 0)]⟩ [.nat value.val] =
      .ok (.bytes ⟨(Bytes.writeNatural value.val).toArray⟩) :=
  I.apply_formatWrite 0 (Ty.family [top] [] [] (challenge 0)) value

/-- The check of a round is the branch on its claim. -/
private theorem passes_fits (top : Nat) (claim said drawn : Val I.carrier) :
    (vocabulary.holds passes.vocabulary && [top].length == passes.signature.naturals &&
      [claim, said, drawn].length == passes.signature.parameters.length) = true := by
  have holds : vocabulary.holds passes.vocabulary = true := by decide +kernel
  rw [holds]
  rfl

/-- At a true claim, the check of a round gives true: it compares nothing. -/
theorem passes_true (top : Nat) (said drawn : Val I.carrier) :
    meaning I (.mk passes 0 [] [] [] []) [top] [.bool true, said, drawn] = pure (.bool true) := by
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  rw [ite_eq_left_iff.mpr (fun no => absurd (passes_fits top _ said drawn) no)]
  simp only [passes, evalBody_mk, evalStatements_cons, evalStatement_branch, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, branchMeaning, evalArm_succ, evalArm_zero, evalStatement_compute,
    evalExpression, orEnd, evalStatements_nil, inScope, pure_bind]

/-- At a claim that is no Boolean, the check of a round ends with a fault: it branches on the
claim. -/
theorem passes_faults (top : Nat) {claim : Val I.carrier} (notBool : ∀ bit, claim ≠ .bool bit)
    (said drawn : Val I.carrier) :
    meaning I (.mk passes 0 [] [] [] []) [top] [claim, said, drawn] = exit .fault := by
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  rw [ite_eq_left_iff.mpr (fun no => absurd (passes_fits top claim said drawn) no)]
  simp only [passes, evalBody_mk, evalStatements_cons, evalStatement_branch, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  cases claim with
  | bool bit => exact absurd rfl (notBool bit)
  | _ => exact exit_bind _ _

/-- **The check of a round** at a Boolean claim and two values below the size, where the
interpretation applies the unit's equality of bytes as its law: that the claim holds or the two
values are the same. The bytes of a natural below the size are those of the natural, and two
naturals are written as the same bytes only where they are the same. -/
theorem passes_meaning (same : SameBytes I) (top : Nat) (claim : Bool)
    (said drawn : Fin (challengeSize top)) :
    meaning I (.mk passes 0 [] [] [] []) [top] [.bool claim, .nat said.val, .nat drawn.val] =
      pure (.bool (claim || said == drawn)) := by
  cases claim with
  | true => exact passes_true top _ _
  | false =>
    rw [meaning_mk]
    simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
      packageMeanings_nil, List.map_nil]
    unfold eval
    rw [ite_eq_left_iff.mpr (fun no => absurd (passes_fits top _ _ _) no)]
    have sizes : List.mapM (sized [top] []) [Size.literal 0] =
        (Except.ok [0] : Except Ending (List Nat)) := by
      simp [sized_literal]
    simp only [passes, evalBody_mk, evalStatements_cons, evalStatement_branch, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, branchMeaning, evalArm_zero, evalStatement_compute,
      evalExpression, written, sizes, valuesAt, inScope, List.mapM_nil, List.map_cons,
      List.map_nil, Bytes.ok_bind, orEnd, pure_bind]
    rw [written_challenge top said, written_challenge top drawn]
    simp only [evalStatements_nil, inScope, orEnd, List.getElem?_cons_zero, Bool.false_or,
      pure_bind]
    rw [same]
    simp only [bind_pure]
    have equal : decide (Bytes.writeNatural said.val = Bytes.writeNatural drawn.val) =
        (said == drawn) := by
      by_cases equal : said = drawn
      · subst equal
        simp
      · rw [beq_false_of_ne equal]
        exact decide_eq_false fun written =>
          equal (Fin.ext (Bytes.writeNatural_injective _ _ written))
    rw [equal]

/-! ## What the check gives, with no law -/

/-- The check of a round performs nothing: it ends with a value or with no value. -/
theorem passes_orEnd (top : Nat) (claim said drawn : Val I.carrier) :
    ∃ outcome, meaning I (.mk passes 0 [] [] [] []) [top] [claim, said, drawn] =
      orEnd outcome :=
  Effects.orEnd_of_only
    (Effects.of_checked I false (.mk passes 0 [] [] [] []) (by decide +kernel) [top]
      [claim, said, drawn])

/-- **What the check of a round gives** at a claim and two values: its value, or none where it
ends with no value. -/
def passed (top : Nat) (claim said drawn : Val I.carrier) : Option (Val I.carrier) :=
  answeredBy I noAnswers (meaning I (.mk passes 0 [] [] [] []) [top] [claim, said, drawn])

/-- The check of a round, read as deciding, gives what it gives whatever answers what it asks:
it asks nothing. -/
theorem passes_answered (answers : QueryImpl (Asks I) Id) (top : Nat)
    (claim said drawn : Val I.carrier) :
    answeredBy I answers (meaning I (.mk passes 0 [] [] [] []) [top] [claim, said, drawn]) =
      passed top claim said drawn := by
  obtain ⟨outcome, equal⟩ := passes_orEnd top claim said drawn
  rw [passed, equal, answeredBy_orEnd, answeredBy_orEnd]

/-- The check of a round, heard, is done with what it gives and rejects where it gives none: it
hears nothing. -/
theorem passes_heard {Message : Type} (read : Reader I Message) (top : Nat)
    (claim said drawn : Val I.carrier) :
    hearingOfBy I read (meaning I (.mk passes 0 [] [] [] []) [top] [claim, said, drawn]) =
      match passed top claim said drawn with
      | some value => .done value
      | none => .reject := by
  obtain ⟨outcome, equal⟩ := passes_orEnd top claim said drawn
  rw [passed, equal, answeredBy_orEnd]
  cases outcome with
  | ok value => rfl
  | error which => exact hearingOfBy_exit read which

/-- At a true claim the check gives true. -/
theorem passed_true (top : Nat) (said drawn : Val I.carrier) :
    passed top (.bool true) said drawn = some (.bool true) := by
  rw [passed, passes_true, answeredBy_pure]

/-- At a Boolean claim and two values below the size, where the interpretation applies the
unit's equality of bytes as its law, the check gives that the claim holds or the two values are
the same. -/
theorem passed_bool (same : SameBytes I) (top : Nat) (claim : Bool)
    (said drawn : Fin (challengeSize top)) :
    passed (I := I) top (.bool claim) (.nat said.val) (.nat drawn.val) =
      some (.bool (claim || said == drawn)) := by
  rw [passed, passes_meaning same, answeredBy_pure]

/-- At a claim that is no Boolean the check gives none. -/
theorem passed_faults (top : Nat) {claim : Val I.carrier} (notBool : ∀ bit, claim ≠ .bool bit)
    (said drawn : Val I.carrier) : passed top claim said drawn = none := by
  rw [passed, passes_faults top notBool, answeredBy_exit]

/-! ## The hearing of a round at a claim -/

/-- **A round heard, and what follows it**: a value is said and a coin drawn; where the round's
check of the claim and the two gives a value, what follows of that value and of the round's
transcript, the two. A message that does not read as a value below the size is a rejection, and
so is a check that gives none. -/
def roundThen {Message α : Type} (top : Nat) (read : Reader I Message) (claim : Val I.carrier)
    (after : Val I.carrier → Val I.carrier →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α) :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α :=
  .hear fun message =>
    match read (.bounded (challengeSize top)) message with
    | none => .reject
    | some said => .coin (challengeCoin top) fun drawn =>
      match passed top claim (.nat said.val) (.nat drawn.val) with
      | some next => after next (.tuple [.nat said.val, .nat drawn.val])
      | none => .reject

/-- What follows a round and what follows that is what follows the round. -/
theorem roundThen_bind {Message α β : Type} (top : Nat) (read : Reader I Message)
    (claim : Val I.carrier)
    (after : Val I.carrier → Val I.carrier →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α)
    (next : α → Hearing Message (CoinTypeOf vocabulary) (CoinOf I) β) :
    (roundThen top read claim after).bind next =
      roundThen top read claim fun value transcript => (after value transcript).bind next := by
  refine congrArg Hearing.hear (funext fun message => ?_)
  beta_reduce
  cases read (.bounded (challengeSize top)) message with
  | none => rfl
  | some said =>
    refine congrArg (Hearing.coin (challengeCoin top)) (funext fun drawn => ?_)
    beta_reduce
    cases passed top claim (.nat said.val) (.nat drawn.val) <;> rfl

/-- Two things that follow a round are the same thing where they are the same at every value
that the round's check gives and every transcript of two values below the size. -/
theorem roundThen_congr {Message α : Type} (top : Nat) (read : Reader I Message)
    (claim : Val I.carrier)
    {after other : Val I.carrier → Val I.carrier →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α}
    (same : ∀ (said drawn : Fin (challengeSize top)) (next : Val I.carrier),
      passed top claim (.nat said.val) (.nat drawn.val) = some next →
        after next (.tuple [.nat said.val, .nat drawn.val]) =
          other next (.tuple [.nat said.val, .nat drawn.val])) :
    roundThen top read claim after = roundThen top read claim other := by
  refine congrArg Hearing.hear (funext fun message => ?_)
  cases read (.bounded (challengeSize top)) message with
  | none => rfl
  | some said =>
    refine congrArg (Hearing.coin (challengeCoin top)) (funext fun drawn => ?_)
    cases gives : passed top claim (.nat said.val) (.nat drawn.val) with
    | none => rfl
    | some next => exact same said drawn next gives

/-- A round and then its end has one block: it hears before it draws its one coin. -/
theorem roundThen_blocks {Message α : Type} (top : Nat) (read : Reader I Message)
    (claim : Val I.carrier) (ended : Val I.carrier → Val I.carrier → α) :
    (roundThen top read claim fun next transcript => .done (ended next transcript) :
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α).blocksAtMost 1 := by
  intro message
  change (match read (.bounded (challengeSize top)) message with
    | none => .reject
    | some said => .coin (challengeCoin top) fun drawn =>
      match passed top claim (.nat said.val) (.nat drawn.val) with
      | some next => .done (ended next (.tuple [.nat said.val, .nat drawn.val]))
      | none => .reject :
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α).blocksAtMost 1
  split
  · trivial
  · intro drawn
    beta_reduce
    split <;> trivial

/-- **What the run of a round's verifier hears at any claim**, with no law of the unit: the
round, and then its transcript, the value of its check as its output claim, and the empty result
of its role. -/
theorem roundRun_heard {Message : Type} (top : Nat) (read : Reader I Message)
    (claim : Val I.carrier) :
    hearingOfBy I read (roundRun I top claim) = roundThen top read claim fun next transcript =>
      .done (.tuple [transcript, next, .tuple [.tuple []]]) := by
  rw [roundRun_hearing]
  refine congrArg Hearing.hear (funext fun message => ?_)
  cases read (.bounded (challengeSize top)) message with
  | none => rfl
  | some said =>
    refine congrArg (Hearing.coin (challengeCoin top)) (funext fun drawn => ?_)
    rw [passes_heard]
    cases passed top claim (.nat said.val) (.nat drawn.val) <;> rfl

/-- **The hearing of a round at any claim**, with no law of the unit: the round, and then its
transcript. -/
theorem round_hearing_passed {Message : Type} (top : Nat) (read : Reader I Message)
    (claim : Val I.carrier) :
    publicHearing I read roundLinked [top] claim =
      roundThen top read claim fun _ transcript => .done transcript := by
  have run : publicHearing I read roundLinked [top] claim =
      (hearingOfBy I read (roundRun I top claim)).map wireOf := publicHearing_eq ..
  rw [run, roundRun_heard, Hearing.map_eq_bind, roundThen_bind]
  rfl

/-- **At a true claim a round hears the closed form**, at any reader, with no law of the unit:
the check of its verifier gives true before it compares anything. -/
theorem round_hearing_true {Message : Type} (top : Nat) (read : Reader I Message) :
    publicHearing I read roundLinked [top] (.bool true) = roundHearing top read := by
  rw [round_hearing_check]
  refine congrArg Hearing.hear (funext fun message => ?_)
  cases read (.bounded (challengeSize top)) message with
  | none => rfl
  | some said =>
    refine congrArg (Hearing.coin (challengeCoin top)) (funext fun drawn => ?_)
    rw [passes_true]
    rfl

/-- **At a Boolean claim a round hears the closed form**, at any reader, where the
interpretation applies the unit's equality of bytes as its law. -/
theorem round_hearing {Message : Type} (same : SameBytes I) (top : Nat)
    (read : Reader I Message) (claim : Bool) :
    publicHearing I read roundLinked [top] (.bool claim) = roundHearing top read := by
  rw [round_hearing_check]
  refine congrArg Hearing.hear (funext fun message => ?_)
  cases read (.bounded (challengeSize top)) message with
  | none => rfl
  | some said =>
    refine congrArg (Hearing.coin (challengeCoin top)) (funext fun drawn => ?_)
    exact congrArg (Hearing.map _ <| hearingOfBy I read ·)
      (passes_meaning same top claim said drawn)

/-- **At a claim that is no Boolean a round hears a value and a coin and then rejects**: the
check of its verifier faults. -/
theorem round_hearing_faults {Message : Type} (top : Nat) (read : Reader I Message)
    {claim : Val I.carrier} (notBool : ∀ bit, claim ≠ .bool bit) :
    publicHearing I read roundLinked [top] claim = roundRefusal top read := by
  rw [round_hearing_check]
  refine congrArg Hearing.hear (funext fun message => ?_)
  cases read (.bounded (challengeSize top)) message with
  | none => rfl
  | some said =>
    refine congrArg (Hearing.coin (challengeCoin top)) (funext fun drawn => ?_)
    rw [passes_faults top notBool, hearingOfBy_exit]
    rfl

/-- The decision of a round at a top value is its check, on the claim and the two values of its
transcript. -/
theorem round_decision (top : Nat) (claim said drawn : Val I.carrier) :
    linkedDecision I roundLinked [top] claim (.tuple [said, drawn]) =
      meaning I (.mk passes 0 [] [] [] []) [top] [claim, said, drawn] := by
  let bench : Bench I := ⟨[top], ⟨[], meanings I [] [(.mk passes 0 [] [] [] [], [])],
    packageMeanings I [] []⟩, []⟩
  have unfolded : linkedDecision I roundLinked [top] claim (.tuple [said, drawn]) =
      Local.decidesAll bench [.hear (challenge 0), .given (challenge 0),
        .shared (.call .bool 0 [.parameter 0] [2, 1, 0]), .shared (.compute unit (.tuple []))] []
        (.tuple [said, drawn]) 0 [claim] >>= fun after => orEnd (inScope after.2[1]?) := rfl
  have sizes : List.mapM (sized [top] []) [Size.parameter 0] =
      (Except.ok [top] : Except Ending (List Nat)) := by
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  rw [unfolded]
  simp only [Local.decidesAll, Local.decides, entryAt, actionMeaning, callMeaning, inScope,
    orEnd, List.getElem?_cons_zero, List.getElem?_cons_succ, map_pure, pure_bind, bench,
    meanings_cons, meanings_nil, sizes, valuesAt, List.mapM_nil, Bytes.ok_bind,
    evalExpression]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  change (meaning I (.mk passes 0 [] [] [] []) [top] [claim, said, drawn] >>= fun output =>
    (pure (Val.tuple []) : Process I (Val I.carrier)) >>= fun _ => pure output) = _
  simp only [pure_bind, bind_pure]

/-- **The decision of a round**: at a Boolean claim and two values below the size, where the
interpretation applies the unit's equality of bytes as its law, the output claim that the claim
holds or the values are the same. -/
theorem round_decides (same : SameBytes I) (top : Nat) (claim : Bool)
    (said drawn : Fin (challengeSize top)) :
    linkedDecision I roundLinked [top] (.bool claim) (.tuple [.nat said.val, .nat drawn.val]) =
      pure (.bool (claim || said == drawn)) :=
  (round_decision top _ _ _).trans (passes_meaning same top claim said drawn)

/-- At a true claim, the decision of a round gives true, whatever its transcript's two values. -/
theorem round_decides_true (top : Nat) (said drawn : Val I.carrier) :
    linkedDecision I roundLinked [top] (.bool true) (.tuple [said, drawn]) = pure (.bool true) :=
  (round_decision top _ _ _).trans (passes_true top said drawn)

/-- A universal value that reads as a natural below a bound is that natural. -/
theorem decode_bounded {bound : Nat} {value : Val I.carrier} {typed : Fin bound}
    (read : decode I.carrier (.bounded bound) value = some typed) : value = .nat typed.val := by
  cases value with
  | nat natural =>
    change (if below : natural < bound then some ⟨natural, below⟩ else none) = some typed at read
    split at read
    · cases read
      rfl
    · cases read
  | _ => cases read

/-- At a claim that is no Boolean, the decision of a round gives nothing: its check branches on
the claim. -/
theorem round_faults (answers : QueryImpl (Asks I) Id) (top : Nat) {claim : Val I.carrier}
    (notBool : ∀ bit, claim ≠ .bool bit) (said drawn : Val I.carrier) :
    answeredBy I answers (linkedDecision I roundLinked [top] claim (.tuple [said, drawn])) =
      none := by
  rw [round_decision, passes_faults top notBool, answeredBy_exit]

/-- What a round gives at two values below the size, read as deciding, where the interpretation
applies the unit's equality of bytes as its law: the claim is a Boolean, and the output is that it
holds or the values are the same. -/
theorem round_output (same : SameBytes I) (answers : QueryImpl (Asks I) Id) {top : Nat}
    {claim output : Val I.carrier} {said drawn : Fin (challengeSize top)}
    (gives : answeredBy I answers (linkedDecision I roundLinked [top] claim
      (.tuple [.nat said.val, .nat drawn.val])) = some output) :
    ∃ bit, claim = .bool bit ∧ output = .bool (bit || said == drawn) := by
  by_cases boolean : ∃ bit, claim = .bool bit
  · obtain ⟨bit, rfl⟩ := boolean
    rw [round_decides same, answeredBy_pure] at gives
    exact ⟨bit, rfl, (Option.some.inj gives).symm⟩
  · rw [round_faults answers top (fun bit equal => boolean ⟨bit, equal⟩)] at gives
    cases gives

/-! ## The record of a round -/

/-- The interaction of a round at a top value, heard over universal values. -/
def roundInteraction (answers : QueryImpl (Asks I) Id) (top : Nat) :=
  Exported.interaction I (decode I.carrier) answers roundExport [top]

/-- The output of a round at a top value: the claim that its decision gives. -/
def roundOutput (answers : QueryImpl (Asks I) Id) (top : Nat) :
    Val I.carrier → Val I.carrier → Val I.carrier :=
  Exported.output answers roundExport [top]

/-- **The interaction of a round at any claim**, with no law of the unit, hears the round and
then its transcript. -/
theorem roundInteraction_heard (answers : QueryImpl (Asks I) Id) (top : Nat)
    (claim : Val I.carrier) :
    (roundInteraction answers top).hearing claim =
      roundThen top (decode I.carrier) claim fun _ transcript => .done transcript :=
  round_hearing_passed top (decode I.carrier) claim

/-- The output of a round at a transcript of two values is what its check gives of the claim and
the two, where it gives a value. -/
theorem roundOutput_passed (answers : QueryImpl (Asks I) Id) {top : Nat}
    {claim said drawn next : Val I.carrier} (gives : passed top claim said drawn = some next) :
    roundOutput answers top claim (.tuple [said, drawn]) = next := by
  have decided : answeredBy I answers (linkedDecision I roundLinked [top] claim
      (.tuple [said, drawn])) = some next := by
    rw [round_decision, passes_answered, gives]
  exact congrArg (·.getD default) decided

/-- The interaction of a round hears the closed form at a true claim, with no law of the unit.
-/
theorem roundInteraction_hearing_true (answers : QueryImpl (Asks I) Id) (top : Nat) :
    (roundInteraction answers top).hearing (.bool true) = roundHearing top (decode I.carrier) :=
  round_hearing_true top (decode I.carrier)

/-- The interaction of a round hears the closed form at a Boolean claim, where the
interpretation applies the unit's equality of bytes as its law. -/
theorem roundInteraction_hearing (same : SameBytes I) (answers : QueryImpl (Asks I) Id)
    (top : Nat) (claim : Bool) :
    (roundInteraction answers top).hearing (.bool claim) = roundHearing top (decode I.carrier) :=
  round_hearing same top (decode I.carrier) claim

/-- The interaction of a round hears a value and a coin and then rejects at a claim that is no
Boolean. -/
theorem roundInteraction_refuses (answers : QueryImpl (Asks I) Id) (top : Nat)
    {claim : Val I.carrier} (notBool : ∀ bit, claim ≠ .bool bit) :
    (roundInteraction answers top).hearing claim = roundRefusal top (decode I.carrier) :=
  round_hearing_faults top (decode I.carrier) notBool

/-- **Where a round stands at a coin** it has heard one message that reads as a value below the
size, and its block is one uniform coin below the size, whatever its claim. -/
theorem roundInteraction_atCoin [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (answers : QueryImpl (Asks I) Id) (top : Nat) (claim : Val I.carrier)
    {path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)}
    {hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)}
    (found : ((roundInteraction answers top).hearing claim).advance path = some hearing)
    (coin : hearing.atCoin = true) :
    ∃ (said : Fin (challengeSize top)) (ends : CoinOf I (challengeCoin top) →
        Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)),
      path = [.heard (.nat said.val)] ∧
        hearing.block = (fun drawn => ([.coin (challengeCoin top) drawn], ends drawn)) <$>
          ($ᵗ (CoinOf I (challengeCoin top))) := by
  by_cases boolean : ∃ bit, claim = .bool bit
  · obtain ⟨bit, rfl⟩ := boolean
    rw [roundInteraction_hearing same] at found
    obtain ⟨message, said, rfl, reads, rfl⟩ := roundHearing_atCoin found coin
    rw [decode_bounded reads]
    exact ⟨said, _, rfl, block_drawn top said⟩
  · rw [roundInteraction_refuses answers top fun bit equal => boolean ⟨bit, equal⟩] at found
    obtain ⟨message, said, rfl, reads, rfl⟩ := roundRefusal_atCoin found coin
    rw [decode_bounded reads]
    exact ⟨said, _, rfl, block_refused top⟩

/-- The relation of a claim of a round, of the unit witness: the claim is true. -/
def holdsTrue (claim : Val I.carrier) (_ : Unit) : Prop := claim = .bool true

/-- The predicate of the record of a round: the claim is true, or the path starts with a value
said and the same value drawn. -/
def guessed (top : Nat) (claim : Val I.carrier)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (_ : Unit) : Prop :=
  claim = .bool true ∨ ∃ (said : Fin (challengeSize top))
    (rest : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)),
    path = .heard (.nat said.val) :: .coin (challengeCoin top) said :: rest

/-- **The record of a round**, where the interpretation applies the unit's equality of bytes as
its law: a claim that is not true becomes true only where the value said is the coin drawn after
it, which a uniform coin below the size is with one in the size. -/
noncomputable def roundSound [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (answers : QueryImpl (Asks I) Id) (top : Nat) :
    RoundByRound (roundInteraction answers top) holdsTrue holdsTrue
      (Backward.unitTo (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)
        (Val I.carrier))
      (fun _ _ => 1 / (challengeSize top : ENNReal)) where
  holds := guessed top
  start _ _ held := ⟨(), rfl, held.resolve_right fun ⟨_, _, empty⟩ => by cases empty⟩
  heard _ path _ _ held := ⟨(), rfl, held.imp_right fun ⟨said, rest, equal⟩ => by
    rcases path with _ | ⟨first, _ | ⟨second, path⟩⟩
    · simp at equal
    · simp at equal
    · simp only [List.cons_append, List.cons.injEq] at equal
      exact ⟨said, path, by rw [equal.1, equal.2.1]⟩⟩
  finish claim path transcript output _ found accepted related := ⟨(), rfl, by
    by_cases boolean : ∃ bit, claim = .bool bit
    case neg =>
      rw [roundInteraction_refuses answers top fun bit equal => boolean ⟨bit, equal⟩] at found
      exact (roundRefusal_done found).elim
    obtain ⟨bit, rfl⟩ := boolean
    rw [roundInteraction_hearing same] at found
    obtain ⟨message, said, drawn, rfl, reads, rfl⟩ := roundHearing_done found
    rw [decode_bounded reads]
    obtain ⟨held, same', rfl⟩ := round_output same answers accepted
    cases Val.bool.inj same'
    cases bit
    · right
      have equal : (said == drawn) = true := by simpa [holdsTrue] using related
      rw [beq_iff_eq] at equal
      exact ⟨said, [], by rw [equal]⟩
    · exact .inl rfl⟩
  bound claim path hearing found atCoin := by
    obtain ⟨said, ends, rfl, block⟩ := roundInteraction_atCoin same answers top claim found atCoin
    rw [block, prEvent_map]
    by_cases held : claim = .bool true
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun drawn event => ?_) zero_le
      obtain ⟨_, _, fresh⟩ := event
      exact fresh ⟨(), Backward.unitTo_along _ _ _ _, .inl held⟩
    · calc _ ≤ Pr{let drawn ← $ᵗ (CoinOf I (challengeCoin top))}[drawn = said] :=
            prEvent_mono _ _ _ fun drawn event => by
              obtain ⟨_, after, _⟩ := event
              rcases after with held' | ⟨other, rest, equal⟩
              · exact absurd held' held
              · obtain ⟨front, tail⟩ := List.cons.inj equal
                obtain ⟨coin, -⟩ := List.cons.inj tail
                exact (eq_of_heq (Path.Step.coin.inj coin).2).trans
                  (Fin.ext (Val.nat.inj (Path.Step.heard.inj front))).symm
        _ = 1 / (challengeSize top : ENNReal) :=
          (SampleableType.prEvent_uniformSample_eq_singleton_natCard
            (α := CoinOf I (challengeCoin top)) said).trans
            (by
              show ((Nat.card (Fin (challengeSize top)) : Nat) : ENNReal)⁻¹ = _
              rw [Nat.card_eq_fintype_card, Fintype.card_fin, one_div])

/-! ## What the round exports -/

variable (answers : QueryImpl (Asks I) Id)

/-- What the round exports: its record, at the error one in the size. -/
noncomputable def roundEvidence [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (top : Nat) : Export (roundInteraction answers top) holdsTrue holdsTrue :=
  ⟨Unit, Backward.unitTo (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)
    (Val I.carrier), fun _ _ => 1 / (challengeSize top : ENNReal), roundSound same answers top⟩

/-! ## The records of completeness -/

/-- The relation of a claim of a round, of the prover's value: the claim is true. The value is
what the prover says; the claim holds or not whatever it is. -/
def holdsWith (top : Nat) (claim : Val I.carrier) (_ : Fin (challengeSize top)) : Prop :=
  claim = .bool true

/-- The prover of a round: its value where the round hears, at the empty path, and nothing
elsewhere. -/
def roundSpeak (top : Nat) : Val I.carrier → Fin (challengeSize top) →
    Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) → Option (Val I.carrier)
  | _, value, [] => some (.nat value.val)
  | _, _, _ :: _ => none

/-- The honest run of a round at a true claim: the value said, then a coin drawn; the transcript
is the two. -/
theorem round_honest [∀ type, SampleableType (CoinOf I type)] (top : Nat) (claim : Val I.carrier)
    (value : Fin (challengeSize top)) :
    ((roundInteraction answers top).hearing (.bool true)).honest (roundSpeak top claim value) =
      (fun drawn => some ([.heard (.nat value.val), .coin (challengeCoin top) drawn],
        .tuple [.nat value.val, .nat drawn.val])) <$> ($ᵗ (CoinOf I (challengeCoin top))) := by
  have read : decode I.carrier (.bounded (challengeSize top)) (.nat value.val) = some value :=
    decode_encode I.carrier (.bounded (challengeSize top)) value
  rw [roundInteraction_hearing_true]
  simp [roundHearing, Hearing.honest, roundSpeak, read]

/-- **The record of completeness of a round**, with no error: at a true claim the prover says
its value, and the round's output claim is true whatever the coin; the prover carries its value.
-/
noncomputable def roundComplete [∀ type, SampleableType (CoinOf I type)] (top : Nat) :
    Complete (roundInteraction answers top) (roundOutput answers top) (holdsWith top)
      (holdsWith top) 0 where
  speak := roundSpeak top
  carry _ value _ := some value
  fails claim value related := by
    have held : claim = .bool true := related
    subst held
    refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun ended inside failed => failed ?_)
    rw [round_honest, support_map] at inside
    obtain ⟨drawn, -, rfl⟩ := inside
    have gives : answeredBy I answers (linkedDecision I roundLinked [top] (.bool true)
        (.tuple [.nat value.val, .nat drawn.val])) = some (.bool true) := by
      rw [round_decides_true, answeredBy_pure]
    have output : roundOutput answers top (.bool true) (.tuple [.nat value.val, .nat drawn.val]) =
        .bool true := by
      change (answeredBy I answers (linkedDecision I roundLinked [top] (.bool true)
        (.tuple [.nat value.val, .nat drawn.val]))).getD default = _
      rw [gives]
      rfl
    exact ⟨gives.trans (congrArg some output.symm), value, rfl, output⟩

end

end QuodSchemes.RepeatedRound.Protocol
