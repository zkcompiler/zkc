module

public import Demonstrandum.Source.Total
public import Demonstrandum.Theory.Compose.Complete
public import QuodSchemes.RepeatedRound.Datum
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Demonstrandum.Source.Loop
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Frame
import Quod.Bytes.Natural.Laws

/-!
# A round repeated: the records

The record of the rounds is computed from the record of one round, not written for the whole.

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
the coin drawn after it (`roundSound`).

The loop of rounds is the iteration of the round (`Demonstrandum.Interaction.iterate`), each
round at the output of the one before; its record is the record of the iteration
(`Demonstrandum.RoundByRound.iterate`) from the round's at every round, at the one relation
that the claim is true. The told check that reads the last claim keeps only a true output
(`Demonstrandum.RoundByRound.acceptedWhere`), and the transcript is the sequence of the rounds'
transcripts that the loop binds, which agrees with it
(`Demonstrandum.Interaction.throughTranscript_inside`), so the
record is of the interaction of the loop as the description computes it: its hearing is the
fold of the loop's hearer (`repeated_hearing`) and its decision the round's at each round in
turn, then the check (`repeated_decides`). The records are composed as what each part exports
(`roundEvidence`, `roundsEvidence`, `loopEvidence`), through the compositions of exports.

The record of completeness is computed alike, and needs no law of the unit: at a true claim the
check gives true before it compares anything. The prover of a round says its value, and the
round's output claim is true whatever the coin, so the round is complete with no error at the
relation that the claim is true, of the prover's value (`roundComplete`). The record of the loop
is the record of the iteration (`Demonstrandum.Complete.iterate`), whose last claim is true and
so passes the told check (`Demonstrandum.Complete.acceptedWhere`), with the transcript that the
loop binds (`Demonstrandum.Complete.ofInside`): `loopComplete`. Every value that its
prover says is a natural below the size (`loopComplete_says`), and where the rounds accept, the
decision of the loop gives the empty tuple (`rounds_accepts`, `repeated_gives`).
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
theorem said_at {Message : Type} (top : Nat) (read : Reader I Message)
    (families : List (List Nat → GroundTy)) (children : List (ChildHearing I Message)) :
    nodeAt ⟨read, [top], families, children⟩ [] Core.receive.key ⟨[], [challenge 0]⟩ =
      some (saidNode top) := by
  have typed : Ty.eval [top] families [] (challenge 0) = .bounded (challengeSize top) := rfl
  unfold nodeAt Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind,
    show vocabulary.operationInScope? Core.receive.key = some Core.receive from rfl]
  rw [dite_eq_left_of_eq_true (eq_true (said_admitted top))]
  rfl

/-- At the top value, the step of a round that draws stands at the node of the coin. -/
theorem drawn_at {Message : Type} (top : Nat) (read : Reader I Message)
    (families : List (List Nat → GroundTy)) (children : List (ChildHearing I Message)) :
    nodeAt ⟨read, [top], families, children⟩ [] Core.coin.key ⟨[], [challenge 0]⟩ =
      some (drawnNode top) := by
  have typed : Ty.eval [top] families [] (challenge 0) = .bounded (challengeSize top) := rfl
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

/-- **The hearing of a round** is the closed form, at any reader and top value, whether its
claim is given or not: its hearer reads no claim. -/
theorem round_hearing {Message : Type} (top : Nat) (read : Reader I Message)
    (claim : Option (Val I.carrier)) :
    linkedHearing I read roundLinked [top] claim = roundHearing top read := by
  simp only [linkedHearing, roundLinked, List.drop_zero]
  rw [show round.hearer = .ok [.hear (challenge 0), .draw (challenge 0)] from rfl]
  simp only [Hears.hearing, Hears.hearings, Hears.hearingOne, heardAt, said_at, drawn_at,
    Hearing.map_eq_bind, Hearing.bind_assoc, hearingAtBy_bind]
  rw [hearingAtBy_saidNode]
  refine congrArg Hearing.hear (funext fun message => ?_)
  split
  · rfl
  · rfl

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

/-- The interaction of a round hears the closed form, whatever its claim. -/
theorem roundInteraction_hearing (answers : QueryImpl (Asks I) Id) (top : Nat)
    (claim : Val I.carrier) :
    (roundInteraction answers top).hearing claim = roundHearing top (decode I.carrier) :=
  round_hearing top (decode I.carrier) (some claim)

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
    rw [roundInteraction_hearing] at found
    obtain ⟨message, said, drawn, rfl, reads, rfl⟩ := roundHearing_done found
    rw [decode_bounded reads]
    obtain ⟨held, rfl, rfl⟩ := round_output same answers accepted
    cases held
    · right
      have equal : (said == drawn) = true := by simpa [holdsTrue] using related
      rw [beq_iff_eq] at equal
      exact ⟨said, [], by rw [equal]⟩
    · exact .inl rfl⟩
  bound claim path hearing found atCoin := by
    rw [roundInteraction_hearing] at found
    obtain ⟨message, said, rfl, reads, rfl⟩ := roundHearing_atCoin found atCoin
    rw [decode_bounded reads, block_drawn, prEvent_map]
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

/-! ## The rounds -/

variable (answers : QueryImpl (Asks I) Id)

/-- The rounds of the loop at a top value: a round at every round, each at the output of the one
before. -/
def rounds (count top : Nat) :
    Interaction (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)
      (Rounds (Val I.carrier) count) (Val I.carrier) :=
  Interaction.iterate (fun _ => roundInteraction answers top) (fun _ => roundOutput answers top)
    count 0

/-- The error of a position of the rounds: that of the iteration of the round's. -/
noncomputable def roundsError (count top : Nat) :
    Val I.carrier → Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) → ENNReal :=
  Interaction.iterateError (fun _ => roundInteraction answers top)
    (fun _ => roundOutput answers top) (fun _ _ _ => 1 / (challengeSize top : ENNReal)) count 0

/-- What the round exports: its record, at the error one in the size. -/
noncomputable def roundEvidence [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (top : Nat) : Export (roundInteraction answers top) holdsTrue holdsTrue :=
  ⟨Unit, Backward.unitTo (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)
    (Val I.carrier), fun _ _ => 1 / (challengeSize top : ENNReal), roundSound same answers top⟩

/-- What the rounds export: the iteration of the round's export at every round. -/
noncomputable def roundsEvidence [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (count top : Nat) : Export (rounds answers count top) holdsTrue holdsTrue :=
  Export.iterate (fun _ => roundOutput answers top) (fun _ => holdsTrue)
    (fun _ => roundEvidence answers same top) count 0

/-- **The record of the rounds**, the iteration of the round's at every round. -/
noncomputable def roundsSound [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (count top : Nat) :
    RoundByRound (rounds answers count top) holdsTrue holdsTrue
      (Backward.iterate (fun _ => roundInteraction answers top) (fun _ => roundOutput answers top)
        (fun _ => Backward.unitTo (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)
          (Val I.carrier) (Val I.carrier)) count 0)
      (roundsError answers count top) :=
  (roundsEvidence answers same count top).record

/-- The error of a position of the rounds is one in the size: a round starts by hearing, so no
block holds coins of two rounds. -/
theorem roundsError_le (count top : Nat) (claim : Val I.carrier)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) :
    roundsError answers count top claim path ≤ 1 / (challengeSize top : ENNReal) :=
  Interaction.iterateError_le_of_start _ _ (fun _ _ _ => le_rfl)
    (fun _ claim => by rw [roundInteraction_hearing]; rfl) count 0 claim path

/-- A run of the rounds has at most as many blocks as rounds. -/
theorem rounds_blocks (count top : Nat) (claim : Val I.carrier) :
    ((rounds answers count top).hearing claim).blocksAtMost count := by
  have atMost := Interaction.iterate_blocksAtMost
    (body := fun _ => roundInteraction answers top) (output := fun _ => roundOutput answers top)
    (fun _ claim => by rw [roundInteraction_hearing]; exact roundHearing_blocks _ _) count 0 claim
  rwa [Nat.mul_one] at atMost

/-! ## The transcript that the loop binds -/

/-- The transcript of the rounds as the loop binds it: the sequence of the rounds' transcripts,
each alone in a tuple, alone in the transcript's tuple. -/
def bound (count : Nat) (heard : Rounds (Val I.carrier) count) : Val I.carrier :=
  .tuple [.sequence ((Rounds.toList count heard).map fun one => .tuple [one]).toArray]

/-- A round's transcript alone in a tuple, read back; the default value of another shape. -/
def unwrap : Val I.carrier → Val I.carrier
  | .tuple [one] => one
  | _ => default

/-- The transcripts of rounds that a transcript of the loop holds; none of another shape. -/
def heardOf : Val I.carrier → List (Val I.carrier)
  | .tuple [.sequence items] => items.toList.map unwrap
  | _ => []

/-- The transcripts of rounds read back from a transcript of the loop. -/
def unbound (count : Nat) (transcript : Val I.carrier) : Rounds (Val I.carrier) count :=
  Rounds.ofList count (heardOf transcript)

/-- The transcripts of rounds read back from the transcript that the loop binds are the
transcripts. -/
theorem unbound_bound (count : Nat) (heard : Rounds (Val I.carrier) count) :
    unbound count (bound count heard) = heard := by
  have back : heardOf (bound count heard) = Rounds.toList count heard := by
    simp only [heardOf, bound, List.map_map]
    exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)
  rw [unbound, back, Rounds.ofList_toList]

/-! ## The loop of rounds -/

/-- The interaction of the loop of rounds at a top value, from the rounds: it accepts where the
last claim is true, and its transcript is the one that the loop binds. -/
def loopInteraction (count top : Nat) :
    Interaction (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)
      (Val I.carrier) Unit :=
  ((rounds answers count top).acceptedWhere fun result => ∃ witness, holdsTrue result witness)
    |>.throughTranscript (bound count) (unbound count)

/-- What the loop of rounds exports, from what the rounds export: the told check keeps a true
last claim, and the transcript is the one that the loop binds. -/
noncomputable def loopEvidence [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (count top : Nat) :
    Export (loopInteraction answers count top)
      (fun claim (_ : Unit) => ∃ witness, holdsTrue claim witness) (fun _ (_ : Unit) => True) :=
  (roundsEvidence answers same count top).acceptedWhere.ofInside
    (Interaction.throughTranscript_inside (bound count) (unbound count) (unbound_bound count))

/-- **The record of the loop of rounds**, from the record of the rounds: the told check keeps a
true last claim, and the transcript is the one that the loop binds. -/
noncomputable def loopSound [∀ type, SampleableType (CoinOf I type)] (same : SameBytes I)
    (count top : Nat) :
    RoundByRound (loopInteraction answers count top)
      (fun claim (_ : Unit) => ∃ witness, holdsTrue claim witness) (fun _ (_ : Unit) => True)
      (Backward.unit (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier))
      (roundsError answers count top) :=
  (loopEvidence answers same count top).record

/-- The bench of the loop of rounds at its naturals. -/
abbrev benchOf (count top : Nat) : Bench I :=
  ⟨[count, top], ⟨[], meanings I [] [(.mk holds 0 [] [] [] [], [])], packageMeanings I [] []⟩,
    linkedDecisions I [] [(roundLinked, [])]⟩

/-- The body of the loop of rounds: the round called at no claim of the hearer, and decided at the
value that the loop carries. -/
abbrev repeatedBody : Block :=
  Block.callBody 0 [.parameter 1] [0, 1] (roundTranscript 1) 0 [.parameter 1] [0, 1] []
    [false, false] .bool (roundTranscript 1) []

/-- **The hearing of the loop of rounds** is the fold of its hearer: the rounds, with the
transcript that the loop binds. -/
theorem repeated_hearing (count top : Nat) (claim : Val I.carrier) :
    publicHearing I (decode I.carrier) repeatedLinked [count, top] claim =
      (loopInteraction answers count top).hearing claim := by
  let place : Place I (Val I.carrier) := ⟨decode I.carrier, [count, top], [],
    linkedHearings I (decode I.carrier) [] [(roundLinked, [])]⟩
  have unfolded : publicHearing I (decode I.carrier) repeatedLinked [count, top] claim =
      Hears.hearing place [.loop (.parameter 0) [.call 0 [.parameter 1] [0, 1] none
        (roundTranscript 1)]] (some claim) := rfl
  have counted : sized place.naturals [] (.parameter 0) = .ok count := by
    simp [place, sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  have childSized : ∀ round, [Size.parameter 1].mapM
      (sized place.naturals [round, count - round - 1]) = .ok [top] := by
    intro round
    simp [place, sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  have frame : Hears.hearing place [.loop (.parameter 0) [.call 0 [.parameter 1] [0, 1] none
      (roundTranscript 1)]] (some claim) = Hearing.map (fun entries => Val.tuple entries)
        ((Block.interaction I place (benchOf count top) answers [] (Block.loop (.parameter 0)
          [(.bool, 0)] [] repeatedBody [0])).hearing ⟨[claim], [claim]⟩) := by
    simp only [Hears.hearing, Block.interaction, Block.loop, Hearing.map_map, Option.toList_some]
    rfl
  rw [unfolded, frame, Block.loop_hearing place _ answers [] counted]
  have listed := Block.rounds_call_hearing place (benchOf count top) answers []
    (protocol := 0) (naturals := [.parameter 1]) (players := [0, 1])
    (transcript := roundTranscript 1) (protocolDecided := 0) (naturalsDecided := [.parameter 1]) (playersDecided := [0, 1])
    (witnesses := []) (played := [false, false]) (outputType := .bool)
    (transcriptType := roundTranscript 1) (results := []) (carried := [(.bool, 0)])
    (hearing := linkedHearing I (decode I.carrier) roundLinked) rfl childSized ⟨[claim], [claim]⟩
  have iterated := Interaction.iterate_hearing_by (body := fun _ => roundInteraction answers top)
    (output := fun _ => roundOutput answers top) (fun _ => ())
    (heard := fun _ _ => roundHearing top (decode I.carrier))
    (fun _ claim => roundInteraction_hearing answers top claim) (fun _ _ _ => rfl) count 0 claim
  simp only [round_hearing] at listed
  have toMap : ∀ {α β : Type} (change : α → β)
      (hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) α),
      hearing.map change = change <$> hearing :=
    fun change hearing => Hearing.map_eq_bind change hearing
  change _ = Hearing.map (fun heard => Val.tuple [Val.sequence
    ((Rounds.toList count heard).map fun one => Val.tuple [one]).toArray])
      ((rounds answers count top).hearing claim)
  simp only [toMap, Functor.map_map]
  rw [← Functor.map_map (Rounds.toList count) (fun list => Val.tuple [Block.sequenceOf list]),
    listed, ← Functor.map_map (Rounds.toList count)
      (fun list => Val.tuple [Val.sequence (list.map fun one => Val.tuple [one]).toArray])]
  change _ = _ <$> Rounds.toList count <$> (Interaction.iterate (fun _ => roundInteraction answers top)
    (fun _ => roundOutput answers top) count 0).hearing claim
  rw [iterated, Functor.map_map]
  simp only [Block.sequenceOf_calls]

/-- The step of the decision of a round at a top value, read as deciding: the output claim of a
claim and a round's transcript, or nothing. -/
def roundStep (top : Nat) (claim transcript : Val I.carrier) : Option (Val I.carrier) :=
  answeredBy I answers (linkedDecision I roundLinked [top] claim transcript)

/-- What the told check of the last claim gives, and the output after it: the empty tuple where
the claim is true, and nothing otherwise. -/
def lastChecked : Val I.carrier → Option (Val I.carrier)
  | .bool true => some (.tuple [])
  | _ => none

/-- **The decision of the loop of rounds**, read as deciding: the round's decision at each round
in turn, each at the output of the one before, and the told check of the last claim. -/
theorem repeated_decides (count top : Nat) (claim : Val I.carrier)
    (heard : Rounds (Val I.carrier) count) :
    answeredBy I answers (linkedDecision I repeatedLinked [count, top] claim
        (bound count heard)) =
      ((Rounds.toList count heard).foldlM (roundStep answers top) claim).bind lastChecked := by
  let bench : Bench I := benchOf count top
  let sequence : Val I.carrier :=
    .sequence ((Rounds.toList count heard).map fun one => .tuple [one]).toArray
  have unfolded : linkedDecision I repeatedLinked [count, top] claim (bound count heard) =
      (Local.decidesAll bench (Block.loop (.parameter 0) [(.bool, 0)] [] repeatedBody [0]).decides
          [] (.tuple [sequence]) 0 [claim] >>= fun after =>
        Local.decidesAll bench [.check 0 [] [1], .shared (.compute (.tuple []) (.tuple []))] []
          (.tuple [sequence]) after.1 after.2) >>= fun after =>
        orEnd (inScope after.2[0]?) := by
    simp only [Block.loop, Local.decidesAll, Prod.mk.eta, bind_pure]
    rfl
  have counted : sized bench.naturals [] (.parameter 0) = .ok count := by
    simp [bench, sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  have childSized : ∀ round, [Size.parameter 1].mapM
      (sized bench.naturals [round, count - round - 1]) = .ok [top] := by
    intro round
    simp [bench, sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  have loop := Block.loop_decides bench answers [] (over := []) (body := repeatedBody)
    (carried := [(.bool, 0)])
    (results := [0]) counted (frame := ⟨[], [claim]⟩) (initial := [claim]) (read := []) rfl rfl
    (fun _ _ => rfl) ((Rounds.toList count heard).map fun one => ([one], ()))
    (by simp [Rounds.length_toList])
  rw [Block.sequenceOf_calls, Block.fold_call bench answers [] (protocolDecided := 0)
    (decision := linkedDecision I roundLinked) rfl childSized] at loop
  rw [unfolded, bind_assoc, answeredBy_bind, loop, Option.map_map, Option.bind_map]
  change ((Rounds.toList count heard).foldlM (roundStep answers top) claim).bind _ = _
  congr 1
  funext last
  cases last with
  | bool held => cases held <;> rfl
  | _ => rfl

/-- The loop of rounds gives an output only where the rounds' last claim is true. -/
theorem repeated_accepts {count top : Nat} {claim output : Val I.carrier}
    {heard : Rounds (Val I.carrier) count}
    (gives : answeredBy I answers (linkedDecision I repeatedLinked [count, top] claim
      (bound count heard)) = some output) :
    (Rounds.toList count heard).foldlM (roundStep answers top) claim = some (.bool true) := by
  rw [repeated_decides] at gives
  obtain ⟨last, folded, checked⟩ := Option.bind_eq_some_iff.mp gives
  rw [folded]
  cases last with
  | bool held => cases held <;> first | rfl | cases checked
  | _ => cases checked

/-- The rounds accept a true last claim where the fold of the rounds' decisions gives it. -/
theorem rounds_accepts_true {count top : Nat} {claim : Val I.carrier}
    {heard : Rounds (Val I.carrier) count}
    (folded : (Rounds.toList count heard).foldlM (roundStep answers top) claim =
      some (.bool true)) :
    (rounds answers count top).accepts claim heard (.bool true) :=
  (Interaction.iterate_accepts_fold (body := fun _ => roundInteraction answers top)
    (output := fun _ => roundOutput answers top) (fun _ => roundStep answers top)
    (fun _ _ _ _ => Iff.rfl) (fun _ => Exported.output_fixes (decode I.carrier) answers roundExport [top]) count 0
    claim heard (.bool true)).mpr ((Rounds.fold_same _ 0 _ claim).trans folded)

/-- The rounds accept an output only where the fold of the rounds' decisions gives it. -/
theorem rounds_accepts {count top : Nat} {claim result : Val I.carrier}
    {heard : Rounds (Val I.carrier) count}
    (accepted : (rounds answers count top).accepts claim heard result) :
    (Rounds.toList count heard).foldlM (roundStep answers top) claim = some result :=
  (Rounds.fold_same _ 0 _ claim).symm.trans
    ((Interaction.iterate_accepts_fold (body := fun _ => roundInteraction answers top)
      (output := fun _ => roundOutput answers top) (fun _ => roundStep answers top)
      (fun _ _ _ _ => Iff.rfl) (fun _ => Exported.output_fixes (decode I.carrier) answers roundExport [top]) count 0
      claim heard result).mp accepted)

/-- Where the fold of the rounds' decisions gives a true last claim, the decision of the loop
gives the empty tuple: the told check passes. -/
theorem repeated_gives {count top : Nat} {claim : Val I.carrier}
    {heard : Rounds (Val I.carrier) count}
    (folded : (Rounds.toList count heard).foldlM (roundStep answers top) claim =
      some (.bool true)) :
    answeredBy I answers (linkedDecision I repeatedLinked [count, top] claim
      (bound count heard)) = some (.tuple []) := by
  rw [repeated_decides, folded]
  rfl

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

/-- The honest run of a round: the value said, then a coin drawn; the transcript is the two. -/
theorem round_honest [∀ type, SampleableType (CoinOf I type)] (top : Nat) (claim : Val I.carrier)
    (value : Fin (challengeSize top)) :
    ((roundInteraction answers top).hearing claim).honest (roundSpeak top claim value) =
      (fun drawn => some ([.heard (.nat value.val), .coin (challengeCoin top) drawn],
        .tuple [.nat value.val, .nat drawn.val])) <$> ($ᵗ (CoinOf I (challengeCoin top))) := by
  have read : decode I.carrier (.bounded (challengeSize top)) (.nat value.val) = some value :=
    decode_encode I.carrier (.bounded (challengeSize top)) value
  rw [roundInteraction_hearing]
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

/-- **The record of completeness of the loop of rounds**, with no error, from the record of one
round: the record of the rounds, whose last claim is true and so passes the told check, with the
transcript that the loop binds. -/
noncomputable def loopComplete [∀ type, SampleableType (CoinOf I type)] (count top : Nat) :
    Complete (loopInteraction answers count top) (fun _ _ => ()) (holdsWith top)
      (fun _ (_ : Unit) => True) 0 :=
  (((Complete.iterate (fun _ => holdsWith top) (fun _ => roundComplete answers top) count 0).mono
      (le_of_eq (mul_zero _))).acceptedWhere fun _ _ held => ⟨(), held⟩).ofInside
    (Interaction.inside_throughTranscript (bound count) (unbound count) (unbound_bound count))
    (Interaction.throughTranscript_outputs (bound count) (unbound count) (unbound_bound count))
    fun _ _ held => held

/-- Every value that the prover of the loop says is a natural below the size: the value of a
round. -/
theorem loopComplete_says [∀ type, SampleableType (CoinOf I type)] (count top : Nat)
    (claim : Val I.carrier) (value : Fin (challengeSize top))
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (message : Val I.carrier)
    (said : (loopComplete answers count top).speak claim value path = some message) :
    ∃ said : Fin (challengeSize top), message = .nat said.val :=
  Complete.speak_iterate (good := fun message => ∃ said : Fin (challengeSize top),
      message = .nat said.val)
    (fun _ _ value path message said => by
      cases path with
      | nil => exact ⟨value, (Option.some.inj said).symm⟩
      | cons _ _ => cases said)
    count 0 claim value path message said

end

end QuodSchemes.RepeatedRound.Protocol
