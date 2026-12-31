module

import Demonstrandum.Source.Round.Means
import Demonstrandum.Source.Round.Plain
import Demonstrandum.Source.Round.Speaks
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Semantics.Value
import Quod.Bytes.Frame
import Quod.Bytes.Natural.Laws
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# A round that says a value after its challenge

A round over a vocabulary that declares nothing (`turn`): a value said, a challenge, a second value
said and a told check. The check is that the claim holds, or the first value is the challenge and
the second value is the first. Its author proves what the check means (`accepts_meaning`), and from
there on uses the theorems on the class of rounds: what the decision gives (`turn_gives`), the
conditions (`turnArgument`), the export of the code (`turnSound`) and what a caller asks
(`turn_callable`). Nothing here is proved about code but what the check means. A speaker that says a
value twice around the challenge passes the hearing of the code by the rules of a speaker against a
round (`turn_speaks`), the rule of a told check among them.

The controls.

- **The class**: a description whose verifier says a value is no export.
- **The order**: with the challenge before the first value (`early`), which is in the class, no
  conditions have an error below one (`early_costs`).
- **The types of a challenge**: a coin of a type that is no coin type stands nowhere, and the check
  refuses it. So the class owes its coins to the check.
- **The relation**: at a claim that does not read at the type nothing is owed, and where it reads
  what is owed is that it is valid.
-/

namespace QuodSchemesTests.Record.ValueAfter

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

/-! ## The types -/

/-- The descriptions here use no unit. -/
def vocabulary : Vocabulary := ⟨[], [], [], []⟩

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- A challenge, `index<top + 1>` in a text: a natural below the size, which is one more than the
top value, the natural at this position. -/
abbrev challenge (position : Nat) : Ty := .bounded (.add (.parameter position) (.literal 1))

/-- The size of a challenge at a top value, as the descriptions compute it at that value. -/
def challengeSize (top : Nat) : Nat := (Size.add (.parameter 0) (.literal 1)).eval [top] []

/-- The size of a challenge is one more than the top value. -/
theorem challengeSize_eq (top : Nat) : challengeSize top = top + 1 := by
  simp [challengeSize, Size.eval_add, Size.eval_parameter, Size.eval_literal]

theorem challengeSize_pos (top : Nat) : 0 < challengeSize top := by
  rw [challengeSize_eq]
  omega

/-- The coin type of a challenge at a top value. -/
def challengeCoin (top : Nat) : CoinTypeOf vocabulary :=
  ⟨.bounded (challengeSize top), decide_eq_true (challengeSize_pos top)⟩

/-! ## The description -/

/-- The prover, whose witness is a challenge at the position of the top value, and which says
values. -/
def prover (position : Nat) : Role :=
  ⟨false, challenge position, unit, ⟨[], []⟩, [Core.send.key], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- The bytes of a challenge in the core format, of the value at a position. -/
def written (position : Nat) : Expression :=
  .function key% "format.write" ⟨[.literal 0], [challenge 0]⟩ [position]

/-- The told check, of the claim, the first value, the challenge and the second value. -/
def accepts : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.bool, challenge 0, challenge 0, challenge 0], .bool, ⟨[], []⟩⟩
  body := .mk [.branch .bool .boolean 3 [
      .mk [.compute .bytes (written 2), .compute .bytes (written 2), .compute .bytes (written 2),
        .compute .bool (.function key% "data.eq" ⟨[], [.bytes]⟩ [2, 1]),
        .compute .bool (.function key% "data.eq" ⟨[], [.bytes]⟩ [1, 3]),
        .compute .bool (.function key% "bool.and" ⟨[], []⟩ [1, 0])] 0,
      .mk [.compute .bool (.boolean true)] 0]] 0

/-- The description, at the top value of a challenge. The prover says its witness, hears the
challenge and says its witness again. -/
def turn : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [accepts.signature]
  packages := []
  protocols := []
  signature := { naturals := 1, roles := [prover 0, verifier], claim := .bool, output := unit,
                 transcript := .tuple [challenge 0, challenge 0, challenge 0],
                 decisionInterface := ⟨[], []⟩ }
  body := .mk [.send 0 (challenge 0) 1, .coin 1 (challenge 0), .send 0 (challenge 0) 3,
    .tell 0 [.parameter 0] [5, 2, 1, 0], .shared (.compute unit (.tuple []))] [0, 0, 0]

def turnLinked : ResolvedDescription :=
  .mk turn 0 [] [] [(.mk accepts 0 [] [] [] [], [])] [] []

/-- It is in the class of today's exports. -/
def turnExport : Exported vocabulary := ⟨turnLinked, by decide +kernel⟩

/-- What its public verifier does: it hears a value, draws the challenge, hears a value, and the
told check is the decision's. -/
theorem turn_view : turn.view [1] = .ok ⟨[unit, .bool], .mk
    [.hear (challenge 0), .draw (challenge 0), .hear (challenge 0),
      .check 0 [.parameter 0] [4, 2, 1, 0], .shared (.compute unit (.tuple []))] [0, 0]⟩ := by rfl

/-- The second case with the challenge moved before the first value, which the prover then says from
the challenge. It is in the class, and it is not sound. -/
def early : Description := { turn with body := .mk [.coin 1 (challenge 0), .send 0 (challenge 0) 0,
    .send 0 (challenge 0) 1, .tell 0 [.parameter 0] [5, 1, 2, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0] }

def earlyLinked : ResolvedDescription :=
  .mk early 0 [] [] [(.mk accepts 0 [] [] [] [], [])] [] []

def earlyExport : Exported vocabulary := ⟨earlyLinked, by decide +kernel⟩

/-- The same description where the verifier says the first value. -/
def verifierSays : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [accepts.signature]
  packages := []
  protocols := []
  signature := { naturals := 1, claim := .bool, output := unit,
                 roles := [prover 0,
                   ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key, Core.send.key], []⟩],
                 transcript := .tuple [.bool, challenge 0, challenge 0],
                 decisionInterface := ⟨[], []⟩ }
  body := .mk [.send 1 .bool 2, .coin 1 (challenge 0), .send 0 (challenge 0) 3,
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- It is typed, -/
example : passed verifierSays.typed = true := by decide +kernel

/-- and not in the class: a control of the class. -/
example : ¬ Supported vocabulary
    (.mk verifierSays 0 [] [] [(.mk accepts 0 [] [] [] [], [])] [] []) := by decide +kernel

/-! ## What its check means -/

variable {I : Interpretation vocabulary}

/-- The bytes of a challenge in the core format, which `format::write` gives in a text: the
bytes of its natural. -/
theorem written_challenge (top : Nat) (value : Fin (challengeSize top)) :
    I.apply key% "format.write" ⟨[0], [Ty.family [top] [] [] (challenge 0)]⟩ [.nat value.val] =
      .ok (.bytes ⟨(Bytes.writeNatural value.val).toArray⟩) :=
  I.apply_formatWrite 0 (Ty.family [top] [] [] (challenge 0)) value

/-- What `==` gives in a text at two byte strings: whether they are one list of bytes. -/
theorem compared (top : Nat) (left right : ByteArray) :
    I.apply key% "data.eq" ⟨[], [Ty.family [top] [] [] .bytes]⟩ [.bytes left, .bytes right] =
      .ok (.bool (decide (left.data.toList = right.data.toList))) :=
  I.apply_dataEq_bytes [top] [] [] left right

/-- Two values below the size are written as the same bytes only where they are the same. -/
theorem written_same {top : Nat} (first second : Fin (challengeSize top)) :
    decide (Bytes.writeNatural first.val = Bytes.writeNatural second.val) = (first == second) := by
  by_cases equal : first = second
  · subst equal
    simp
  · rw [beq_false_of_ne equal]
    exact decide_eq_false fun written => equal (Fin.ext (Bytes.writeNatural_injective _ _ written))

theorem apply_and (x y : Bool) :
    I.apply key% "bool.and" ⟨[], []⟩ [.bool x, .bool y] = .ok (.bool (x && y)) :=
  I.apply_encodeAll Core.boolAnd.key Core.boolAnd (boolAnd I.carrier) rfl ⟨[], []⟩ rfl (x, y, ())

private theorem accepts_fits (top : Nat) (claim first drawn second : Val I.carrier) :
    (vocabulary.holds accepts.vocabulary && [top].length == accepts.signature.naturals &&
      [claim, first, drawn, second].length == accepts.signature.parameters.length) = true := by
  have holds : vocabulary.holds accepts.vocabulary = true := by decide +kernel
  rw [holds]
  rfl

/-- What the check means, at typed values. -/
theorem accepts_meaning (top : Nat) (claim : Bool) (first drawn second : Fin (challengeSize top)) :
    meaning I (.mk accepts 0 [] [] [] []) [top]
        [.bool claim, .nat first.val, .nat drawn.val, .nat second.val] =
      pure (.bool (claim || (first == drawn && second == first))) := by
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  rw [ite_eq_left_iff.mpr (fun no => absurd (accepts_fits top _ _ _ _) no)]
  have sizes : List.mapM (sized [top] []) [Size.literal 0] =
      (Except.ok [0] : Except Ending (List Nat)) := by simp [sized_literal]
  have none : List.mapM (sized [top] []) [] = (Except.ok [] : Except Ending (List Nat)) := rfl
  cases claim with
  | true =>
    simp only [accepts, evalBody_mk, evalStatements_cons, evalStatement_branch, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, branchMeaning, evalArm_succ, evalArm_zero, evalStatement_compute,
      evalExpression, orEnd, evalStatements_nil, inScope, pure_bind, Bool.true_or]
  | false =>
    simp only [accepts, evalBody_mk, evalStatements_cons, evalStatement_branch, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, branchMeaning, evalArm_zero, evalStatement_compute,
      evalExpression, written, sizes, none, valuesAt, inScope, List.map_cons,
      List.map_nil, Bytes.ok_bind, orEnd, pure_bind, written_challenge top first,
      written_challenge top drawn, written_challenge top second,
      evalStatements_nil, Bool.false_or]
    rw [compared top, compared top]
    simp only [pure_bind]
    rw [apply_and, written_same, written_same]
    rfl

/-! ## The class and the wire, read off the descriptions -/

theorem turn_isPlain : Round.isPlain turnLinked = true := by decide +kernel
theorem early_isPlain : Round.isPlain earlyLinked = true := by decide +kernel

example (top : Nat) : Round.wire turnLinked [top] =
    [.said (.bounded (challengeSize top)), .drawn (.bounded (challengeSize top)),
      .said (.bounded (challengeSize top))] := rfl
example (top : Nat) : Round.wire earlyLinked [top] =
    [.drawn (.bounded (challengeSize top)), .said (.bounded (challengeSize top)),
      .said (.bounded (challengeSize top))] := rfl

/-! ## The author's part -/

variable {At : OracleLabel → Type} (behind : Round.Behind I At)

/-- What the decision gives: the check gives its Boolean (`accepts_meaning`), and the computation
after it the empty tuple. -/
theorem turn_gives (top : Nat) (claim : Bool) (first drawn second : Fin (challengeSize top)) :
    Round.gives behind turnLinked [top] claim (first, drawn, second, ()) =
      if claim || (first == drawn && second == first) then some () else none :=
  Round.gives_of_outcomes behind
    [some (.bool (claim || (first == drawn && second == first))), some (.tuple [])]
    (And.intro (Round.valueOf_of_pure (accepts_meaning top claim first drawn second))
      fun _ => And.intro (Round.valueOf_pure _ _) trivial)
    (by cases claim || (first == drawn && second == first) <;> rfl)

/-- The conditions: the claim is true, and after the challenge the claim is true or the first
value is the challenge. What is said after the challenge changes nothing. -/
def turnPoints (top : Nat) (claim : Bool) :
    Round.Points I At false (Round.wire turnLinked [top]) :=
  (claim = true, fun (first : Fin (challengeSize top)) =>
    (claim = true, fun (drawn : Fin (challengeSize top)) =>
      (claim = true ∨ first = drawn, fun _ => claim = true ∨ first = drawn)))

/-- A uniform challenge is a given value with one in the size. -/
theorem challenge_guessed [∀ type, SampleableType (CoinOf I type)] (top : Nat)
    (coin : GroundTy.isCoin vocabulary.coinType (.bounded (challengeSize top)) = true)
    (said : Fin (challengeSize top)) :
    Pr{let drawn ← $ᵗ (CoinOf I ⟨.bounded (challengeSize top), coin⟩)}[said = drawn] ≤
      1 / (challengeSize top : ENNReal) := by
  refine le_of_eq (Eq.trans (prEvent_congr _ _ _ fun drawn => eq_comm) ?_)
  refine (SampleableType.prEvent_uniformSample_eq_singleton_natCard
    (α := CoinOf I ⟨.bounded (challengeSize top), coin⟩) said).trans ?_
  show ((Nat.card (Fin (challengeSize top)) : Nat) : ENNReal)⁻¹ = _
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, one_div]

noncomputable def turnArgument [∀ type, SampleableType (CoinOf I type)] (top : Nat) :
    Round.Argument behind turnLinked [top] (fun claim : Bool => claim = true) (fun _ => True) where
  points := turnPoints top
  errors := (1 / (challengeSize top : ENNReal), ())
  start _ held := held
  sound _ first := ⟨id, fun coins fails => (Round.prEvent_after_last _ _).trans_le
    ((prEvent_mono _ _ _ fun _ held => held.resolve_left fails).trans
      (challenge_guessed top coins.1 first)), fun _ _ => ⟨id, trivial⟩⟩
  finish claim := fun (first, drawn, second, ()) _ accepted _ => by
    have gives := (turn_gives behind top claim first drawn second).symm.trans accepted
    split at gives
    · rename_i passes
      exact (Bool.or_eq_true_iff.mp passes).imp_right fun both =>
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp both).1
    · cases gives

/-! ## What the library gives -/

/-- The code is the round read off the description, at every size. -/
theorem turn_code (top : Nat) : Round.Code I turnExport [top] :=
  .of_plain turnExport rfl turn_isPlain

/-- The export of the code, at every claim in the universal form: its error is the author's. -/
noncomputable def turnSound [∀ type, SampleableType (CoinOf I type)] {Message : Type}
    (read : Reader I Message) (answers : QueryImpl (Asks I) Id) (top : Nat) :
    Export (turnExport.interaction I read answers [top])
      (Round.reads I .bool fun claim : Bool => claim = true)
      (Round.reads I (.tuple []) fun _ => True) :=
  (turnArgument (.fixed answers) top).interaction read answers (turn_code top) rfl

/-- The errors after each number of messages: that of the challenge after the first message, and
none elsewhere. -/
example [∀ type, SampleableType (CoinOf I type)] (top : Nat) :
    [0, 1, 2].map (turnArgument behind top).errors.at =
      [0, 1 / (challengeSize top : ENNReal), 0] := rfl

/-- The number of blocks of challenges is read off the wire. -/
example (top : Nat) : Round.blocks false (Round.wire turnLinked [top]) = 1 := rfl

/-- What a caller asks, at every claim. -/
theorem turn_callable {Message Inner Kept : Type} (read : Reader I Inner)
    (keeping : Keeping I Inner Message Kept) (top : Nat) (claim : Val I.carrier × Kept) :
    turnExport.CallableAt I read keeping [top] claim :=
  Round.callableAt_of_plain turnExport rfl turn_isPlain read keeping claim

/-- The code is the round, at every claim. -/
example {Message : Type} (read : Reader I Message) (answers : QueryImpl (Asks I) Id) (top : Nat) :
    (turnExport.detailed I read answers [top]).Agree
      (Round.fixed read answers turnLinked [top]) :=
  (turn_code top).agree_fixed read answers rfl

/-! ## A speaker against the round -/

section Speaks

variable {ι : Type} {own : OracleSpec.{0, 0} ι}

/-- A speaker that says a value, awaits the challenge and says the value again. -/
def speaker (top : Nat) (known : El I.carrier (.bounded (challengeSize top))) :
    Speaking own (Val I.carrier) (CoinOf I) Unit :=
  liftM ((wireSpec (Val I.carrier) (CoinOf I) + own).query
    (.inl (.say (encode I.carrier (.bounded (challengeSize top)) known)))) >>= fun _ =>
  liftM ((wireSpec (Val I.carrier) (CoinOf I) + own).query
    (.inl (.coin (challengeCoin top)))) >>= fun _ =>
  liftM ((wireSpec (Val I.carrier) (CoinOf I) + own).query
    (.inl (.say (encode I.carrier (.bounded (challengeSize top)) known)))) >>= fun _ => pure ()

/-- **The speaker passes the hearing of the code**, with no error, whatever answers its own
operations: the rules of a speaker against a round (`Demonstrandum.Source.Round.Speaks`) along
the steps of the description, the told check among them, and the code in step with its round. No
hearing is written. -/
theorem turn_speaks [∀ type, SampleableType (CoinOf I type)]
    (answer : QueryImpl own (OptionT ProbComp)) (answers : QueryImpl (Asks I) Id) (top : Nat)
    (known : El I.carrier (.bounded (challengeSize top))) :
    FailsAtMost answer uniformly
      ((turnExport.detailed I (decode I.carrier) answers [top]).hearing (.bool true))
      (speaker top known) (fun _ _ => True) 0 := by
  refine (FailsAtMost.inStep ((turn_code top).runs (decode I.carrier) (.bool true)).swap
    (good := fun _ _ => True) ?_).mono (fun _ _ _ _ _ => trivial) le_rfl
  refine Round.speaks_hear (decode_encode I.carrier (.bounded (challengeSize top)) known) ?_
  refine Round.speaks_given (challengeCoin top).2 fun drawn => ?_
  refine Round.speaks_hear (decode_encode I.carrier (.bounded (challengeSize top)) known) ?_
  refine Round.speaks_check ?_
  refine Round.speaks_shared (value := .tuple []) (Round.valueOf_pure _ _) ?_
  exact Round.speaks_done trivial

/-- A control of what the rule of a value said asks: a Boolean does not read as a value below
the size, and the round rejects it where it hears the first value. -/
example (top : Nat) (rest : List Local) (held : List (Val I.carrier)) (bench : Bench I) :
    ∃ next, Round.hears (Round.Reading.names (decode I.carrier)) Round.byName bench
        (Round.scaleOf turnLinked [top]) (.hear (challenge 0) :: rest) [] held = .hear next ∧
      next (.bool true) = .reject :=
  ⟨_, Round.hears_hear, rfl⟩

/-- A control of what the rule of a challenge asks: bytes are no coin, and the round rejects
where it would draw them. -/
example (top : Nat) (rest : List Local) (held : List (Val I.carrier)) (bench : Bench I) :
    Round.hears (Round.Reading.names (decode I.carrier)) Round.byName bench
        (Round.scaleOf turnLinked [top]) (.given .bytes :: rest) [] held = .reject :=
  rfl

/-- A control of what the rule of a shared computation asks: a tuple of a value that nobody
holds gives nothing, and the round rejects there. -/
example (top : Nat) (rest : List Local) (bench : Bench I) :
    Round.hears (Round.Reading.names (decode I.carrier)) Round.byName bench
        (Round.scaleOf turnLinked [top]) (.shared (.compute unit (.tuple [0])) :: rest) [] [] =
      .reject := by
  rw [Round.hears_shared, actionMeaning_eq]
  have nothing : Round.valueOf I (Round.nothingKnown I)
      (acted bench [] (.compute unit (.tuple [0]))) = none := by
    simp [acted, evalExpression, valuesAt, inScope, orEnd]
  rw [nothing]
  rfl

end Speaks

/-! ## The control of the order -/

/-- What the decision gives where the challenge comes first: the same, of the same values. -/
theorem early_gives (top : Nat) (claim : Bool) (drawn first second : Fin (challengeSize top)) :
    Round.gives behind earlyLinked [top] claim (drawn, first, second, ()) =
      if claim || (first == drawn && second == first) then some () else none :=
  Round.gives_of_outcomes behind
    [some (.bool (claim || (first == drawn && second == first))), some (.tuple [])]
    (And.intro (Round.valueOf_of_pure (accepts_meaning top claim first drawn second))
      fun _ => And.intro (Round.valueOf_pure _ _) trivial)
    (by cases claim || (first == drawn && second == first) <;> rfl)

/-- **The control of the order**: with the challenge before the first value, whatever conditions an
author gives for true claims, their error is at least one. -/
theorem early_costs [∀ type, SampleableType (CoinOf I type)] (top : Nat)
    (argument : Round.Argument behind earlyLinked [top] (fun claim : Bool => claim = true)
      fun _ => True) : 1 ≤ argument.errors.1 := by
  have coin : GroundTy.isCoin vocabulary.coinType (.bounded (challengeSize top)) = true :=
    (challengeCoin top).2
  have fails : ¬ (argument.points false).1 := fun held =>
    Bool.false_ne_true (argument.start false held)
  refine le_trans (le_of_eq ?_) ((argument.sound false).1 ⟨coin, trivial⟩ fails)
  refine ((Round.prEvent_after_last _ _).trans
    (prEvent_eq_one_of_forall_mem_support _ _ fun value _ => ?_)).symm
  let drawn : Fin (challengeSize top) := value
  have last := argument.finish false (drawn, drawn, drawn, ()) ()
    ((early_gives behind top false drawn drawn drawn).trans (by simp; rfl)) trivial
  have rest := (argument.sound false).2 value
  exact (rest drawn).1 (((rest drawn).2 drawn).1 last)

/-! ## The control of the types -/

/-- The type of the challenge is one that a coin takes, and so is that of a value heard, -/
example : TypeGrounded turn.place 0 Core.coin.statics (challenge 0) :=
  view_grounded turn_view _ (.tail _ (.head _))
example : TypeGrounded turn.place 0 Core.receive.statics (challenge 0) :=
  view_grounded turn_view _ (.head _)

/-- and a control: bytes are heard and are no coin, -/
example : TypeGrounded turn.place 0 Core.receive.statics .bytes := by
  unfold TypeGrounded
  decide +kernel
example : ¬ TypeGrounded turn.place 0 Core.coin.statics .bytes := by
  unfold TypeGrounded
  decide +kernel

/-- so the check refuses a description that draws them. -/
def draws (type : Ty) : Description :=
  { turn with
    signature := { turn.signature with transcript := .tuple [type] }
    body := .mk [.coin 1 type, .shared (.compute unit (.tuple []))] [0, 0, 0] }

example : passed (draws (challenge 0)).typed = true := by decide +kernel
example : passed (draws .bytes).typed = false := by decide +kernel

/-- Every step of the verifier's code stands at every size: the value heard and the coin. -/
example (top : Nat) :
    (∃ admitted, nodeAt (I := I) (benchOf I turnLinked [top]).environment.families
      (benchOf I turnLinked [top]).naturals [] Core.receive.key ⟨[], [challenge 0]⟩ =
        some (coreNode Core.receive rfl (.bounded (challengeSize top)) admitted)) ∧
    ∃ admitted, nodeAt (I := I) (benchOf I turnLinked [top]).environment.families
      (benchOf I turnLinked [top]).naturals [] Core.coin.key ⟨[], [challenge 0]⟩ =
        some (coreNode Core.coin rfl (.bounded (challengeSize top)) admitted) :=
  have stands := steps_stand (I := I) turnExport.supported.1 (sizes := [top]) turn_view rfl
  ⟨stands.1 _ (.head _), stands.2 _ (.inl (.tail _ (.head _)))⟩

/-! ## The control of the relation -/

/-- Nothing is owed at a claim that is no Boolean, and at the false claim what is owed is
false. -/
example : Round.reads I .bool (fun claim : Bool => claim = true) (.nat 7) () :=
  fun _ absent => nomatch absent
example : ¬ Round.reads I .bool (fun claim : Bool => claim = true) (.bool false) () :=
  fun owed => Bool.false_ne_true (owed false rfl)

end QuodSchemesTests.Record.ValueAfter
