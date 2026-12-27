module

public import Demonstrandum.Source.Compose
public import Demonstrandum.Bridge.Line.Transport
public import QuodSchemes.RepeatedRound.Spec
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size
import Quod.Bytes.Frame
import Quod.Bytes.Natural.Laws

/-!
# A round repeated: what the scheme exports, and the check of a round

The scheme exports two descriptions: one round (`roundExport`), and the loop of rounds
(`repeatedExport`). A round is at a top value, and its challenge is a natural below the size, one
more than the top value (`challengeSize`).

The wire, the hearing and the decision of a round are read off its description
(`Demonstrandum.Source.Round`), and nothing of them is written here. What an author says of the
round is what its check means (`passes_meaning`): at a Boolean claim and two values below the
size, that the claim holds or the two values are the same. Where the claim is true the check
gives true and compares nothing (`passes_true`); where it is false the check compares the bytes
of the two values by the core's equality of data at bytes, and two naturals are written as the
same bytes only where they are the same. The author's part of the round, its conditions and its
error, is `QuodSchemes.RepeatedRound.Round`.

The relations of the scheme's goals are that the claim is true, of the unit witness
(`holdsTrue`) and of the prover's value (`holdsWith`).
-/

namespace QuodSchemes.RepeatedRound.Protocol

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The types of the text -/

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- A challenge, `index<top + 1>` in the text: a natural below the size, which is one more than the
top value, the natural at this position. -/
abbrev challenge (position : Nat) : Ty := .bounded (.add (.parameter position) (.literal 1))

/-! ## What the scheme exports -/

/-- What the scheme exports of one round. -/
def roundExport : Exported vocabulary := ⟨Round.linked, by decide +kernel⟩

/-- What the scheme exports of the loop of rounds. -/
def repeatedExport : Exported vocabulary := ⟨Repeated.linked, by decide +kernel⟩

variable {I : Interpretation vocabulary}

/-- What a decision of the scheme asks: nothing, since the vocabulary has no kind of oracle
message, so every answer is the empty tuple. -/
def noAnswers : QueryImpl (Asks I) Id := ⟨fun _ => ()⟩

/-! ## The challenge -/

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

/-! ## The check of a round -/

/-- The bytes of a challenge in the core format, which `format::write` gives in the text: the
bytes of its natural. -/
theorem written_challenge (top : Nat) (value : Fin (challengeSize top)) :
    I.apply key% "format.write" ⟨[0], [Ty.family [top] [] [] (challenge 0)]⟩ [.nat value.val] =
      .ok (.bytes ⟨(Bytes.writeNatural value.val).toArray⟩) :=
  I.apply_formatWrite 0 (Ty.family [top] [] [] (challenge 0)) value

/-- What `==` gives in the text at two byte strings: whether they are one list of bytes. -/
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

/-- The check of a round is the branch on its claim. -/
private theorem passes_fits (top : Nat) (claim said drawn : Val I.carrier) :
    (vocabulary.holds passes.code.vocabulary && [top].length == passes.code.signature.naturals &&
      [claim, said, drawn].length == passes.code.signature.parameters.length) = true := by
  have holds : vocabulary.holds passes.code.vocabulary = true := by decide +kernel
  rw [holds]
  rfl

/-- At a true claim, the check of a round gives true: it compares nothing. -/
theorem passes_true (top : Nat) (said drawn : Val I.carrier) :
    meaning I passes.linked [top] [.bool true, said, drawn] = pure (.bool true) := by
  rw [passes.linked, meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  rw [ite_eq_left_iff.mpr (fun no => absurd (passes_fits top _ said drawn) no)]
  simp only [passes.code, evalBody_mk, evalStatements_cons, evalStatement_branch, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, branchMeaning, evalArm_succ, evalArm_zero, evalStatement_compute,
    evalExpression, orEnd, evalStatements_nil, inScope, pure_bind]

/-- **The check of a round** at a Boolean claim and two values below the size: that the claim
holds or the two values are the same. The bytes of a natural below the size are those of the
natural, and two naturals are written as the same bytes only where they are the same. -/
theorem passes_meaning (top : Nat) (claim : Bool)
    (said drawn : Fin (challengeSize top)) :
    meaning I passes.linked [top] [.bool claim, .nat said.val, .nat drawn.val] =
      pure (.bool (claim || said == drawn)) := by
  cases claim with
  | true => exact passes_true top _ _
  | false =>
    rw [passes.linked, meaning_mk]
    simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
      packageMeanings_nil, List.map_nil]
    unfold eval
    rw [ite_eq_left_iff.mpr (fun no => absurd (passes_fits top _ _ _) no)]
    have sizes : List.mapM (sized [top] []) [Size.literal 0] =
        (Except.ok [0] : Except Ending (List Nat)) := by
      simp [sized_literal]
    simp only [passes.code, evalBody_mk, evalStatements_cons, evalStatement_branch,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, branchMeaning, evalArm_zero,
      evalStatement_compute, evalExpression, sizes, valuesAt, inScope, List.mapM_nil,
      List.map_cons, List.map_nil, Bytes.ok_bind, orEnd, pure_bind]
    rw [written_challenge top said, written_challenge top drawn]
    simp only [evalStatements_nil, inScope, orEnd, List.getElem?_cons_zero, Bool.false_or,
      pure_bind]
    rw [compared]
    simp only [bind_pure]
    rw [written_same]

/-! ## The relations of the goals -/

/-- The relation of a claim of a round, of the unit witness: the claim is true. -/
def holdsTrue (claim : Val I.carrier) (_ : Unit) : Prop := claim = .bool true

/-- The relation of a claim of a round, of the prover's value: the claim is true. The value is
what the prover says; the claim holds or not whatever it is. -/
def holdsWith (top : Nat) (claim : Val I.carrier) (_ : Fin (challengeSize top)) : Prop :=
  claim = .bool true

end

end QuodSchemes.RepeatedRound.Protocol
