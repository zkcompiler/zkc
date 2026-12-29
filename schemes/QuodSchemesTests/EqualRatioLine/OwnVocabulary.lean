module

import Demonstrandum.Semantics.Over.Meaning
import QuodLibrary.Arithmetic.Unit
import QuodSchemes.EqualRatioLine.Generated

/-!
# The equal ratio over the line, computed at its own vocabulary

What the code of the text means is computed at the vocabulary of the text, which has the field and
its functions and nothing else. The law of the meaning at a larger vocabulary
(`Demonstrandum.meaning_over`) says it at every interpretation that holds this vocabulary and gives
the functions the meanings of the field: of the relation and the check, which are values, and of
the prover's program, which draws, speaks and hears.

The deployment over the line has such an interpretation, at every width of the slot at which its
vocabulary passes the check. This vocabulary has the functions and the hash of the transport beside
the field, and no equation here names them.
-/

namespace QuodSchemesTests.EqualRatioLine.OwnVocabulary

open Demonstrandum Quod.Datum QuodSchemes.EqualRatioLine

variable {v : Vocabulary} (I : Interpretation v)

/-- The carrier of the field at an interpretation. -/
abbrev Element := I.carrier key% "field"

variable [Field (Element I)]

/-- The functions of the field of an interpretation. -/
abbrev operations : FunctionMeanings I.carrier equal_ratio_line.vocabulary.functions :=
  QuodLibrary.Arithmetic.functionsAt (carrier := I.carrier) (.ofField (Element I)) rfl

/-- An interpretation has the vocabulary of the text, with the operations of the field. -/
structure Stands : Prop where
  held : v.holds equal_ratio_line.vocabulary = true
  has : I.Has equal_ratio_line.vocabulary.functions (operations I)

/-- The interpretation of the text's own vocabulary at the field. -/
abbrev own : Interpretation equal_ratio_line.vocabulary := I.over _ rfl (operations I)

/-! ## Values of the field -/

variable {I}

def one (value : Element I) : Val I.carrier := .primitive key% "field" value

def two (a b : Element I) : Val I.carrier := .tuple [one a, one b]

def four (g h u w : Element I) : Val I.carrier := .tuple [one g, one h, one u, one w]

local instance : DecidableEq (Element I) := I.equal _

/-! ## What the code means at every interpretation that has the vocabulary -/

variable (stands : Stands I)
include stands

/-- The relation: one multiplier takes each base to its value. -/
theorem relation_means (g h u w x : Element I) :
    meaning I SameRatio.linked [] [four g h u w, one x] =
      pure (.bool (decide (u = x * g) && decide (w = x * h))) :=
  (meaning_over (checked := rfl) stands.held stands.has (statement := false) _ rfl _ _).trans rfl

/-- The check: the two equations of the response. -/
theorem check_means (g h u w a b c z : Element I) :
    meaning I check.linked [] [four g h u w, two a b, one c, one z] =
      pure (.bool (decide (z * g = a + c * u) && decide (z * h = b + c * w))) :=
  (meaning_over (checked := rfl) stands.held stands.has (statement := false) _ rfl _ _).trans rfl

omit stands in
/-- What the prover does, at an interpretation that admits its operations: it draws a nonce, says
its multiples of the two bases, hears a coin, and says the response. -/
def spoken {u : Vocabulary} (J : Interpretation u) (sum product : Element J → Element J → Element J)
    (samples : admits u Core.sample [] [.primitive key% "field"] = true)
    (tells : admits u Core.send []
      [.tuple [.primitive key% "field", .primitive key% "field"]] = true)
    (hears : admits u Core.getCoin [] [.primitive key% "field"] = true)
    (answers : admits u Core.send [] [.primitive key% "field"] = true)
    (g h x : Element J) : Process J (Val J.carrier) :=
  perform (⟨Core.sample, [], [.primitive key% "field"], samples, ()⟩ : Operation J) >>=
    fun nonce : Element J =>
  perform (⟨Core.send, [], [.tuple [.primitive key% "field", .primitive key% "field"]], tells,
    ((product nonce g, product nonce h, ()), ())⟩ : Operation J) >>= fun _ =>
  perform (⟨Core.getCoin, [], [.primitive key% "field"], hears, ()⟩ : Operation J) >>=
    fun coin : Element J =>
  perform (⟨Core.send, [], [.primitive key% "field"], answers,
    (sum nonce (product coin x), ())⟩ : Operation J) >>= fun _ =>
    pure (.tuple [.tuple [two (product nonce g) (product nonce h), one coin,
      one (sum nonce (product coin x))], .tuple [], .tuple [.tuple []]])

/-- The prover's program is that process, with the operations of the interpretation. -/
theorem speaker_means (g h u w x : Element I) :
    meaning I speaker [0, 1] [four g h u w, one x] =
      spoken I (· + ·) (· * ·) (admits_of_holds stands.held rfl) (admits_of_holds stands.held rfl)
        (admits_of_holds stands.held rfl) (admits_of_holds stands.held rfl) g h x := by
  have computed : meaning (own I) speaker [0, 1] [four g h u w, one x] =
      spoken (own I) (fun a b : Element I => a + b) (fun a b : Element I => a * b) rfl rfl rfl rfl
        g h x := by
    rw [show speaker = _ by cbv]
    rfl
  have passes : speaker.checked equal_ratio_line.vocabulary false = true := by
    rw [show speaker = _ by cbv]
    decide +kernel
  exact (meaning_over (checked := rfl) stands.held stands.has _ passes _ _).trans
    (congrArg (Process.widen stands.held) computed)

/-! ## The deployment over the line -/

omit stands

section Line

open QuodLibrary.Arithmetic (Presented carrier)

variable (width : Nat) (checked : (vocabulary width).check = .ok ())
  (F : Type) [Field F] [DecidableEq F] (presented : Presented F)

/-- The field at the interpretation of the scheme is the field that it is stated over. -/
instance : Field (Element (interpretation width checked F presented)) := inferInstanceAs (Field F)

/-- The interpretation of the scheme has the vocabulary of the text, at every width that has one. -/
theorem stands_line : Stands (interpretation width checked F presented) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

-- Its vocabulary has two functions of the line and the hash beside the five of the field.
example : ((vocabulary 64).functions.length, (vocabulary 64).operations.length,
    equal_ratio_line.vocabulary.functions.length, equal_ratio_line.vocabulary.operations.length) =
      (7, 1, 5, 0) := rfl

example (g h u w x : F) :
    meaning (interpretation width checked F presented) SameRatio.linked []
        [four g h u w, one x] =
      pure (.bool (decide (u = x * g) && decide (w = x * h))) :=
  relation_means (stands_line width checked F presented) g h u w x

example (g h u w a b c z : F) :
    meaning (interpretation width checked F presented) check.linked []
        [four g h u w, two a b, one c, one z] =
      pure (.bool (decide (z * g = a + c * u) && decide (z * h = b + c * w))) :=
  check_means (stands_line width checked F presented) g h u w a b c z

example (g h u w x : F) :
    meaning (interpretation width checked F presented) speaker [0, 1] [four g h u w, one x] =
      spoken (interpretation width checked F presented) (fun a b : F => a + b)
        (fun a b : F => a * b) rfl rfl rfl rfl g h x :=
  speaker_means (stands_line width checked F presented) g h u w x

end Line

end QuodSchemesTests.EqualRatioLine.OwnVocabulary
