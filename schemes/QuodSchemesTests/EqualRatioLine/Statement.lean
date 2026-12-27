module

import QuodSchemesTests.EqualRatioLine.Runs
import Demonstrandum.Bridge.Line.Transport
import Mathlib.NumberTheory.LucasLehmer

/-! Admission and the statements of equal ratio over the line, at concrete widths and fields.

The scheme draws a coin of a primitive type over the line. It is admitted where the library ranks
the field and the bytes of a slot reduce to the number of elements: over the integers modulo
`2 ^ 31 - 1` at 8 bytes and not at 7, modulo `2 ^ 255 - 19` at 64 bytes and not at 63, and modulo
`2 ^ 521 - 1` at 131 bytes and not at 64. Where the library does not rank the field it is not
admitted. The number of elements is the deployment's word: at a wrong one the scheme is admitted
where the slot does not reduce to the field. That `2 ^ 255 - 19` is a prime is a premise, and the
other two are proved to be. -/

namespace QuodSchemesTests.EqualRatioLine.Statement

open Demonstrandum Quod.Datum QuodLibrary.Transport QuodSchemes.EqualRatioLine
open QuodLibrary.Arithmetic (Presented residuesIn)
open QuodLibraryTests.Primes (large largeField small smallField)

/-! ## Admission -/

/-- At a width of the slot whose premises are decided, the scheme is admitted over every presented
field of at most `16 ^ width` elements. -/
theorem admitted_below {width : Nat} (decided : Decided width) (F : Type) [Field F]
    (presented : Presented F) (few : presented.ranked.size ≤ 16 ^ width) (size : Nat) :
    (scheme width size).admitted (vocabulary width) (overLine width F presented) = true := by
  rw [admitted_iff F presented decided, reduces, decide_eq_true (presented.ranked.rank 0).pos,
    decide_eq_true few, Bool.or_true, Bool.and_true]

/-- The deployment over the integers modulo `2 ^ 31 - 1`, each in four bytes, at a slot of 8
bytes. -/
abbrev here : Deployment := overLine 8 (ZMod small) smallField

example : (scheme 8 small).admitted (vocabulary 8) here = true :=
  admitted_below narrow _ smallField (by decide +kernel) small

/-- The scheme is admitted over the integers modulo `2 ^ 255 - 19`, each in 32 bytes, at a slot of
64 bytes. -/
theorem admitted_large (prime : Nat.Prime large) :
    haveI : Fact (Nat.Prime large) := ⟨prime⟩
    (scheme 64 large).admitted (vocabulary 64) (overLine 64 (ZMod large) largeField) = true :=
  haveI : Fact (Nat.Prime large) := ⟨prime⟩
  admitted_below wide _ largeField (by decide +kernel) large

/-- What is decided at a slot of 7 bytes. -/
theorem short : Decided 7 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- Each of the two widths is the least: at one byte fewer there is no coin of the field. At 7 bytes
-- the premises hold, and the scheme is not admitted.
example : reduces 7 small = false ∧ reduces 63 large = false := by decide +kernel
example : (scheme 7 small).admitted (vocabulary 7) (overLine 7 (ZMod small) smallField) =
    false := by
  rw [admitted_iff _ _ short]
  decide +kernel

/-- The deployment over the line at the same slot where the library ranks no field. -/
def unranked : Deployment :=
  lineDeployment purpose 0 8 1 (Ranks.none (QuodLibrary.Arithmetic.carrier (ZMod small))).sizes

-- **The ranks are what admits the coin**: where the library does not rank the field, the line draws
-- no coin of it, and the scheme is not admitted.
example : unranked.decodes (.primitive key% "field") = false := by decide +kernel
example : (scheme 8 small).admitted (vocabulary 8) unranked = false := by decide +kernel
-- **The deployment is taken at its word for them**: told that the field has one element, it draws
-- the coin from a slot of 7 bytes, and the scheme is admitted there. At the ranks of the library it
-- is not.
example : [(QuodLibrary.Arithmetic.ranks (ZMod small) smallField).sizes, fun _ => some 1].map
    (fun sizes => (scheme 7 small).admitted (vocabulary 7) (lineDeployment purpose 0 7 1 sizes)) =
      [false, true] := by decide +kernel

-- **The deployment makes the two programs with no table**, and at a width of which nothing is
-- decided. The control: at a slot of a byte more it makes another verifier, whose hash the
-- vocabulary of the scheme at this width does not declare, so the scheme is not admitted there.
example (width size : Nat) : (scheme width size).GeneratedProver (vocabulary width)
    (overLine width (ZMod small) smallField) (verifierCode width) (proverCode width)
    ⟨claimTy.eval [] [] [], .bytes, .primitive key% "field"⟩ :=
  programs _ smallField size
example : ((scheme 8 small).verifier (vocabulary 8) (overLine 9 (ZMod small) smallField)).map
      (fun code => (decide (code = verifierCode 8), code.checked (vocabulary 8))) =
        some (false, false) ∧
    (scheme 8 small).admitted (vocabulary 8) (overLine 9 (ZMod small) smallField) = false := by
  decide +kernel

/-- The record of the scheme deployed over the line holds at the table of its own assembly. -/
theorem deployed : LineDeployed here (table narrow (ZMod small) smallField) (scheme 8 small)
    purpose 0 Exchange.linked hearer decision (claimTy.eval [] [] [])
    (.primitive key% "field") :=
  lineDeployed _ smallField _ (table_installed narrow _ smallField) small

/-! ## The statement -/

-- At the names of the assembly each goal states the goal of the theory at the assembly's model, and
-- at names without the hash of the line it states nothing.
example (position) :
    statement 8 narrow.checked (ZMod small) smallField (request 8) position ↔
      GoalStatement here (model 8 narrow.checked (ZMod small) smallField) (scheme 8 small)
        position :=
  (statement_iff narrow _ smallField (by decide +kernel) (request 8) position).trans
    ⟨fun stated => stated.2, fun stated => ⟨rfl, stated⟩⟩
example (position) : ¬ statement 8 narrow.checked (ZMod small) smallField
    { request 8 with services := [] } position := fun stated =>
  absurd ((statement_iff narrow _ smallField (by decide +kernel) _ position).mp stated).1
    (by decide)

/-! ## A field that a slot of 64 bytes does not reduce to -/

/-- A prime of 521 bits, `2 ^ 521 - 1`. -/
@[irreducible] def huge : Nat := mersenne 521

instance : NeZero huge := ⟨by decide +kernel⟩

instance : Fact (Nat.Prime huge) := ⟨by
  unfold huge
  exact lucas_lehmer_sufficiency 521 (by norm_num) (by norm_num)⟩

theorem huge_misses : reduces 64 huge = false := by decide +kernel

/-- What is decided at a slot of 131 bytes. -/
theorem long : Decided 131 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- At a slot of 64 bytes no request of names states a goal of the scheme over the integers modulo
-- it, in whatever number of bytes they are written. At 131 bytes the scheme is admitted, and at one
-- byte fewer there is no coin.
example (bytes : Nat) (fits : huge ≤ 256 ^ bytes) (candidate : ModelRequest) (position) :
    ¬ statement 64 wide.checked (ZMod huge) (residuesIn huge bytes fits) candidate position :=
  refused wide _ _ huge_misses candidate position
example (bytes : Nat) (fits : huge ≤ 256 ^ bytes) :
    (scheme 131 huge).admitted (vocabulary 131)
      (overLine 131 (ZMod huge) (residuesIn huge bytes fits)) = true :=
  (admitted_iff _ _ long huge).trans (by decide +kernel : reduces 131 huge = true)
example : reduces 130 huge = false ∧ huge ≤ 256 ^ 66 := by decide +kernel

end QuodSchemesTests.EqualRatioLine.Statement
