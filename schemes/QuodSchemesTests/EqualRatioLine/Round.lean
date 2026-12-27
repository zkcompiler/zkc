module

import Demonstrandum.Source.Round.Plain
import Demonstrandum.Source.Round.Means
import Demonstrandum.Source.Round.Programs
import QuodSchemes.EqualRatioLine.Soundness
import QuodSchemes.EqualRatio.Protocol
import QuodSchemes.Record.Round
import QuodSchemesTests.EqualRatioLine.Record

/-!
# Equal ratio over the line as a round

The stage of the scheme hears a commitment, draws a challenge of the field and hears a response,
and its decision is one told check. It is a round that commits to nothing, at every width
(`exchange_isPlain`), so the code of the stage is the round read off its description
(`code`), with nothing of the hearing or of the decision written out.

**The author's part** over a presented field, at every width: what the check means
(`check_meaning`), so that the decision gives an output claim only where the two equations of the
response hold (`passes_of_gives`); the conditions (`points`); that at most one challenge has a
response that passes where the claim has no witness (`one_coin`); and the part itself (`argument`).

**What follows from it by the library**: the record of soundness over the two generated programs
of the scheme (`record`), with errors of at most one over the number of elements (`record_error`),
and from it the goal of soundness of the scheme as its own module states it (`soundHolds`). The
record is the one that the scheme proves by hand from its hearing and its decision written out
(`QuodSchemes.EqualRatioLine.record`, over `hearing_eq`, `accepted_iff` and the meanings of the
hearer and of the decision). The same part gives the argument for soundness of the record of the
text (`QuodSchemes.OverLine.Argues.of_round`), at whatever assembly the catalogue means. Completeness
is not tried here.
-/

namespace QuodSchemesTests.EqualRatioLine.Round

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.EqualRatioLine
open QuodLibrary.Transport (goal_of_line)
open QuodLibrary.Arithmetic (carrier Presented)
open QuodSchemes.EqualRatio.Protocol (coin_eq_of_not_related)

/-! ## The stage is a round that commits to nothing -/

/-- The stage is typed jointly at every width: the kernel types its description, and the rest
holds of every vocabulary of the scheme. -/
theorem exchange_typed (width : Nat) : typedTree (vocabulary width) Exchange.linked = true := by
  change ((vocabulary width).holds equal_ratio_line.vocabulary &&
    passed Exchange.description.typed &&
    Exchange.description.fits (vocabulary width) 0 [] [] [(check.linked, [])] [] [] &&
    checkedAll (vocabulary width) false [(check.linked, [])] && true &&
    fillersMakeNoHandle [(check.linked, [])] && true && true) = true
  rw [show passed Exchange.description.typed = true by decide +kernel]
  rfl

/-- The stage as an export, at every width: it is typed, and its verifiers only hear. -/
def exchange (width : Nat) : Exported (vocabulary width) :=
  ⟨Exchange.linked, exchange_typed width, by decide +kernel⟩

theorem exchange_isPlain : Round.isPlain Exchange.linked = true := by decide +kernel

/-- What the kernel reads off the stage: a commitment heard, a challenge of the field and a
response heard. -/
example : Round.wire Exchange.linked [] = [.said commitG, .drawn fieldG, .said fieldG] := rfl

variable {width : Nat} (checked : (vocabulary width).check = .ok ())
  (F : Type) [Field F] [DecidableEq F] (presented : Presented F)

/-- **The code of the stage is the round read off its description**, at every width and every
presented field. -/
theorem code : Round.Code (interpretation width checked F presented) (exchange width) [] :=
  .of_plain (exchange width) rfl exchange_isPlain

/-! ## The author's part -/

/-- The two equations that a response has to satisfy. -/
def Passes (stated : F × F × F × F × Unit) (commit : F × F × Unit) (c z : F) : Prop :=
  z * stated.1 = commit.1 + c * stated.2.2.1 ∧ z * stated.2.1 = commit.2.1 + c * stated.2.2.2.1

/-- **What the check means.** -/
theorem check_meaning (g h u v a b c z : F) :
    meaning (interpretation width checked F presented) check.linked []
        [ofClaim g h u v, ofCommit a b, ofField c, ofField z] =
      pure (.bool (decide (z * g = a + c * u) && decide (z * h = b + c * v))) := rfl

/-- **The decision gives an output claim only where the two equations hold.** -/
theorem passes_of_gives {At : OracleLabel → Type}
    (behind : Round.Behind (interpretation width checked F presented) At)
    (g h u v a b c z : F) {output : Unit}
    (accepted : Round.gives behind Exchange.linked [] (claimAt g h u v)
      (((a, b, ()) : F × F × Unit), c, z, ()) = some output) :
    z * g = a + c * u ∧ z * h = b + c * v := by
  by_contra fails
  have refused : (decide (z * g = a + c * u) && decide (z * h = b + c * v)) = false := by
    rw [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact fails
  have none := Round.gives_of_outcomes behind (root := Exchange.linked) (sizes := [])
    (claim := claimAt g h u v) (values := (((a, b, ()) : F × F × Unit), c, z, ()))
    [some (.bool (decide (z * g = a + c * u) && decide (z * h = b + c * v))), some (.tuple [])]
    (output := none)
    (And.intro (Round.valueOf_of_pure (check_meaning checked F presented g h u v a b c z))
      fun holds => by rw [refused] at holds; cases holds) (by rw [refused]; rfl)
  rw [none] at accepted
  cases accepted

/-- The claims that have a witness. -/
def Valid (stated : El (carrier F) claimG) : Prop :=
  ∃ x : F, relates (interpretation width checked F presented) SameRatio.linked []
    [encode (carrier F) claimG stated, ofField x]

/-- **The conditions**: the claim has a witness; after the challenge, it has one or some response
passes; and at the end, it has one or the response passes. -/
def points {At : OracleLabel → Type} (stated : F × F × F × F × Unit) :
    Round.Points (interpretation width checked F presented) At false
      (Round.wire Exchange.linked []) :=
  (Valid checked F presented stated, fun commit : F × F × Unit =>
    (Valid checked F presented stated, fun c : F =>
      (Valid checked F presented stated ∨ ∃ z, Passes F stated commit c z, fun z : F =>
        Valid checked F presented stated ∨ Passes F stated commit c z)))

section Sound

variable [samplers : ∀ type,
  SampleableType (CoinOf (interpretation width checked F presented) type)]

/-- **At most one challenge has a response that passes**, where the claim has no witness. -/
theorem one_coin (coin : GroundTy.isCoin (vocabulary width).coinType fieldG = true)
    {stated : F × F × F × F × Unit} (unrelated : ¬ Valid checked F presented stated)
    (commit : F × F × Unit) :
    Pr{let c ← $ᵗ (CoinOf (interpretation width checked F presented) ⟨fieldG, coin⟩)}[
      Valid checked F presented stated ∨ ∃ z, Passes F stated commit c z] ≤
        1 / (presented.ranked.size : ENNReal) := by
  obtain ⟨g, h, u, v, ⟨⟩⟩ := stated
  obtain ⟨a, b, ⟨⟩⟩ := commit
  have different : ¬ QuodSchemes.EqualRatio.Protocol.related F ⟨g, h, u, v⟩ () :=
    fun ⟨x, related⟩ => unrelated ⟨x, (relates_iff checked F presented g h u v x).mpr related⟩
  by_cases one : ∃ c z, Passes F (g, h, u, v, ()) (a, b, ()) c z
  · obtain ⟨one, z, passes⟩ := one
    refine (prEvent_mono _ _ _ fun c event => ?_).trans_eq
      (@Ranked.drawn_one F _ (samplers ⟨fieldG, coin⟩) presented.ranked one)
    obtain ⟨z', passes'⟩ := event.resolve_left unrelated
    exact coin_eq_of_not_related different passes' passes
  · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun c event =>
      one ⟨c, event.resolve_left unrelated⟩) zero_le

/-- **The author's part of the equal ratio.** -/
noncomputable def argument {At : OracleLabel → Type}
    (behind : Round.Behind (interpretation width checked F presented) At) :
    Round.Argument behind Exchange.linked [] (Valid checked F presented) fun _ => True where
  points := points checked F presented
  errors := (1 / (presented.ranked.size : ENNReal), ())
  start _ held := held
  sound _ commit := ⟨id, fun coins fails => (Round.prEvent_after_last _ _).trans_le
    (one_coin checked F presented coins.1 fails commit), fun _ z =>
      ⟨fun held => held.imp_right fun passes => ⟨z, passes⟩, trivial⟩⟩
  finish := fun (g, h, u, v, ()) ((a, b, ()), c, z, ()) _ accepted _ =>
    .inr (passes_of_gives checked F presented behind g h u v a b c z accepted)

/-! ## What follows from it -/

/-- What a decision asks: nothing, since the vocabulary has no kind of oracle message. -/
def noAnswers : QueryImpl (Asks (interpretation width checked F presented)) Id := ⟨fun _ => ()⟩

/-- **The record of soundness over the generated programs**, at every width and every presented
field, from the author's part. It is of the same interaction and the same claims as the record
that the scheme proves by hand (`QuodSchemes.EqualRatioLine.record`). -/
noncomputable def record :
    RoundByRound (interaction checked F presented)
      (fun stated (_ : Unit) => ∃ x : F, relates (interpretation width checked F presented)
        SameRatio.linked [] [encode (carrier F) claimG stated, ofField x])
      (fun _ (_ : Unit) => True) (Backward.unit _ _ _ _)
      (fun _ path =>
        (argument checked F presented (.fixed (noAnswers checked F presented))).errors.at
          (Path.messages path).length) :=
  Round.Argument.programsSound (exported := exchange width) (sizes := [])
    (noAnswers checked F presented) (stagePrograms width).heard (stagePrograms width).decided rfl
    (argument checked F presented _) (code checked F presented)

/-- Its errors are at most one over the number of elements. -/
theorem record_error (path : Path (Val (carrier F)) (CoinTypeOf (vocabulary width))
      (CoinOf (interpretation width checked F presented))) :
    (argument checked F presented (.fixed (noAnswers checked F presented))).errors.at
      (Path.messages path).length ≤ 1 / (presented.ranked.size : ENNReal) :=
  (argument checked F presented _).errors.at_le ⟨le_rfl, trivial⟩ _

end Sound

/-! ## The goal of the scheme -/

variable [SampleableType F]

/-- **The goal of soundness of equal ratio over the line, from the author's part**: the statement
of the scheme's own module (`QuodSchemes.EqualRatioLine.soundHolds`), with the record above in the
place of the one proved by hand. The number of blocks and the bytes are the scheme's, read off its
description and its formats. -/
theorem soundHolds (decided : Decided width) (fits : reduces width presented.ranked.size = true)
    [samplers : ∀ type,
      SampleableType (CoinOf (interpretation width decided.checked F presented) type)] :
    GoalStatement (overLine width F presented) (model width decided.checked F presented)
      (scheme width presented.ranked.size) ⟨0, Nat.zero_lt_two⟩ := by
  let : ∀ type, SampleableType
      (CoinOf (table decided F presented).model.interpretation type) := samplers
  refine goal_of_line (table decided F presented) (scheme width presented.ranked.size)
    ⟨0, Nat.zero_lt_two⟩ rfl rfl rfl
    (lineDeployed F presented _ (table_installed decided F presented) _)
    (written decided.checked F presented) _ (record decided.checked F presented) 1
    (atMost decided.checked F presented)
    (1 / (presented.ranked.size : ENNReal))
    (fun _ path => record_error decided.checked F presented path) (fun _ => Iff.rfl) fun budget =>
      ⟨_, errorAt_sound width (pos_of_reduces fits) budget, ?_⟩
  rw [pow_one, Nat.cast_add, Nat.cast_one]
  rfl

/-! ## The argument of the text's record, from the same part -/

section Record

open QuodSchemes.OverLine (Argues)
open QuodSchemes.EqualRatioLine.Published
open QuodLibrary.Arithmetic (Primes.p25519)

/-- **The argument for soundness of the record of the text, from the author's part of its round**
(`QuodSchemes.OverLine.Argues.of_round`), at whatever assembly the catalogue means. The part above
is stated at the model that the scheme writes out, and the catalogue means that model
(`model_eq`), so the part is taken to the catalogue's by that equation. -/
noncomputable example {v : Vocabulary} {a : Assembly v}
    (means : QuodLibrary.catalogue.assembly Line.scheme.choices (Line.scheme.capacity []) =
      some ⟨v, a⟩)
    [samplers : ∀ type, SampleableType (CoinOf a.model.interpretation type)] :
    Argues Line.scheme [] a.model (types := carrier (ZMod (2 ^ 255 - 19))) (claim := claim)
      (witness := element) (Ratio (ZMod (2 ^ 255 - 19)))
      (1 / ((2 ^ 255 - 19 : Nat) : ENNReal)) := by
  let := uniform Primes.p25519
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp (Option.some.inj
    (means.symm.trans (meant takes_p25519 decided_wide (by decide))))
  obtain rfl := eq_of_heq same
  have part : ∀ I : Interpretation (vocabulary 64),
      I = interpretation 64 decided_wide.checked (ZMod Primes.p25519)
        (QuodSchemes.EqualRatioLine.presented Primes.p25519 32 takes_p25519) →
      ∀ [∀ type, SampleableType (CoinOf I type)],
        Σ' (answers : QueryImpl (Asks I) Id)
          (valid : El I.carrier (Round.claimType Exchange.linked []) → Prop)
          (argument : Round.Argument (.fixed answers) Exchange.linked [] valid fun _ => True),
          Computes I Line.scheme.relation [] (types := carrier (ZMod (2 ^ 255 - 19)))
              (claim := claim) (witness := element) (Ratio (ZMod (2 ^ 255 - 19))) ∧
            (∀ stated, valid stated ↔ ∃ known : El I.carrier element,
              relates I Line.scheme.relation []
                [encode I.carrier (Round.claimType Exchange.linked []) stated,
                  encode I.carrier element known]) ∧
            argument.errors.Within (1 / ((2 ^ 255 - 19 : Nat) : ENNReal)) := by
    rintro _ rfl drawn
    exact ⟨noAnswers _ _ _, Valid _ _ _, argument _ _ _ _, computes takes_p25519 decided_wide,
      fun _ => Iff.rfl, le_rfl, trivial⟩
  obtain ⟨answers, valid, argument, computed, related, within⟩ :=
    part _ (congrArg Model.interpretation (model_eq takes_p25519 decided_wide))
  exact Argues.of_round (stage := Exchange.linked)
    (Bool.and_eq_true_iff.mp QuodSchemesTests.EqualRatioLine.Record.ready).1
    QuodSchemesTests.EqualRatioLine.Record.made means rfl exchange_isPlain computed answers
    argument related within

end Record

end QuodSchemesTests.EqualRatioLine.Round
