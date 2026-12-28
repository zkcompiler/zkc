module

public import Demonstrandum.Bridge.Line.Transport
public import Demonstrandum.Source.Round.Means
public import Demonstrandum.Source.Round.Plain
public import Demonstrandum.Source.Round.Programs
public import Demonstrandum.Source.Round.Spoken
public import Demonstrandum.Statement.Games
public import Demonstrandum.Statement.Published
public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.PrimeGroup.Module
public import QuodLibrary.PrimeGroup.Unit
public import QuodLibrary.Transport.Unit
public import QuodSchemes.EqualLogarithm.Datum
public import QuodSchemes.Record.Round

/-!
# The author's part of the equality of two logarithms

The protocol of the text is one round that commits to nothing: the prover says a commitment, the
verifier draws a scalar, the prover says a response, and one check is told. What its author proves
is about the round as the description says it, at the assembly that a deployment over the line
means: the group of residues and the transport of the line, placed together, at every modulus and
order that the unit takes, every slot and every purpose.

**For soundness** the order is a prime, so that the scalars are a field. Two responses that pass
with one commitment at two scalars that differ give a witness (`multiple_of_two`): the difference
of the responses over the difference of the scalars. So where the claim has no witness at most one
scalar has a response that passes (`one_coin`), and the author's part of the round has the error
one over the order (`argument`). Nothing is asked of the modulus.

**For completeness** the response `r + c * x` passes at the commitment `(r * g, r * h)`
(`response`), at every order, so the round completes at a claim and its witness (`completes`).

The two are what is asked of the author of a record whose protocol is one round
(`QuodSchemes.OverLine.RoundSound`, `RoundComplete`), at the units placed together (`sound_round`,
`complete_round`).
-/

namespace QuodSchemes.EqualLogarithm

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodLibrary.PrimeGroup (Element)

/-! ## The mathematics -/

public section

/-- **Two responses give the multiple.** In a module over a field, where two responses pass with
one commitment at two scalars that differ, the second element is the multiple of the first by the
difference of the responses over the difference of the scalars. -/
theorem multiple_of_two {K M : Type} [Field K] [AddCommGroup M] [Module K M] {g u a : M}
    {c c' z z' : K} (different : c ≠ c') (first : z • g = a + c • u)
    (second : z' • g = a + c' • u) : u = ((c - c')⁻¹ * (z - z')) • g := by
  have difference : (z - z') • g = (c - c') • u := by
    rw [sub_smul, sub_smul, first, second]
    abel
  rw [mul_smul, difference, inv_smul_smul₀ (sub_ne_zero.mpr different)]

/-- **The response passes**: with the nonce `r`, the scalar `c` and the witness `x`. -/
theorem response {K M : Type} [Semiring K] [AddCommMonoid M] [Module K M] (g : M) (r c x : K) :
    (r + c * x) • g = r • g + c • x • g := by
  rw [add_smul, mul_smul]

end

/-! ## The assembly of a deployment over the line -/

@[expose] public section

variable {modulus order bytes scalarBytes width capacity : Nat} {line : Key}
  [NeZero modulus] [NeZero order]
  {fits : modulus ≤ 256 ^ bytes} {scalarFits : order ≤ 256 ^ scalarBytes}

/-- The units of the deployment: the transport of the line and the group with its scalars. -/
abbrev units (fits : modulus ≤ 256 ^ bytes) (scalarFits : order ≤ 256 ^ scalarBytes)
    (width capacity : Nat) (line : Key) : List PlacedUnit :=
  [QuodLibrary.Transport.placed width capacity line,
    QuodLibrary.PrimeGroup.placed modulus order bytes scalarBytes fits scalarFits]

/-- The type of a scalar. -/
abbrev scalarType : GroundTy := .primitive key% "field"

/-- The type of an element of the group. -/
abbrev elementType : GroundTy := .primitive key% "group"

/-- The type of a claim: two bases and their two multiples. -/
abbrev claimType : GroundTy := .tuple [elementType, elementType, elementType, elementType]

/-- **The relation**: the witness `x` of a claim `(g, h, u, w)` multiplies `g` to `u` and `h` to
`w`. In the group of residues, where the multiple is the power, it is the logarithm of `u` to the
base `g` and of `w` to the base `h`. -/
def Multiple (K M : Type) [SMul K M] : M × M × M × M × Unit → K → Prop :=
  fun (g, h, u, w, _) x => u = x • g ∧ w = x • h

variable (together : PlacedUnit.Together [] (units fits scalarFits width capacity line))

/-- The interpretation of the units placed together. -/
abbrev interpretation : Interpretation (PlacedUnit.vocabulary [] (units fits scalarFits width
    capacity line)) :=
  (PlacedUnit.library together).interpretation

/-- A claim at its type, by its parts. -/
def claimAt (g h u w : Element modulus order) : El (interpretation together).carrier claimType :=
  ((g, h, u, w, ()) : Element modulus order × Element modulus order × Element modulus order ×
    Element modulus order × Unit)

/-- The two equations that a response has to satisfy. -/
def Passes (stated : Element modulus order × Element modulus order × Element modulus order ×
      Element modulus order × Unit) (commit : Element modulus order × Element modulus order × Unit)
    (c z : ZMod order) : Prop :=
  z • stated.1 = commit.1 + c • stated.2.2.1 ∧ z • stated.2.1 = commit.2.1 + c • stated.2.2.2.1

/-- The claims that have a witness. -/
def Valid (stated : El (interpretation together).carrier claimType) : Prop :=
  ∃ x : ZMod order, relates (interpretation together) SameLogarithm.linked []
    [encode (interpretation together).carrier claimType stated, .primitive key% "field" x]

end

public section

variable {modulus order bytes scalarBytes width capacity : Nat} {line : Key}
  [NeZero modulus] [NeZero order]
  {fits : modulus ≤ 256 ^ bytes} {scalarFits : order ≤ 256 ^ scalarBytes}
  (together : PlacedUnit.Together [] (units fits scalarFits width capacity line))

/-- **What the check means.** -/
theorem check_meaning (g h u w a b : Element modulus order) (c z : ZMod order) :
    meaning (interpretation together) check.linked []
        [.tuple [.primitive key% "group" g, .primitive key% "group" h, .primitive key% "group" u,
            .primitive key% "group" w],
          .tuple [.primitive key% "group" a, .primitive key% "group" b],
          .primitive key% "field" c, .primitive key% "field" z] =
      pure (.bool (decide (z • g = a + c • u) && decide (z • h = b + c • w))) := rfl

/-- **What the relation means**: the witness is the multiple of both pairs. -/
theorem relates_iff (g h u w : Element modulus order) (x : ZMod order) :
    relates (interpretation together) SameLogarithm.linked []
        [encode (interpretation together).carrier claimType (claimAt together g h u w),
          .primitive key% "field" x] ↔ u = x • g ∧ w = x • h := by
  have computed : meaning (interpretation together) SameLogarithm.linked []
      [encode (interpretation together).carrier claimType (claimAt together g h u w),
        .primitive key% "field" x] =
        pure (.bool (decide (u = x • g) && decide (w = x • h))) := rfl
  rw [relates, computed, OracleComp.pure_inj]
  simp only [Val.bool.injEq, Bool.and_eq_true, decide_eq_true_eq]

/-- **The relation of the text computes the multiple of both pairs.** -/
theorem computes : Computes (interpretation together) SameLogarithm.linked []
    (types := QuodLibrary.PrimeGroup.carrier modulus order) (claim := claimType)
    (witness := scalarType)
    (Multiple (ZMod order) (Element modulus order)) :=
  ⟨⟨rfl, rfl, rfl, rfl, trivial⟩, rfl, fun (g, h, u, w, ()) x => relates_iff together g h u w x⟩

/-! ## Completeness -/

theorem exchange_isPlain : Round.isPlain Exchange.linked = true := by decide +kernel

theorem exchange_isSpoken : Round.isSpoken Exchange.linked = true := by decide +kernel

/-- **The round completes** at a claim of the multiple `x` and the witness `x`: at every nonce and
every scalar drawn, the told check holds of the commitment and the response that the description
computes. -/
theorem completes
    (supported : Supported (PlacedUnit.vocabulary [] (units fits scalarFits width capacity line))
      Exchange.linked) (g h : Element modulus order) (x : ZMod order) :
    Round.Completes (interpretation together) ⟨Exchange.linked, supported⟩ []
      (claimAt together g h (x • g) (x • h)) ((x, ()) : ZMod order × Unit) fun _ _ => True := by
  refine .of_steps (by cbv) ?_
  intro (r : ZMod order) (c : ZMod order)
  exact And.intro (Round.valueOf_of_holds
      (check_meaning together g h (x • g) (x • h) (r • g) (r • h) c (r + c * x))
      (Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (response g r c x), decide_eq_true (response h r c x)⟩))
    (Exists.intro () (Exists.intro ((), ()) ⟨rfl, rfl, trivial⟩))

/-- **The author's part for completeness**, at every modulus and order, slot and purpose. -/
theorem complete_round : OverLine.RoundComplete (interpretation together) SameLogarithm.linked []
    Exchange.linked (types := QuodLibrary.PrimeGroup.carrier modulus order) (witness := scalarType)
    (Multiple (ZMod order) (Element modulus order)) := by
  refine ⟨computes together, ?_⟩
  rintro supported ⟨g, h, u, w, ⟨⟩⟩ (x : ZMod order) related
  obtain ⟨rfl, rfl⟩ := (relates_iff together g h u w x).mp related
  exact ⟨((x, ()) : ZMod order × Unit), rfl, completes together supported g h x⟩

/-! ## Soundness -/

/-- **The decision gives an output claim only where the two equations hold.** -/
theorem passes_of_gives {At : OracleLabel → Type}
    (behind : Round.Behind (interpretation together) At)
    (g h u w a b : Element modulus order) (c z : ZMod order) {output : Unit}
    (accepted : Round.gives behind Exchange.linked [] (claimAt together g h u w)
      (((a, b, ()) : Element modulus order × Element modulus order × Unit), c, z, ()) =
        some output) :
    z • g = a + c • u ∧ z • h = b + c • w := by
  by_contra fails
  have refused : (decide (z • g = a + c • u) && decide (z • h = b + c • w)) = false := by
    rw [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact fails
  have none := Round.gives_of_outcomes behind (root := Exchange.linked) (sizes := [])
    (claim := claimAt together g h u w)
    (values := (((a, b, ()) : Element modulus order × Element modulus order × Unit), c, z, ()))
    [some (.bool (decide (z • g = a + c • u) && decide (z • h = b + c • w))), some (.tuple [])]
    (output := none)
    (And.intro (Round.valueOf_of_pure (check_meaning together g h u w a b c z))
      fun holds => by rw [refused] at holds; cases holds) (by rw [refused]; rfl)
  rw [none] at accepted
  cases accepted

end

@[expose] public section

variable {modulus order bytes scalarBytes width capacity : Nat} {line : Key}
  [NeZero modulus] [NeZero order]
  {fits : modulus ≤ 256 ^ bytes} {scalarFits : order ≤ 256 ^ scalarBytes}
  (together : PlacedUnit.Together [] (units fits scalarFits width capacity line))

/-- **The conditions**: the claim has a witness; after the scalar is drawn, it has one or some
response passes; and at the end, it has one or the response passes. -/
def points {At : OracleLabel → Type} (stated : Element modulus order × Element modulus order ×
    Element modulus order × Element modulus order × Unit) :
    Round.Points (interpretation together) At false (Round.wire Exchange.linked []) :=
  (Valid together stated, fun commit : Element modulus order × Element modulus order × Unit =>
    (Valid together stated, fun c : ZMod order =>
      (Valid together stated ∨ ∃ z, Passes stated commit c z, fun z : ZMod order =>
        Valid together stated ∨ Passes stated commit c z)))

end

public section

variable {modulus order bytes scalarBytes width capacity : Nat} {line : Key}
  [NeZero modulus] [NeZero order] [Fact (Nat.Prime order)]
  {fits : modulus ≤ 256 ^ bytes} {scalarFits : order ≤ 256 ^ scalarBytes}

variable (together : PlacedUnit.Together [] (units fits scalarFits width capacity line))
  [samplers : ∀ type, SampleableType (CoinOf (interpretation together) type)]

/-- **At most one scalar has a response that passes**, where the claim has no witness. -/
theorem one_coin
    (coin : GroundTy.isCoin (PlacedUnit.vocabulary [] (units fits scalarFits width capacity
      line)).coinType scalarType = true)
    {stated : Element modulus order × Element modulus order × Element modulus order ×
      Element modulus order × Unit} (unrelated : ¬ Valid together stated)
    (commit : Element modulus order × Element modulus order × Unit) :
    Pr{let c ← $ᵗ (CoinOf (interpretation together) ⟨scalarType, coin⟩)}[
      Valid together stated ∨ ∃ z, Passes stated commit c z] ≤ 1 / (order : ENNReal) := by
  obtain ⟨g, h, u, w, ⟨⟩⟩ := stated
  obtain ⟨a, b, ⟨⟩⟩ := commit
  by_cases one : ∃ c z, Passes (g, h, u, w, ()) (a, b, ()) c z
  · obtain ⟨one, z, passes⟩ := one
    refine (prEvent_mono _ _ _ fun c event => ?_).trans_eq
      (@Ranked.drawn_one (ZMod order) _ (samplers ⟨scalarType, coin⟩)
        (QuodLibrary.Arithmetic.residues order) one)
    obtain ⟨z', passes'⟩ := event.resolve_left unrelated
    by_contra different
    exact unrelated ⟨_, (relates_iff together g h u w _).mpr
      ⟨multiple_of_two different passes'.1 passes.1, multiple_of_two different passes'.2 passes.2⟩⟩
  · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun c event =>
      one ⟨c, event.resolve_left unrelated⟩) zero_le

/-- **The author's part of the round**, with the error one over the order. -/
@[expose] noncomputable def argument {At : OracleLabel → Type}
    (behind : Round.Behind (interpretation together) At) :
    Round.Argument behind Exchange.linked [] (Valid together) fun _ => True where
  points := points together
  errors := (1 / (order : ENNReal), ())
  start _ held := held
  sound _ commit := ⟨id, fun coins fails => (Round.prEvent_after_last _ _).trans_le
    (one_coin together coins.1 fails commit), fun _ z =>
      ⟨fun held => held.imp_right fun passes => ⟨z, passes⟩, trivial⟩⟩
  finish := fun (g, h, u, w, ()) ((a, b, ()), c, z, ()) _ accepted _ =>
    .inr (passes_of_gives together behind g h u w a b c z accepted)

/-- The error of each block of the author's part is one over the order. -/
theorem argument_within {At : OracleLabel → Type}
    (behind : Round.Behind (interpretation together) At) :
    (argument together behind).errors.Within (1 / (order : ENNReal)) :=
  ⟨le_rfl, trivial⟩

/-- **The author's part for soundness**, at every modulus and every order that is a prime, slot and
purpose. -/
theorem sound_round : OverLine.RoundSound (interpretation together) SameLogarithm.linked []
    Exchange.linked (types := QuodLibrary.PrimeGroup.carrier modulus order) (witness := scalarType)
    (Multiple (ZMod order) (Element modulus order)) (1 / (order : ENNReal)) :=
  ⟨computes together, ⟨fun _ => ()⟩, Valid together, argument together _, fun _ => Iff.rfl,
    argument_within together _⟩

end

end QuodSchemes.EqualLogarithm
