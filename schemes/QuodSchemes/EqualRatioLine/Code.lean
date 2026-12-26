module

public import QuodSchemes.EqualRatioLine.Generated
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Signature

/-!
# Equal ratio over the line: what its programs mean

The meaning of each program of the scheme over a presented field, at every width, on a claim
`(g, h, u, v)`. The relation relates the claim to `x` where `u = x * g` and `v = x * h`
(`relates_iff`), so the claims of the witness `x` are the claims `(g, h, x * g, x * h)`
(`relates_claimAt`). The hearer hears a commitment `(a, b)`, draws a coin `c` of the field, hears a
response `z` and gives the three (`meaning_hearer`). The decision performs nothing: it returns
where `z * g = a + c * u` and `z * h = b + c * v`, and rejects elsewhere (`meaning_decision`). The
prover's program at the witness `x` draws a nonce `r`, says the commitment `(r * g, r * h)`, hears a
coin `c` and says the response `r + c * x` (`meaning_speaker`).

Each holds by computation: `cbv` computes the program that projection gives, and what the program
means at the claim is computed from that. The branch of the decision goes by the law of a branch.
Nothing here says how a value is written: a format is no part of what a program means.

The values are named by the field elements in them: a claim, a commitment and a transcript
(`ofClaim`, `ofCommit`, `ofTranscript`), and a claim at its type (`claimAt`). A message is read as a
commitment or as a field element, or as neither (`readCommit`, `readField`).
-/

namespace QuodSchemes.EqualRatioLine

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodLibrary.Arithmetic (carrier Presented field)

@[expose] public section

/-! ## The types and values -/

/-- The type of a field element. -/
abbrev fieldG : GroundTy := field.eval [] [] []

/-- The type of a claim. -/
abbrev claimG : GroundTy := claimTy.eval [] [] []

/-- The type of a commitment. -/
abbrev commitG : GroundTy := commitTy.eval [] [] []

section Values

variable {F : Type}

/-- A field element as a value. -/
def ofField (value : F) : Val (carrier F) := .primitive key% "field" value

/-- A claim as a value. -/
def ofClaim (g h u v : F) : Val (carrier F) :=
  .tuple [ofField g, ofField h, ofField u, ofField v]

/-- A commitment as a value. -/
def ofCommit (a b : F) : Val (carrier F) := .tuple [ofField a, ofField b]

/-- A transcript as a value: the commitment, the coin and the response. -/
def ofTranscript (a b c z : F) : Val (carrier F) := .tuple [ofCommit a b, ofField c, ofField z]

/-- A claim at its type, by its parts. -/
def claimAt (g h u v : F) : El (carrier F) claimG := ((g, h, u, v, ()) : F × F × F × F × Unit)

/-- Every claim is given by its parts. -/
theorem claimAt_surjective (stated : El (carrier F) claimG) :
    ∃ g h u v : F, stated = claimAt g h u v := ⟨_, _, _, _, rfl⟩

/-- The value of a claim. -/
theorem encode_claimAt (g h u v : F) :
    encode (carrier F) claimG (claimAt g h u v) = ofClaim g h u v := rfl

/-- The field element that a value is, where it is one. -/
def readField (message : Val (carrier F)) : Option F := decode (carrier F) fieldG message

/-- The two elements of the commitment that a value is, where it is one. -/
def readCommit (message : Val (carrier F)) : Option (F × F) :=
  (decode (carrier F) commitG message).map fun commit : F × F × Unit => (commit.1, commit.2.1)

theorem readField_ofField (value : F) : readField (ofField value) = some value := rfl

theorem readCommit_ofCommit (a b : F) : readCommit (ofCommit a b) = some (a, b) := rfl

end Values

variable {width : Nat} (checked : (vocabulary width).check = .ok ())
  (F : Type) [Field F] [DecidableEq F] (presented : Presented F)

/-! ## The relation -/

/-- **The relation**: `x` is a witness of a claim exactly where one multiplier `x` takes each base
to its value. -/
theorem relates_iff (g h u v x : F) :
    relates (interpretation width checked F presented) SameRatio.linked []
        [ofClaim g h u v, ofField x] ↔ u = x * g ∧ v = x * h := by
  have computed : meaning (interpretation width checked F presented) SameRatio.linked []
      [ofClaim g h u v, ofField x] =
        pure (.bool (decide (u = x * g) && decide (v = x * h))) := rfl
  rw [relates, computed, OracleComp.pure_inj]
  simp only [Val.bool.injEq, Bool.and_eq_true, decide_eq_true_eq]

/-- **The claims of a witness**: `x` is a witness of the claims that are two bases and their
multiples by `x`, and of no other. -/
theorem relates_claimAt (stated : El (carrier F) claimG) (x : F) :
    relates (interpretation width checked F presented) SameRatio.linked []
        [encode (carrier F) claimG stated, ofField x] ↔
      ∃ g h : F, stated = claimAt g h (x * g) (x * h) := by
  obtain ⟨g, h, u, v, rfl⟩ := claimAt_surjective stated
  rw [encode_claimAt, relates_iff]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨g, h, rfl⟩
  · rintro ⟨g', h', same⟩
    change ((g, h, u, v, ()) : F × F × F × F × Unit) = (g', h', x * g', x * h', ()) at same
    simp only [Prod.mk.injEq, and_true] at same
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same
    exact ⟨rfl, rfl⟩

/-! ## The verifier -/

/-- The verifier's node that hears a commitment. -/
def heardCommit : Operation (interpretation width checked F presented) :=
  ⟨Core.receive, [], [commitG], rfl, ()⟩

/-- The verifier's node that draws the coin. -/
def drawnCoin : Operation (interpretation width checked F presented) :=
  ⟨Core.coin, [], [fieldG], rfl, ()⟩

/-- The verifier's node that hears a response. -/
def heardResponse : Operation (interpretation width checked F presented) :=
  ⟨Core.receive, [], [fieldG], rfl, ()⟩

/-- **The hearer** hears a commitment, draws a coin, hears a response and gives the three. -/
theorem meaning_hearer (claim : Val (carrier F)) :
    meaning (interpretation width checked F presented) hearer [] [claim] =
      perform (heardCommit checked F presented) >>= fun commit : F × F × Unit =>
      perform (drawnCoin checked F presented) >>= fun coin : F =>
      perform (heardResponse checked F presented) >>= fun response : F =>
        pure (ofTranscript commit.1 commit.2.1 coin response) := by
  rw [show hearer = _ by cbv]
  rfl

/-- The decision from its branch on, at the values that it has computed by then: whether the check
passes, the parts of the transcript, and the arguments. -/
private def decides (passes : Bool) (values : List (Val (carrier F))) :
    Process (interpretation width checked F presented) (Val (carrier F)) :=
  evalStatements (interpretation width checked F presented)
    ⟨[], meanings (interpretation width checked F presented) [] [(check.linked, [])],
      packageMeanings (interpretation width checked F presented) [] []⟩ [] [
    .branch unit .boolean 0 [
      .mk [.exit .reject, .branch unit .variant 0 []] 0,
      .mk [.compute unit (.tuple [])] 0],
    .compute unit (.tuple [])] 0 [] (.bool passes :: values)

/-- The branch of the decision: it returns where the check passes, and rejects elsewhere. -/
private theorem decides_eq (passes : Bool) (values : List (Val (carrier F))) :
    decides checked F presented passes values =
      if passes then pure (.tuple []) else exit .reject := by
  unfold decides
  rw [evalStatements_cons, evalStatement_branch_boolean (interpretation width checked F presented)
    _ _ _ _ _ _ _ passes rfl]
  cases passes
  · show ((exit .reject : Process (interpretation width checked F presented) _) >>= _) >>= _ = _
    simp
    rfl
  · rfl

/-- **The decision** performs nothing: it returns where the two equations of the response hold, and
rejects elsewhere. -/
theorem meaning_decision (g h u v a b c z : F) :
    meaning (interpretation width checked F presented) decision []
        [ofClaim g h u v, ofTranscript a b c z] =
      if z * g = a + c * u ∧ z * h = b + c * v then pure (.tuple []) else exit .reject := by
  have computed : meaning (interpretation width checked F presented) decision []
      [ofClaim g h u v, ofTranscript a b c z] =
      decides checked F presented (decide (z * g = a + c * u) && decide (z * h = b + c * v))
        [ofField z, ofField c, ofCommit a b, ofTranscript a b c z, ofClaim g h u v] := by
    rw [show decision = _ by cbv]
    rfl
  rw [computed, decides_eq]
  exact if_congr (by simp only [Bool.and_eq_true, decide_eq_true_eq]) rfl rfl

/-! ## The prover -/

/-- The prover's node that draws the nonce. -/
def drawnNonce : Operation (interpretation width checked F presented) :=
  ⟨Core.sample, [], [fieldG], rfl, ()⟩

/-- The prover's node that says a commitment. -/
def saidCommit (a b : F) : Operation (interpretation width checked F presented) :=
  ⟨Core.send, [], [commitG], rfl, ((a, b, ()), ())⟩

/-- The prover's node that hears the coin. -/
def heardCoin : Operation (interpretation width checked F presented) :=
  ⟨Core.getCoin, [], [fieldG], rfl, ()⟩

/-- The prover's node that says a response. -/
def saidResponse (z : F) : Operation (interpretation width checked F presented) :=
  ⟨Core.send, [], [fieldG], rfl, (z, ())⟩

/-- **The prover's program**, at the witness `x`: it draws a nonce `r`, says the commitment
`(r * g, r * h)`, hears a coin `c`, says the response `r + c * x`, and gives the transcript, with
the empty output and the empty result of its role. -/
theorem meaning_speaker (g h u v x : F) :
    meaning (interpretation width checked F presented) speaker [0, 1]
        [ofClaim g h u v, ofField x] =
      perform (drawnNonce checked F presented) >>= fun nonce : F =>
      perform (saidCommit checked F presented (nonce * g) (nonce * h)) >>= fun _ =>
      perform (heardCoin checked F presented) >>= fun coin : F =>
      perform (saidResponse checked F presented (nonce + coin * x)) >>= fun _ =>
        pure (.tuple [ofTranscript (nonce * g) (nonce * h) coin (nonce + coin * x),
          .tuple [], .tuple [.tuple []]]) := by
  rw [show speaker = _ by cbv]
  rfl

end

end QuodSchemes.EqualRatioLine
