module

public import Demonstrandum.Bridge.Opening.CommittingStage
public import Demonstrandum.Theory.Opening.Resources
public import Demonstrandum.Theory.Speaking.Along

/-!
# From the theory's prover to the code that commits

`committing_stage` (of `Demonstrandum.Bridge.Opening.CommittingStage`) reads the code that
commits as the theory's prover. This module reads the other way, for the honest run.

`committing_reaches`: where the two parts of the theory's prover run (`Opening.speaking_parts`),
the speaker at names under the theory's handler that commits and then the decision answered by
the prover, the deployed code, the speaker and then the decision under the handler that commits,
says on the wire the path of those two parts written as chunks, and returns the decision's value.
The speaker's part is the equation of the speaker (`committing_speaker`), and the decision's part
the equivalence of the decision at a table (`committing_decision_table`), read from the theory to
the code.

`compiled_permits`: a profile of slots that permits the coins of the hearing at names permits
the coins of the compiled hearing, since the hearing of the openings draws no coin.

SKELETON: real.
-/

@[expose] public section

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum OracleSpec OracleComp
open Saying

variable {v : Vocabulary} {I : Interpretation v}

/-- **The code that commits says what the theory's prover says.** Where the speaker at names
under the theory's handler that commits ends at what it kept and a path, and the decision
answered by the prover gives a value from there, the speaker and then the decision under the
deployed handler that commits says, in chunks, the whole path written as the wire, and returns
that value with a table. -/
theorem committing_reaches {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds}
    {keeps : OracleLabel → GroundTy}
    (P : Opening.Rules prim (ComOf I g) (SentOf I g) (QueryPosition I) (AnswerOf I)
      (EvidenceOf I g))
    (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g))
    (keptAs : ∀ label, g.serves label = true → A.Kept label → KeptOf I keeps label)
    (profile : Nat) (exact) (said : g.Said I profile)
    (programs : Programs I g keeps) (fixed) (answers)
    (reads : ∀ label payload index, P.read label payload index = I.read label payload.val index)
    (commits : Commits I g programs A keptAs fixed answers)
    (draw : Path (List UInt8) (CoinTypeOf v) (CoinOf I) → (type : CoinTypeOf v) →
      Option (CoinOf I type))
    (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (stated : El I.carrier claim) (speaker : Process I (Val I.carrier)) (keys : List Key)
    (own : List OperationKey) (local_ : own.all Apart = true)
    (speaks : Effects.Only ([Core.send.key, Core.getCoin.key] ++ keys.map (.ofKind · .send) ++ own)
      speaker)
    (asks : ∀ view, Effects.Only (keys.map (.ofKind · .query))
      (meaning I decision naturals [encode I.carrier claim stated, view]))
    (kept) (before path) (out : Val I.carrier)
    (first : Speaking.said (fixedAll I fixed + answering answers)
        (fun path => draw (Path.mapHeard (wireOf I profile g) path))
        ((simulateQ (A.committing (own := signature I))
          ((·.1) <$> (simulateQ (speakingNames I g profile) speaker).run 0)).run []) [] =
        some (kept, before))
    (second : Speaking.said (fixedAll I fixed + answering answers)
        (fun path => draw (Path.mapHeard (wireOf I profile g) path))
        (simulateQ (Opening.answer (own := signature I) P A (occurrenceFormat I profile g exact))
          (((namesOf I profile hearer decision naturals claim).over A.Saved).decision stated
            kept).run) before = some (some out, path)) :
    ∃ table, Speaking.said (fixedAll I fixed) draw (simulateQ (speakingChunks I profile)
        ((simulateQ (committing I g programs) (speaker >>= fun view =>
          meaning I decision naturals [encode I.carrier claim stated, view])).run [])) [] =
      some ((out, table), Path.mapHeard (wireOf I profile g) path) := by
  have code := committing_speaker I A keptAs profile said programs fixed answers commits
    draw keys own local_ speaker speaks [] []
  rw [simulateQ_map, StateT.run_map, Speaking.said_map] at first
  cases words : Speaking.said (fixedAll I fixed + answering answers)
      (fun path => draw (Path.mapHeard (wireOf I profile g) path))
      ((simulateQ (A.committing (own := signature I))
        ((simulateQ (speakingNames I g profile) speaker).run 0)).run []) [] with
  | none =>
    erw [words] at first
    cases first
  | some z =>
    obtain ⟨⟨⟨view, count⟩, saved⟩, mid⟩ := z
    erw [words] at first
    cases first
    refine ⟨heldOf I A keptAs saved, ?_⟩
    rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, Speaking.said_bind]
    erw [code, words]
    simp only [NamedInteraction.over, namesOf] at second
    exact (committing_decision_table I P A keptAs profile exact said programs fixed answers
      reads commits draw keys _ (asks view) saved mid (heldOf I A keptAs saved) out
      (Path.mapHeard (wireOf I profile g) path)).mpr ⟨rfl, path, rfl, second⟩

/-- **The slots of the compiled hearing.** A profile that permits the coins of the hearing at
names permits the coins of the compiled hearing. -/
theorem compiled_permits {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds}
    {Payload : OracleLabel → Type}
    (P : Opening.Rules prim (ComOf I g) Payload (QueryPosition I) (AnswerOf I) (EvidenceOf I g))
    (profile : Nat) (exact) (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (stated : El I.carrier claim) (ok : CoinTypeOf v → Prop) (capacity : Nat)
    (permits : ((namesOf I profile hearer decision naturals claim).hearing stated).permits ok
      capacity) :
    ((P.compile (occurrenceFormat I profile g exact)
      (namesOf I profile hearer decision naturals claim)).hearing stated).permits ok capacity :=
  Opening.slots_positioned (Opening.openingHearing_free (Com := ComOf I g)
    (occurrenceFormat I profile g exact) (namesOf I profile hearer decision naturals claim)
    stated) _ _ permits

end Demonstrandum.Opening

end
