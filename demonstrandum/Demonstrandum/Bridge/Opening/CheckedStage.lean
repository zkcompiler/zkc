module

public import Demonstrandum.Bridge.Opening.CheckedHearer

/-!
# The stage under the handler that checks

A stage is a hearer and then a decision. Its checked hearing splits at the end of the hearer
(`Checking.ending`, `Checking.hearing_bind`); the decision's part holds plain chunks only
(`Checking.wire_plain`), and where the occurrences are separate its immediate acceptance is the
theory's hearing of the openings, accepted by the compiled interaction (`Checking.suffix`).
With the checked hearer and the checked decision this gives the stage: the code reaches a value
from chunks exactly where the interaction at names, compiled by the rules of the commitments,
hears a transcript on those chunks and accepts it at the value (`checked_stage`).

SKELETON: real.
-/

@[expose] public section

/-! ## Splitting hearing from decision and recognizing the occurrence suffix -/

namespace Demonstrandum.Opening.Checking

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects

variable {M C : Type} {D : C → Type} [DecidableEq C] {α β : Type}

/-- A hearing and its continuation reach a value exactly where the path splits into a part
that reaches a value of the first and a rest that reaches the value from it. -/
theorem ending (h : Hearing M C D α) (k : α → Hearing M C D β)
    (path : Path M C D) (out : β) :
    (h.bind k).advance path = some (.done out) ↔
      ∃ x front rest, path = front ++ rest ∧ h.advance front = some (.done x) ∧
        (k x).advance rest = some (.done out) := by
  constructor
  · intro ok
    rcases eq : h.seam path with _ | ⟨front,x,rest⟩
    · rw [Hearing.advance_bind_of_seam_none h k eq] at ok
      cases atEnd : h.advance path with
      | none => rw [atEnd] at ok; cases ok
      | some node =>
        rw [atEnd] at ok
        cases node with
        | done x =>
          exact ⟨x,path,[],by simp,atEnd,by simpa [Hearing.advance, Hearing.bind] using ok⟩
        | _ => cases ok
    · rw [Hearing.advance_bind_of_seam h k eq] at ok
      obtain ⟨split,first⟩ := Hearing.seam_eq_some.mp eq
      exact ⟨x,front,rest,split,first,ok⟩
  · rintro ⟨x,front,rest,split,first,ok⟩
    rw [Hearing.advance_bind_of_seam h k (Hearing.seam_eq_some.mpr ⟨split,first⟩)]
    exact ok

variable {v : Vocabulary} {I : Interpretation v} {g : Grounds} {profile : Nat}
  {test : Occurrence I g → Process I Bool}
  {fixed : (op : Operation I) → Option (El I.carrier op.reply)}

/-- The checked hearing of a sequence is the checked hearing of the first, and then of the
rest at its value and table. -/
theorem hearing_bind (p : Process I α) (k : α → Process I β) (table : Table I g) :
    checkedHearing I profile g test fixed (p >>= k) table =
      (checkedHearing I profile g test fixed p table).bind fun pair =>
        checkedHearing I profile g test fixed (k pair.1) pair.2 := by
  unfold checkedHearing
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, hearingOfBy_bind]

/-- The chunks of plain messages are the chunks. -/
theorem plain_wire (path : Path Bytes (CoinTypeOf v) (CoinOf I)) :
    Path.mapHeard (wireOf I profile g) (Path.mapHeard .plain path) = path := by
  induction path with
  | nil => rfl
  | cons a _ ih => cases a <;> exact congrArg (List.cons _) ih

open Opening in
/-- A path on which a decision is accepted immediately holds plain messages only. -/
theorem wire_plain (format : Format Bytes (AnswerOf I) (EvidenceOf I g))
    (valid : Occurrence I g → Prop) (program : OracleComp (WithCom I g) (Option α))
    (path : Path (Messages I g) (CoinTypeOf v) (CoinOf I)) (out : α)
    (accepted : immediate format valid program path out) :
    Path.mapHeard .plain (Path.mapHeard (wireOf I profile g) path) = path := by
  induction program using OracleComp.inductionOn generalizing path with
  | pure x =>
    change path = [] ∧ _ at accepted
    rw [accepted.1]
    rfl
  | query_bind q k ih =>
    rw [immediate, construct_query_bind] at accepted
    rcases path with _ | ⟨(⟨m | ⟨l,c⟩⟩ | ⟨t,x⟩), path⟩
    · cases accepted
    · cases read : format.read q.1 m with
      | none => simp [read] at accepted
      | some r =>
        simp only [read] at accepted
        exact congrArg (List.cons (.heard (.plain m))) (ih r.1 path accepted.2)
    · cases accepted
    · cases accepted

end Demonstrandum.Opening.Checking

/-! ## Acceptance of the complete suffix fixes the initial view and the output -/

namespace Demonstrandum.Opening.Checking

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects
open Opening

variable {Label B C Claim View Output ι : Type} {D : C → Type}
  [DecidableEq Label] [DecidableEq C] {R N E Com Payload : Label → Type}
  {prim : OracleSpec.{0,0} ι}
  (P : Rules prim Com Payload N R E) (answers : QueryImpl prim Id)
  (format : Format B R E) (names : NamedInteraction B Label C D N R Claim View Output)
  (valid : Assertion Com N R E → Prop)

/-- **The suffix of the decision**: where the occurrences are separate, an immediate
acceptance of the decision is the theory's hearing of the openings reaching a transcript that the
compiled interaction accepts. -/
theorem suffix (separate : Separate P answers valid)
    (claim : Claim) (initial : View × Handles Label Com)
    (path : Path (Heard B Label Com) C D) (out : Output) :
    immediate format valid ((names.over Com).decision claim initial).run path out ↔
      ∃ tr, (Opening.openingHearing format names claim initial).advance path = some (.done tr) ∧
        ((P.compile format names).answered answers).accepts claim tr out := by
  rw [immediate_iff]
  simp only [Opening.openingHearing, Hearing.advance_map, Rules.accepts_iff, separate _]
  cases reached :
      (driveDecision format ((names.over Com).decision claim initial).run).advance path with
  | none => simp
  | some h =>
    cases h with
    | done data =>
      obtain ⟨res,items⟩ := data
      simp [Hearing.map]
      exact and_comm
    | _ => simp [Hearing.map]

end Demonstrandum.Opening.Checking

/-! ## The checking handler and the compiled decision accept the same complete paths -/

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum OracleSpec OracleComp
open Checking

variable {v : Vocabulary} (I : Interpretation v)

/-- **The checked stage**: the hearer and then the decision of code, under the handler that
checks, reach a value from chunks exactly where the interaction at names, compiled by the rules
of the commitments, hears a transcript on a path whose chunks are the wire and accepts it at the
value. -/
theorem checked_stage {g : Grounds} {ι : Type} {prim : OracleSpec.{0, 0} ι}
    {Payload : OracleLabel → Type}
    (P : Opening.Rules prim (ComOf I g) Payload (QueryPosition I) (AnswerOf I) (EvidenceOf I g))
    (answers : QueryImpl prim Id) (profile : Nat) (exact)
    (test : Occurrence I g → Process I Bool) (fixed) (valid : Occurrence I g → Prop)
    [DecidablePred valid] (tests : Tests I g test fixed valid)
    (separate : Opening.Separate P answers valid)
    (canonical : I.formats.canonical profile) (said : g.Said I profile)
    (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (stated : El I.carrier claim) (keys : List Key)
    (hears : Effects.Only ([Core.coin.key, Core.receive.key] ++ keys.map (.ofKind · .receive))
      (meaning I hearer naturals [encode I.carrier claim stated]))
    (asks : ∀ view, Effects.Only (keys.map (.ofKind · .query))
      (meaning I decision naturals [encode I.carrier claim stated, view]))
    (wire : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) (out : Val I.carrier) :
    let compiled := P.compile (occurrenceFormat I profile g exact)
      (namesOf I profile hearer decision naturals claim)
    (∃ table, (checkedHearing I profile g test fixed
        (meaning I hearer naturals [encode I.carrier claim stated] >>= fun view =>
          meaning I decision naturals [encode I.carrier claim stated, view]) []).advance wire =
        some (.done (out, table))) ↔
      ∃ path transcript, Path.mapHeard (wireOf I profile g) path = wire ∧
        (compiled.hearing stated).advance path = some (.done transcript) ∧
        (compiled.answered answers).accepts stated transcript out := by
  let fmt := occurrenceFormat I profile g exact
  let names := namesOf I profile hearer decision naturals claim
  let over := names.over (ComOf I g)
  let hear := meaning I hearer naturals [encode I.carrier claim stated]
  let ask := fun view => meaning I decision naturals [encode I.carrier claim stated,view]
  let way := wireOf I profile g
  have prefixAt := checked_hearer I profile g test fixed canonical said keys hear hears []
  have queryAt := fun view => checked_decision_table I profile g exact said test fixed valid
    tests keys (ask view) (asks view)
  have tailAt := suffix P answers fmt names valid separate stated
  constructor
  · rintro ⟨after,finished⟩
    rw [hearing_bind, Checking.ending] at finished
    obtain ⟨⟨view,table⟩,front,rest,rfl,first,last⟩ := finished
    obtain ⟨initial,same,there⟩ := (prefixAt table front view).mp first
    have decisionOk := ((queryAt view table after rest out).mp last).2
    obtain ⟨tr,reached,accepted⟩ :=
      (tailAt (view,table) (Path.mapHeard .plain rest) out).mp decisionOk
    refine ⟨initial ++ Path.mapHeard .plain rest,tr,?_,?_,accepted⟩
    · rw [Path.mapHeard_append,same,plain_wire]
    · exact (Checking.ending (over.hearing stated)
        (Opening.openingHearing fmt names stated) _ _).mpr
        ⟨(view,table),initial,_,rfl,there,reached⟩
  · rintro ⟨path,tr,rfl,reached,accepted⟩
    obtain ⟨⟨view,table⟩,front,rest,rfl,first,last⟩ :=
      (Checking.ending (over.hearing stated)
        (Opening.openingHearing fmt names stated) path tr).mp reached
    have decisionOk := (tailAt (view,table) rest out).mpr ⟨tr,last,accepted⟩
    refine ⟨table,?_⟩
    rw [hearing_bind, Checking.ending, Path.mapHeard_append]
    refine ⟨(view,table),Path.mapHeard way front,Path.mapHeard way rest,?_,?_,?_⟩
    · rfl
    · exact (prefixAt table _ view).mpr ⟨front,rfl,first⟩
    · apply (queryAt view table table _ out).mpr
      rw [wire_plain fmt valid _ rest out decisionOk]
      exact ⟨rfl,decisionOk⟩

end Demonstrandum.Opening

end
