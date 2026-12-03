import Zkc.Tests.Core.Deployment.LineEveryPath
import Zkc.Core.Scheme.LinesQuestion

/-!
What the question of a draw names, at the Schnorr record of the fixtures.

`Lines.Derived.transcriptOf_injective` asks the law of the suite's unit layout at the scheme
(`Lines.UnitsLawful`). Here it is met (`schnorr_units_lawful`): the record's three labels (of
the statement's one input, of the commitment's site and of the challenge's) are each read back
by the format of bytes, by an evaluation in the kernel before any units; and the point's leaf
reads back every valid point (`toy_reads`). So at this record two statements and two views
with one transcript are one statement and one view (`schnorr_transcript_names`), and the
transcript is defined at a statement and a view of it (`schnorr_transcript_made`): two
statements have two transcripts (`schnorr_statements_differ`), and so have a commitment and
another (`schnorr_commitments_differ`).

`Lines.Derived.verifier_asks` has no hypothesis beyond that the scheme is derived;
`schnorr_verifier_asks` is the theorem at the record's verifier under its own lines. On one
path of that verifier in the asked world (the commitment `9`, the service's one unit `3`, the
response `4`), read by `Process.walk`, the verifier returns and the view that the automaton
reaches is the commitment at its site and the challenge's coin with one draw of one unit
(`schnorr_verifier_view`), so the transcript of the statement and that view is defined, by
the theorem (`schnorr_verifier_transcript`).

The instances are of one message, one coin and one draw. A coin with more than one draw, a
coin whose plan asks nothing, two coins, and one site more than once in a loop have none.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

set_option maxRecDepth 100000

/-! ## The record's derived part and its labels -/

theorem schnorr_derived : schnorrLines.derived.isSome = true := by kernel_rfl

/-- What the Schnorr record holds of its transcript. -/
noncomputable def schnorrDerived : schnorrLines.DerivedPart :=
  schnorrLines.derived.get schnorr_derived

theorem schnorr_some : schnorrLines.derived = some schnorrDerived :=
  (Option.some_get schnorr_derived).symm

/-- The site of the commitment and the site of the challenge. -/
def commitmentSite : Site := ⟨[], ⟨12⟩⟩
def challengeSite : Site := ⟨[], ⟨13⟩⟩

/-- The labels that the record's line computes. -/
theorem schnorr_labels :
    schnorrDerived.labels schnorrLines =
      [stmtLabel 0, msgLabel commitmentSite, drawLabel challengeSite] := by
  kernel_rfl

/-- A format reads back a value where its reader, on what its writer gives for the value
followed by any units, gives the value and the units: the form that an evaluation checks. -/
theorem readsBack_of_read {E U A : Type} (f : Format E U A) (a : A)
    (read : ∀ rest, (match f.write a with
      | .ok units => f.read (units ++ rest)
      | .error why => .error why) = .ok (a, rest)) :
    ∃ units, f.write a = .ok units ∧ ∀ rest, f.read (units ++ rest) = .ok (a, rest) := by
  cases wrote : f.write a with
  | error why =>
      have none_ := read []
      rw [wrote] at none_
      cases none_
  | ok units =>
      refine ⟨units, rfl, fun rest => ?_⟩
      have one := read rest
      rw [wrote] at one
      exact one

/-- **The format of bytes reads back each label of the record**, before any units. -/
theorem schnorr_labels_read :
    (schnorrDerived.format deployModel schnorrLines bytesTy).ReadsBack fun v =>
      ∃ label, label ∈ schnorrDerived.labels schnorrLines ∧
        ∃ bytes, v = labelValue deployModel label bytes := by
  intro v ⟨label, inside, bytes, same⟩
  subst same
  rw [schnorr_labels] at inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl
  · exact readsBack_of_read _ _ fun rest => by kernel_rfl
  · exact readsBack_of_read _ _ fun rest => by kernel_rfl
  · exact readsBack_of_read _ _ fun rest => by kernel_rfl

/-- The types of the statement and of what is absorbed are the point's. -/
theorem schnorr_types :
    statementOf schnorrLines.entry schnorrLines.prover schnorrLines.verifier ++
        schnorrDerived.absorbed.map (·.2.1) = [dPoint, dPoint] := by
  kernel_rfl

/-- The record's leaf of a point is the fixtures' writer and reader of a point. -/
theorem schnorr_point_leaf :
    (schnorrDerived.units.find dPoint).map (fun leaf => (leaf.write.hdr.key, leaf.read.hdr.key)) =
      some (⟨103⟩, ⟨106⟩) := by
  kernel_rfl

/-- **The suite's unit layout is lawful at the Schnorr record.** -/
theorem schnorr_units_lawful : schnorrLines.UnitsLawful deployModel schnorrDerived where
  labels := schnorr_labels_read
  values := by
    intro τ inside
    obtain ⟨leaves, _, _, _⟩ := schnorrLines.derived_covered schnorr_some
    have covered := leaves τ (List.mem_cons_of_mem _ inside)
    rw [schnorr_types] at inside
    have isPoint : τ = dPoint := by
      rcases List.mem_cons.mp inside with here | later
      · exact here
      · exact List.mem_singleton.mp later
    subst isPoint
    refine Lines.Derived.format_readsBack (fun leaf at_ ref found => ?_) covered
    have isLeaf : leaf = dPoint := List.mem_singleton.mp at_
    subst isLeaf
    have keys := schnorr_point_leaf
    rw [found] at keys
    obtain ⟨wkey, rkey⟩ := Prod.mk.inj (Option.some.inj keys)
    exact toy_reads schnorrLines.admitted schnorr_over_the_fixtures.1 _ _ ref (.inr wkey)
      (.inr rkey)

/-! ## The transcript names the statement and the view -/

/-- A view of a run of the scheme: the commitment at its site, and the challenge's coin with
one draw of one unit. -/
def schnorrView (commitment : Nat) : List (Lines.Seen deployModel) :=
  [.message commitmentSite dPoint commitment, .coin challengeSite [1]]

/-- A statement of the scheme: one point. -/
def schnorrStatementOf (x : Nat) : List ((τ : deployVocab.Ty) × deployModel.Val τ) :=
  [⟨dPoint, x⟩]

theorem schnorr_statement_types (x : Nat) :
    (schnorrStatementOf x).map (·.1) =
      statementOf schnorrLines.entry schnorrLines.prover schnorrLines.verifier := by
  kernel_rfl

theorem schnorr_statement_crosses (x : Nat) (valid : x < 23) :
    ∀ input, input ∈ schnorrStatementOf x →
      Ty.Crosses deployModel.toCarriers input.1 input.2 := by
  intro input inside
  cases List.mem_singleton.mp inside
  exact valid

theorem schnorr_view_typed (commitment : Nat) (valid : commitment < 23) :
    ∀ seen, seen ∈ schnorrView commitment → schnorrDerived.Typed deployModel schnorrLines seen := by
  intro seen inside
  rcases List.mem_cons.mp inside with rfl | later
  · exact ⟨by kernel_rfl, valid⟩
  · cases List.mem_singleton.mp later
    have planned : (schnorrDerived.derived.any fun entry =>
        decide (entry.1.site = challengeSite)) = true := by kernel_rfl
    obtain ⟨entry, at_, decided⟩ := List.any_eq_true.mp planned
    exact ⟨entry, at_, of_decide_eq_true decided⟩

/-- **The transcript is defined at the statement `13` and the view of the commitment `9`.** -/
theorem schnorr_transcript_made :
    (schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
      (schnorrView 9)).isSome = true := by
  kernel_rfl

/-- **Two statements have two transcripts**: with the statement `8` in place of `13`, at one
view. -/
theorem schnorr_statements_differ :
    schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13) (schnorrView 9) ≠
      schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 8)
        (schnorrView 9) := by
  intro same
  cases made : schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
      (schnorrView 9) with
  | none =>
      have defined := schnorr_transcript_made
      rw [made] at defined
      cases defined
  | some transcript =>
      have named := Lines.Derived.transcriptOf_injective schnorr_some schnorr_units_lawful
        (schnorr_statement_types 13) (schnorr_statement_types 8)
        (schnorr_statement_crosses 13 (by decide)) (schnorr_statement_crosses 8 (by decide))
        (schnorr_view_typed 9 (by decide)) (schnorr_view_typed 9 (by decide)) made
        (same ▸ made)
      have values : (13 : Nat) = 8 := eq_of_heq (Sigma.mk.inj (List.cons.inj named.1).1).2
      cases values

/-- **And two commitments**: with the commitment `4` in place of `9`, at one statement. -/
theorem schnorr_commitments_differ :
    schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13) (schnorrView 9) ≠
      schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
        (schnorrView 4) := by
  intro same
  cases made : schnorrDerived.transcriptOf deployModel schnorrLines (schnorrStatementOf 13)
      (schnorrView 9) with
  | none =>
      have defined := schnorr_transcript_made
      rw [made] at defined
      cases defined
  | some transcript =>
      have named := Lines.Derived.transcriptOf_injective schnorr_some schnorr_units_lawful
        (schnorr_statement_types 13) (schnorr_statement_types 13)
        (schnorr_statement_crosses 13 (by decide)) (schnorr_statement_crosses 13 (by decide))
        (schnorr_view_typed 9 (by decide)) (schnorr_view_typed 4 (by decide)) made
        (same ▸ made)
      have first := (List.cons.inj named.2).1
      injection first with _ _ value
      cases value

/-! ## The verifier asks with the transcript of its view -/

/-- The statement that the verifier of the record has at the fixture's inputs. -/
noncomputable def schnorrStatement : List ((τ : deployVocab.Ty) × deployModel.Val τ) :=
  statementValues deployModel schnorrLines.verifier schnorrLines.prover schnorrLines.verifier
    (hideAll deployModel schnorrLines.verifier schnorrValues)

/-- **The verifier of the record under its own lines, in the asked world**: what
`Lines.verifies` runs under the transport's reader. -/
noncomputable def schnorrVerifier :=
  underRoles
    (schnorrLines.verifierLines deployModel (.asked idealServiceKey)
      (hideAll deployModel schnorrLines.verifier schnorrValues))
    (roleMeaning deployModel schnorrLines.admitted.program schnorrLines.callee
      schnorrLines.verifier [] (hideAll deployModel schnorrLines.verifier schnorrValues))

/-- **The verifier of the Schnorr record asks each draw with the transcript of what it has
taken**, on every path of replies. -/
theorem schnorr_verifier_asks :
    Process.Follows (fun _ _ => True)
      (schnorrDerived.asksOf deployModel schnorrLines schnorrStatement idealServiceKey
        Lines.tells)
      (Lines.takenAfter deployModel schnorrDerived.flags schnorrLines.prover Lines.tellsVerifier
        Lines.tells)
      (fun q _ => q.2 = false ∧
        (schnorrDerived.transcriptOf deployModel schnorrLines schnorrStatement q.1).isSome =
          true)
      (fun _ _ => True) ([], false) schnorrVerifier :=
  Lines.Derived.verifier_asks schnorr_some idealServiceKey _

/-- The replies along one path of the verifier in the asked world: the commitment `9`, the
service's one unit `3` at a draw, the response `4`. -/
def verifierReplies : (op : ROp deployModel) → Option ((RSig deployModel).Reply op)
  | .get _ _ _ τ =>
      match τ with
      | .nominal .point => some (9 : Nat)
      | .nominal .scalar => some (4 : Nat)
      | _ => none
  | .own (.request _) _ _ _ _ τ =>
      match τ with
      | .seq (.fin 256) (some 1) => some [3]
      | _ => none
  | .own (.coin _) _ _ _ _ _ => none
  | .give .. => some ()
  | .hear .. => none
  | .begin _ => some 0
  | .settle _ => some ()

/-- **On that path the verifier returns, and the view is the commitment and the challenge's
coin with one draw**: the unit `3` is the challenge `3`, and `2^4 = 9 · 13^3`. -/
theorem schnorr_verifier_view :
    (Process.walk verifierReplies
      (Lines.takenAfter deployModel schnorrDerived.flags schnorrLines.prover Lines.tellsVerifier
        Lines.tells)
      schnorrVerifier 64 ([], false)).map (fun out => (out.1, out.2.toBool)) =
        some ((schnorrView 9, false), true) := by
  kernel_rfl

/-- **So the transcript of the statement and that view is defined**, by the theorem on that
path: it is what the line asked the service with at its draw. -/
theorem schnorr_verifier_transcript :
    (schnorrDerived.transcriptOf deployModel schnorrLines schnorrStatement
      (schnorrView 9)).isSome = true := by
  have walked := schnorr_verifier_view
  cases path : Process.walk verifierReplies
      (Lines.takenAfter deployModel schnorrDerived.flags schnorrLines.prover Lines.tellsVerifier
        Lines.tells)
      schnorrVerifier 64 ([], false) with
  | none =>
      rw [path] at walked
      cases walked
  | some out =>
      rw [path] at walked
      obtain ⟨view, returned⟩ := Prod.mk.inj (Option.some.inj walked)
      have done := Process.Follows.walked (fun _ _ _ => trivial) _ 64 ([], false)
        schnorr_verifier_asks out path
      obtain ⟨reached, ended⟩ := out
      cases ended with
      | error why => cases returned
      | ok result =>
          cases view
          exact done.2

end Zkc.Core.Tests.Deployment
