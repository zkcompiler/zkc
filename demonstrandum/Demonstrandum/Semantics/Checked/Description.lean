module

public import Quod.Description.Check
public import Demonstrandum.Semantics.Checked.Safe
import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Checked.SafeLaws

/-!
# Effects of projected code

The header bounds each supplied parameter. Use this fact at the actual binding, including
the hearing of a send that the open description cannot name yet. Transfer the bound to
operations of the checked process. These laws allow exits and impose no distribution
on the replies.
-/

namespace Demonstrandum

open Quod.Datum

public section

private def Honors (bs : List InterfaceBound) (bindings : List (List OperationKey)) : Prop :=
  ∀ p bound, bs[p]? = some bound → ∀ key ∈ bindings.getD p [], bound.admits key = true

private theorem honors_of_zip (bs : List InterfaceBound) (bindings : List (List OperationKey))
    (count : bindings.length = bs.length)
    (checked : (bs.zip bindings).all (fun b => b.2.all b.1.admits) = true) :
    Honors bs bindings := by
  induction bs generalizing bindings with
  | nil => intro p b; simp
  | cons b bs ih =>
    cases bindings with
    | nil => simp at count
    | cons row rest =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at checked
      intro p actual found
      cases p with
      | zero =>
        simp at found
        cases found
        exact List.all_eq_true.mp checked.1
      | succ p =>
        exact ih rest (by simpa using count) checked.2 p actual found

/-- The image of any permitted public send is a hearing of a value. -/
private theorem hearing_of_send {k : OperationKey} (valid : InterfaceBound.sent.admits k = true) :
    ∃ other, Core.hearing k = some other ∧ Core.heardOrDrawn other = true := by
  cases k with
  | declared name =>
    change (OperationKey.declared name == Core.send.key) = true at valid
    rw [beq_iff_eq] at valid
    rw [valid]
    exact ⟨_, rfl, rfl⟩
  | ofKind name op =>
    cases op <;> first | exact ⟨_, rfl, rfl⟩ | contradiction

variable {bs : List InterfaceBound} {bindings : List (List OperationKey)} {row : Interface}

private theorem observes_at (fit : Honors bs bindings) (ok : row.observes bs = true)
    (key : OperationKey) (h : key ∈ (row.at bindings).keys) : Core.heardOrDrawn key = true := by
  simp only [Interface.observes, Bool.and_eq_true, List.all_eq_true] at ok
  simp only [Interface.at, List.mem_eraseDups, List.mem_append, List.mem_flatten, List.mem_map] at h
  rcases h with here | ⟨_, ⟨u, member, rfl⟩, used⟩
  · exact ok.1 _ here
  have accepted := ok.2 _ member
  cases u with
  | direct => contradiction
  | hear p =>
    have kind : bs[p]? = some .sent := beq_iff_eq.mp accepted
    obtain ⟨k, held, reply⟩ := List.mem_filterMap.mp used
    obtain ⟨other, heard, good⟩ := hearing_of_send (fit _ _ kind k held)
    rw [heard] at reply
    cases reply
    exact good

private theorem local_at (fit : Honors bs bindings) (ok : row.localOnly bs = true)
    (key : OperationKey) (h : key ∈ (row.at bindings).keys) : Core.isInteraction key = false := by
  simp only [Interface.localOnly, Bool.and_eq_true, List.all_eq_true] at ok
  simp only [Interface.at, List.mem_eraseDups, List.mem_append, List.mem_flatten, List.mem_map] at h
  rcases h with here | ⟨_, ⟨u, member, rfl⟩, used⟩
  · simpa [InterfaceBound.admits] using ok.1 _ here
  have accepted := ok.2 _ member
  cases u with
  | hear => contradiction
  | direct p =>
    simp only [Bool.or_eq_true, beq_iff_eq] at accepted
    rcases accepted with yes | yes
    · have t := fit p .queries yes key used
      cases key with
      | declared => contradiction
      | ofKind _ op => cases op <;> first | rfl | contradiction
    · simpa [InterfaceBound.admits] using fit p .localOnly yes key used

private theorem queries_at (fit : Honors bs bindings) (ok : row.queriesOnly bs = true)
    (key : OperationKey) (h : key ∈ (row.at bindings).keys) :
    InterfaceBound.queries.admits key = true := by
  simp only [Interface.queriesOnly, Bool.and_eq_true, List.all_eq_true] at ok
  simp only [Interface.at, List.mem_eraseDups, List.mem_append, List.mem_flatten, List.mem_map] at h
  rcases h with here | ⟨_, ⟨u, member, rfl⟩, used⟩
  · exact ok.1 _ here
  have accepted := ok.2 _ member
  cases u with
  | hear => contradiction
  | direct p => exact fit _ .queries (beq_iff_eq.mp accepted) key used

private theorem binding_respects_bounds {v : Vocabulary} {mode : Bool} {d : Def} {n : Nat}
    {types : List Ty} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    (ok : (Resolved.mk d n types bindings slots packages).checked v mode = true) :
    Honors d.interfaces bindings := by
  simp only [Resolved.checked, Header.fits, Bool.and_eq_true, beq_iff_eq] at ok
  have checked := ok.1.1.2
  exact honors_of_zip _ _ checked.1.1.1.1.1.2 checked.1.1.1.1.2

private theorem program_signature {source : Description} {rs : List Nat} {d : Def}
    (built : project source rs = .ok d) :
    d.interfaces = source.interfaces ∧ d.signature =
      source.signature.program (RoleSet.of source.signature rs) := by
  unfold project at built
  simp only [bind, Except.bind, pure, Except.pure] at built
  repeat first | split at built | contradiction
  cases built
  exact ⟨rfl, rfl⟩

private theorem decision_signature {source : Description} {d : Def}
    (built : decision source = .ok d) :
    d.interfaces = source.interfaces ∧ d.signature = source.signature.decision := by
  unfold decision at built
  simp only [bind, Except.bind, pure, Except.pure] at built
  repeat first | split at built | contradiction
  cases built
  exact ⟨rfl, rfl⟩

variable {v : Vocabulary} (I : Interpretation v) {mode : Bool} {source : Description}
    {d : Def} {n : Nat} {types : List Ty} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)} {code : Resolved}
    (instanceOf : code = .mk d n types bindings slots packages)
    (checked : code.checked v mode = true)
include instanceOf checked

/-- Every checked instance of the combined verifier in a public-coin description
only hears messages and draws coins. -/
theorem publicVerifier_safe (publicCoin : source.publicCoin = true)
    (built : project source source.signature.verifiers = .ok d)
    (sizes : List Nat) (args : List (Val I.carrier))
    (length : sizes.length = code.signature.naturals)
    (reads : ReadsAll I (groundAll sizes [] [] code.signature.parameters) args) :
    Safe I (fun op => Core.heardOrDrawn op.declaration.key = true)
      (Reads I (code.signature.result.eval sizes [] [])) (meaning I code sizes args) := by
  refine safe_mono I (meaning_safe I _ _ checked sizes args length reads) ?_ (fun _ h => h)
  intro op h
  subst code
  have fit := binding_respects_bounds checked
  have equal := program_signature built
  rw [equal.1] at fit
  simp only [Description.publicCoin, Bool.and_eq_true] at publicCoin
  apply observes_at fit publicCoin.1.2
  simpa only [keyed, Resolved.signature, Signature.atInstance, equal.2,
    DescriptionSignature.program] using h

/-- In the same class the decision can only query oracle messages. -/
theorem publicDecision_safe (publicCoin : source.publicCoin = true)
    (built : decision source = .ok d)
    (sizes : List Nat) (args : List (Val I.carrier))
    (length : sizes.length = code.signature.naturals)
    (reads : ReadsAll I (groundAll sizes [] [] code.signature.parameters) args) :
    Safe I (fun op => InterfaceBound.queries.admits op.declaration.key = true)
      (Reads I (code.signature.result.eval sizes [] [])) (meaning I code sizes args) := by
  refine safe_mono I (meaning_safe I _ _ checked sizes args length reads) ?_ (fun _ h => h)
  intro op h
  subst code
  have fit := binding_respects_bounds checked
  have equal := decision_signature built
  rw [equal.1] at fit
  simp only [Description.publicCoin, Bool.and_eq_true] at publicCoin
  apply queries_at fit publicCoin.2
  simpa only [keyed, Resolved.signature, Signature.atInstance, equal.2,
    DescriptionSignature.decision] using h

/-- Any well-typed description has a decision with no public or private communication,
even when the decision is allowed to use local services. -/
theorem decision_local (typed : source.typed = .ok ())
    (built : decision source = .ok d)
    (sizes : List Nat) (args : List (Val I.carrier))
    (length : sizes.length = code.signature.naturals)
    (reads : ReadsAll I (groundAll sizes [] [] code.signature.parameters) args) :
    Safe I (fun op => Core.isInteraction op.declaration.key = false)
      (Reads I (code.signature.result.eval sizes [] [])) (meaning I code sizes args) := by
  refine safe_mono I (meaning_safe I _ _ checked sizes args length reads) ?_ (fun _ h => h)
  intro op h
  subst code
  have fit := binding_respects_bounds checked
  have equal := decision_signature built
  rw [equal.1] at fit
  obtain ⟨_, _, passed⟩ := ok_of_bind typed
  obtain ⟨⟨⟩, header, _⟩ := ok_of_bind passed
  have bounded : source.signature.decisionInterface.localOnly source.interfaces = true :=
    holds_of_firstRefused _ header
      (source.signature.decisionInterface.localOnly source.interfaces, .role "decision")
      (by simp [Description.headerRules])
  apply local_at fit bounded
  simpa only [keyed, Resolved.signature, Signature.atInstance, equal.2,
    DescriptionSignature.decision] using h

end

end Demonstrandum
