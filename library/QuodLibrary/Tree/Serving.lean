module

public import QuodLibrary.Tree.Wrapper
public import Demonstrandum.Bridge.Provider.VectorLayout
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Kind

/-!
# What the tree's reader serves is served by the theory's trees

The reader of the tree provider (`QuodLibrary.Tree.providerReader`) says which kinds it serves
by a Boolean of a deployment and a kind: the kinds of fixed vectors (`vectorKind?`). The
statement layer asks it of each kind that a deployment gives a provider (`Deployments.serves`,
`CheckedScheme.kindsServed`). Here that Boolean is read as the theory's: every label of a kind
that it serves, admitted by a vocabulary that declares the kind, is a label of the serving of a
kind of vectors (`Demonstrandum.servesItems`, the labels of `Demonstrandum.vectorServing`), and
the depth of its tree is the depth that the code is written at (`depthOf`), the least depth
whose tree holds the length (`depthOf_eq_clog`).

A label of a kind of fixed vectors has no static value, so it is the one label of the kind; its
payload is a sequence of the kind's length of items of the answer type, since the item names no
position; and its kind reads the item at a position.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum
open QuodLibrary.Provider

public section

/-- The depth that the code of the provider is written at is the least depth whose tree holds
the length. -/
theorem depthOf_eq_clog (length : Nat) : depthOf length = Nat.clog 2 length := by
  unfold depthOf
  split
  · rename_i small
    exact (Nat.clog_of_right_le_one small 2).symm
  · have positive : length - 1 ≠ 0 := by omega
    have below := Nat.log2_self_le positive
    have above := Nat.lt_log2_self (n := length - 1)
    apply le_antisymm
    · exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
    · exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by omega)

/-- **A label of a kind of fixed vectors is served by the theory's trees**: where a vocabulary
declares a kind of fixed vectors, every label of the kind that it admits is a label of the
serving of the kind's vectors, and the depth of its tree is the depth of the kind's length. -/
theorem servesItems_of_vectorKind {vocabulary : Vocabulary} {kind : KindDecl} {item : Ty}
    {length : Nat} (declared : vocabulary.kind? kind.key = some kind)
    (vector : vectorKind? kind = some (item, length)) {label : OracleLabel}
    (ofKind : label.kind = kind.key) (admitted : label.admitted vocabulary = true) :
    servesItems vocabulary kind.key label = true ∧
      vectorDepth vocabulary label = depthOf length := by
  obtain ⟨key, statics, payload, index, answer, read, readArgs⟩ := kind
  obtain ⟨labelKind, naturals, types⟩ := label
  dsimp only at ofKind
  subst ofKind
  unfold vectorKind? at vector
  split at vector
  · rename_i size same samePayload
    dsimp only at same samePayload
    subst same samePayload
    split at vector
    · rename_i number
      split at vector
      · rename_i conditions
        cases vector
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at conditions
        obtain ⟨⟨⟨⟨⟨_, closed⟩, _⟩, sameAnswer⟩, sameRead⟩, _⟩ := conditions
        subst sameAnswer sameRead
        have query := admitted
        simp only [OracleLabel.admitted, declared, Option.any_some, admits, Bool.and_eq_true,
          beq_iff_eq] at query
        obtain rfl : naturals = [] := List.eq_nil_of_length_eq_zero query.1.1.2
        obtain rfl : types = [] := List.eq_nil_of_length_eq_zero
          (length_of_admitsTypes _ _ query.1.2)
        have payloadIs : OracleLabel.payload vocabulary ⟨labelKind, [], []⟩ =
            .sequence length fun position =>
              answer.eval [] [] [position.val, length - position.val - 1] := by
          simp only [OracleLabel.payload, declared, typeAt, Statics.ground, OracleLabel.statics,
            Statics.ofTypes, List.map_nil, Ty.eval]
          rw [Size.eval_of_literal? [] [] number]
        have answerIs :
            OracleLabel.answer vocabulary ⟨labelKind, [], []⟩ = answer.eval [] [] [] := by
          simp only [OracleLabel.answer, declared, typeAt, Statics.ground, OracleLabel.statics,
            Statics.ofTypes, List.map_nil]
        refine ⟨?_, ?_⟩
        · simp only [servesItems, OracleLabel.readsItems, admitted, declared, beq_self_eq_true,
            Bool.true_and, Option.any_some, payloadIs, answerIs, everyPosition_eq_true]
          intro position
          rw [beq_iff_eq]
          exact Ty.eval_append_indices 0 [] [] [] [] _ answer closed
        · rw [vectorDepth, payloadIs, depthOf_eq_clog]
          rfl
      · cases vector
    · cases vector
  · cases vector

/-- **What the tree's reader serves is served by the theory's trees**: where the reader serves a
kind that a vocabulary declares, every label of the kind that the vocabulary admits is a label
of the serving of the kind's vectors. -/
theorem providerReader_servesItems {lineWidth lineCapacity width handles openings : Nat}
    {deployment : Deployment} {kind : KindDecl}
    (served : (providerReader lineWidth lineCapacity width handles openings).serves deployment
      kind = true)
    {vocabulary : Vocabulary} (declared : vocabulary.kind? kind.key = some kind)
    {label : OracleLabel} (ofKind : label.kind = kind.key)
    (admitted : label.admitted vocabulary = true) :
    servesItems vocabulary kind.key label = true := by
  simp only [providerReader, Bool.and_eq_true, Option.isSome_iff_exists] at served
  obtain ⟨⟨item, length⟩, vector⟩ := served.2
  exact (servesItems_of_vectorKind declared vector ofKind admitted).1

/-- **The admission of a registry of the tree's reader, read in the theory**: where the
registry's reader of a deployment is the tree's and it serves the kinds that the deployment gives
a provider, as a vocabulary declares them, every label of such a kind that the vocabulary
admits is a label of the serving of the kind's vectors. -/
theorem servesItems_of_serves {deployments : Deployments} {vocabulary : Vocabulary}
    {deployment : Deployment} (served : deployments.serves deployment vocabulary = true)
    {lineWidth lineCapacity width handles openings : Nat}
    (read : deployments.reader? deployment =
      some (providerReader lineWidth lineCapacity width handles openings))
    {choice : ProviderChoice} (chosen : choice ∈ deployment.providers) {label : OracleLabel}
    (ofKind : label.kind = choice.kind) (admitted : label.admitted vocabulary = true) :
    servesItems vocabulary choice.kind label = true := by
  simp only [Deployments.serves, read, Option.any_some, List.all_eq_true] at served
  have each := served choice chosen
  cases found : vocabulary.kind? choice.kind with
  | none => simp [found] at each
  | some kind =>
    rw [found, Option.any_some] at each
    have sameKey : kind.key = choice.kind := by
      simpa using List.find?_some found
    rw [← sameKey] at found ofKind ⊢
    exact providerReader_servesItems each found ofKind admitted

end

end QuodLibrary.Tree
