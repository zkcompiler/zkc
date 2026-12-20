module

public import QuodLibrary.Provider.Store
import QuodLibraryTests.Tree.Provider
import Quod.Datum.Check.Code

/-! The store of slots: the replacement and the read, checked and run.

The number of statements of each body does not depend on the bound: the replacement is nine
statements and the read five, at every slot and every bound.

The check: the replacement and the read are checked definitions at a literal bound and at a
bound that is a natural parameter; a fresh value of another type than the slot's, and a sequence
of another length than the bound, are refused.

The instances: at a sequence of three naturals the replacement sets the natural asked and keeps
the others, and past the length gives the sequence as it was; at thirty-two it sets the last.
One checked definition has the law at every length, its bound a natural parameter.

The control: a round that compares the rounds after it with the position asked, in place of the
rounds done, is checked code too, and it sets the mirrored slot, so its run is not what the law
says. -/

namespace QuodLibraryTests.Provider.Store

open Quod.Datum Quod.Datum.Binders Demonstrandum QuodLibrary.Provider

/-! ## The number of statements -/

mutual

/-- The statements of a statement: itself and those of the bodies that it holds. -/
def statementCount : Statement → Nat
  | .compute _ _ | .call _ _ _ _ | .op _ _ _ _ | .exit _ => 1
  | .branch _ _ _ arms => 1 + bodiesCount arms
  | .loop _ _ _ _ _ _ body => 1 + bodyCount body
  | .search _ _ _ _ _ _ body => 1 + bodyCount body
  | .run _ body _ _ _ _ => 1 + bodyCount body
termination_by structural statement => statement

/-- The statements of a body, nested ones included. -/
def bodyCount : Body → Nat
  | .mk statements _ => statementsCount statements
termination_by structural body => body

def statementsCount : List Statement → Nat
  | [] => 0
  | statement :: rest => statementCount statement + statementsCount rest
termination_by structural statements => statements

def bodiesCount : List Body → Nat
  | [] => 0
  | body :: rest => bodyCount body + bodiesCount rest
termination_by structural bodies => bodies

end

/-- **The replacement has nine statements at every slot type and every bound.** -/
theorem replaceBody_count (slot : Ty) (bound : Size) : bodyCount (replaceBody slot bound) = 9 :=
  rfl

/-- The read has five statements at every slot type and every bound. -/
theorem readBody_count (slot : Ty) (bound : Size) : bodyCount (readBody slot bound) = 5 := rfl

/-! ## The check -/

/-- A vocabulary of nothing. -/
def emptyVocabulary : Vocabulary := ⟨[], [], [], []⟩

/-- A vocabulary of one primitive type, a coin type of field elements. -/
def fieldVocabulary : Vocabulary := ⟨[⟨key% "field", true⟩], [], [], []⟩

/-- A slot of a store: none, or a field element. -/
def fieldSlot : Ty := .variant [Core.unit, .primitive key% "field"]

theorem replace_checked_3 :
    passed (replaceDef emptyVocabulary 0 .nat (.literal 3)).check = true := by
  decide +kernel

theorem replace_checked_32 :
    passed (replaceDef fieldVocabulary 0 fieldSlot (.literal 32)).check = true := by
  decide +kernel

/-- One definition for every length: the bound is the definition's natural parameter. -/
theorem replace_checked_parameter :
    passed (replaceDef fieldVocabulary 1 fieldSlot (.parameter 0)).check = true := by
  decide +kernel

theorem read_checked_3 : passed (readDef emptyVocabulary 0 .nat (.literal 3)).check = true := by
  decide +kernel

theorem read_checked_parameter :
    passed (readDef fieldVocabulary 1 fieldSlot (.parameter 0)).check = true := by
  decide +kernel

/-- The one definition for every length, as code in hand, is checked code in the vocabulary of
the provider's test (`QuodLibraryTests.Tree.Provider.joint`), as the provider's tests check code
in hand. -/
theorem replace_resolved_joint :
    (Resolved.mk (replaceDef emptyVocabulary 1 .nat (.parameter 0)) 1 [] [] [] []).checked
      QuodLibraryTests.Tree.Provider.joint = true := by
  decide +kernel

-- Controls of the check: a fresh value of another type than the slot's, and a sequence of
-- another length than the bound, are refused.
example : passed ({ replaceDef emptyVocabulary 0 .nat (.literal 3) with
    signature := ⟨0, [.sequence .nat (.literal 3), .nat, .bool], .sequence .nat (.literal 3),
      ⟨[], []⟩⟩ }).check = false := by decide +kernel
example : passed ({ replaceDef emptyVocabulary 0 .nat (.literal 3) with
    signature := ⟨0, [.sequence .nat (.literal 4), .nat, .nat], .sequence .nat (.literal 3),
      ⟨[], []⟩⟩ }).check = false := by decide +kernel

/-! ## Instances -/

section Instances

variable {v : Vocabulary} (I : Interpretation v) (environment : Environment I)

/-- Three naturals: 10, 20 and 30. -/
def three : El I.carrier (.sequence 3 fun _ => .nat) := fun place => (10 * (place.val + 1) : Nat)

/-- Thirty-two naturals: each its position. -/
def thirtyTwo : El I.carrier (.sequence 32 fun _ => .nat) := fun place => (place.val : Nat)

/-- The law at three slots, at every typed sequence, natural and fresh value. -/
theorem replace_three (sequence : El I.carrier (.sequence 3 fun _ => .nat)) (target : Nat)
    (fresh : Nat) :
    (replaceCode .nat (.literal 3) (encode I.carrier _ sequence) (.nat target)
        (encode I.carrier .nat fresh)).run I environment [] [] =
      pure (.sequence (((List.ofFn (itemAt sequence)).set target fresh).map
        (encode I.carrier .nat)).toArray) :=
  replaceCode_run environment [] .nat (.literal 3) 3 (fun _ => sized_literal _ _ _) [] sequence
    target fresh

/-- The law at thirty-two slots of field elements or none, at the interpreter. -/
theorem replace_thirtyTwo (itemType : GroundTy)
    (sequence : El I.carrier (.sequence 32 fun _ => itemType)) (target : Nat)
    (fresh : El I.carrier itemType) :
    evalBody I environment [] (replaceBody fieldSlot (.literal 32)) []
        [encode I.carrier itemType fresh, .nat target, encode I.carrier _ sequence] =
      pure (.sequence (((List.ofFn (itemAt sequence)).set target fresh).map
        (encode I.carrier itemType)).toArray) :=
  replaceBody_law environment [] fieldSlot (.literal 32) 32 (fun _ => sized_literal _ _ _) []
    sequence target fresh

-- At three slots: the slot 1 replaced by 99.
example : (replaceCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 1)
    (encode I.carrier .nat (99 : Nat))).run I environment [] [] =
      pure (.sequence #[.nat 10, .nat 99, .nat 30]) :=
  (replace_three I environment (three I) 1 99).trans rfl

-- At three slots, past the length: the sequence as it was.
example : (replaceCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 3)
    (encode I.carrier .nat (99 : Nat))).run I environment [] [] =
      pure (.sequence #[.nat 10, .nat 20, .nat 30]) :=
  (replace_three I environment (three I) 3 99).trans rfl

-- At thirty-two slots: the last replaced by 99.
example : (replaceCode .nat (.literal 32) (encode I.carrier _ (thirtyTwo I)) (.nat 31)
    (encode I.carrier .nat (99 : Nat))).run I environment [] [] =
      pure (.sequence ((List.range 31 ++ [99]).map Val.nat).toArray) := by
  rw [replaceCode_run environment [] .nat (.literal 32) 32 (fun _ => sized_literal _ _ _) []
    (thirtyTwo I) 31 (99 : Nat)]
  have listed : (List.ofFn fun place : Fin 32 => (place.val : Nat)).set 31 99 =
      List.range 31 ++ [99] := by decide
  show pure (Val.sequence (((List.ofFn fun place : Fin 32 => (place.val : Nat)).set 31 99).map
    Val.nat).toArray) = _
  rw [listed]

-- The read at three slots: the slot 2, and a rejection past the length.
example :
    (readCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 2)).run I environment [] [] =
      pure (.nat 30) :=
  (readCode_run environment [] .nat (.literal 3) 3 (fun _ _ _ => rfl)
    (fun _ => sized_literal _ _ _) [] (three I) 2).trans rfl
example :
    (readCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 3)).run I environment [] [] =
      exit .reject :=
  (readCode_run environment [] .nat (.literal 3) 3 (fun _ _ _ => rfl)
    (fun _ => sized_literal _ _ _) [] (three I) 3).trans rfl

end Instances

/-! ## One checked definition for every length

The bound of the definition checked once (`replace_checked_parameter`) is its natural
parameter, so its law at every length is the law at the natural `n`. -/

section EveryLength

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)

theorem parameter_sized (count : Nat) (indices : List Nat) :
    sized [count] indices (.parameter 0) = .ok count := by
  simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]

/-- **The law of the one checked definition at every length `n`**: the interpreter at its body,
with the natural `n`, at a typed sequence of `n` slots. -/
theorem replace_everyLength (count : Nat) (itemType : GroundTy) (indices : List Nat)
    (sequence : El I.carrier (.sequence count fun _ => itemType)) (target : Nat)
    (fresh : El I.carrier itemType) :
    evalBody I environment [count] (replaceDef fieldVocabulary 1 fieldSlot (.parameter 0)).body
        indices [encode I.carrier itemType fresh, .nat target, encode I.carrier _ sequence] =
      pure (.sequence (((List.ofFn (itemAt sequence)).set target fresh).map
        (encode I.carrier itemType)).toArray) :=
  replaceBody_law environment [count] fieldSlot (.parameter 0) count
    (parameter_sized count) indices sequence target fresh

end EveryLength

/-! ## A control: a round that compares the rounds after it -/

/-- The round of the replacement with the rounds after it in place of the rounds done: it
writes the slot at the mirrored position. -/
def mirroredRound (slot : Ty) (bound : Size) {V : Type} (position fresh carried old : V) :
    Code V :=
  .compute .nat (.natural (.index 1)) fun round =>
  .compute .bool (.function Core.boundedIs.key ⟨[bound], []⟩ [round, position]) fun here =>
  .branch slot here (.ret old) (.ret fresh) fun chosen =>
  .compute (.tuple [Core.unit, slot]) (.tuple [carried, chosen]) .ret

/-- The replacement with the mirrored round. -/
def mirroredCode (slot : Ty) (bound : Size) {V : Type} (sequence index fresh : V) : Code V :=
  .compute (.variant [Core.unit, .bounded bound])
    (.function Core.boundedOf.key ⟨[bound], []⟩ [index]) fun found =>
  .cases (.sequence slot bound) found [
    fun _ => .ret sequence,
    fun position =>
      .compute Core.unit (.tuple []) fun nothing =>
      .loop (.tuple [Core.unit, .sequence slot bound]) bound Core.unit nothing [sequence] slot
        (fun carried => .item fun old =>
          .code (mirroredRound slot bound position fresh carried old))
        fun looped =>
      .compute (.sequence slot bound) (.project looped 1) .ret] .ret

-- The mirrored code is checked code too: the check does not see which slot is written.
example : passed ({ replaceDef emptyVocabulary 0 .nat (.literal 3) with
    body := (mirroredCode .nat (.literal 3) (V := Nat) 0 1 2).body 3 }).check = true := by
  decide +kernel

section Control

variable {v : Vocabulary} (I : Interpretation v) (environment : Environment I)

theorem mirroredRound_run (position : Fin 3) (fresh old : Val I.carrier) (round after : Nat) :
    (mirroredRound .nat (.literal 3) (.nat position.val) fresh (.tuple []) old).run I environment
        [] [round, after] =
      pure (.tuple [.tuple [], if after = position.val then fresh else old]) := by
  unfold mirroredRound
  simp only [Code.run_compute, Expression.value, orEnd,
    strict_index [] [round, after] 1 after rfl, except_map_ok, pure_bind,
    List.mapM_cons, List.mapM_nil, sized_literal, except_bind_ok, exceptBind_ok, except_pure_ok,
    List.map_nil, Interpretation.apply_boundedIs, Code.run_branch, decide_eq_true_eq,
    Code.run_ret]
  by_cases here : after = position.val <;> simp [here]

/-- At three slots, the mirrored code asked to write the slot 0 writes the slot 2. -/
theorem mirrored_run :
    (mirroredCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 0)
        (encode I.carrier .nat (99 : Nat))).run I environment [] [] =
      pure (.sequence #[.nat 10, .nat 20, .nat 99]) := by
  unfold mirroredCode
  simp only [Code.run_compute, Expression.value, orEnd, List.mapM_cons, List.mapM_nil,
    sized_literal, except_bind_ok, exceptBind_ok, except_pure_ok, List.map_nil,
    Interpretation.apply_boundedOf, pure_bind]
  simp only [show 0 < 3 from by decide, ↓reduceIte]
  rw [Code.run_cases_second]
  simp only [Code.run_compute, Expression.value, orEnd, pure_bind]
  rw [Code.run_loop_over environment [] (fun _ : PUnit => Val.tuple [])
    (encode I.carrier .nat) _ (.literal 3) _ _ _ _ [] 3 (sized_literal _ _ _) (three I)
    (fun round item state => pure (state, if 3 - round - 1 = 0 then (99 : Nat) else item))
    (fun index carried => by
      simp only [Round.run_item, Round.run_code,
        mirroredRound_run I environment ⟨0, by decide⟩, pure_bind]
      by_cases here : 3 - index.val - 1 = 0 <;> simp [here])
    PUnit.unit]
  rfl

/-- **The control**: the mirrored code does not satisfy the law's statement at three slots, the
slot 0 and the fresh value 99. -/
theorem mirrored_fails :
    (mirroredCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 0)
        (encode I.carrier .nat (99 : Nat))).run I environment [] [] ≠
      pure (.sequence ((((List.ofFn (itemAt (three I))).set 0 (99 : Nat)).map
        (encode I.carrier .nat)).toArray)) := by
  rw [mirrored_run]
  intro same
  have values := (OracleComp.pure_inj _ _).mp same
  have : (.sequence #[.nat 10, .nat 20, .nat 99] : Val I.carrier) =
      .sequence #[.nat 99, .nat 20, .nat 30] := values.trans rfl
  simp at this

end Control

end QuodLibraryTests.Provider.Store
