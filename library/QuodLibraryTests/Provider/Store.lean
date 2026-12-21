module

public import QuodLibrary.Provider.Store
import QuodLibraryTests.Tree.Provider
import Quod.Datum.Check.Code

/-! The store of slots: the put and the read, checked and run.

The number of statements of each does not depend on the bound: the put is eleven statements and
the read five, at every slot and every bound; and so the receipt's body is twenty-one statements
and that of the answers twenty-two, at every bound of handles and of openings.

The check: the put and the read, each as the body of a definition, are checked at a literal
bound and at a bound that is a natural parameter; a fresh value of another type than the
slot's, and a sequence of another length than the bound, are refused.

The instances: at a sequence of three naturals the put sets the natural asked, keeps the others
and gives the natural after it, and past the length rejects; at thirty-two it sets the last.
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

/-- The body of the put that gives its pair: in scope are the fresh value, the natural and the
sequence. -/
def putBody (slot : Ty) (bound : Size) : Body := (putCode slot bound (V := Nat) 0 1 2 .ret).body 3

/-- The body of the read that gives the slot: in scope are the natural and the sequence. -/
def readBody (slot : Ty) (bound : Size) : Body := (readCode slot bound (V := Nat) 0 1 .ret).body 2

/-- **The put has eleven statements at every slot type and every bound.** -/
theorem putBody_count (slot : Ty) (bound : Size) : bodyCount (putBody slot bound) = 11 := rfl

/-- The read has five statements at every slot type and every bound. -/
theorem readBody_count (slot : Ty) (bound : Size) : bodyCount (readBody slot bound) = 5 := rfl

/-- **The receipt's body has twenty-one statements at every bound of handles**, at every
commitment and kind. -/
theorem receiveBody_count (com opening : Ty) (handles openings : Nat) (kind : KindDecl) :
    bodyCount (receiveBody com opening handles openings kind) = 21 := by
  kernel_rfl

/-- **The body of the answers has twenty-two statements at every bound of handles and of
openings**, at every length. -/
theorem queryBody_count (opening item : Ty) (length handles openings : Nat) (state : Ty) :
    bodyCount (queryBody opening item length handles openings state) = 22 := by
  kernel_rfl

/-! ## The check -/

/-- The put as a definition over a vocabulary, with `naturals` natural parameters. -/
def putDef (vocabulary : Vocabulary) (naturals : Nat) (slot : Ty) (bound : Size) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨naturals, [.sequence slot bound, .nat, slot],
    .tuple [.nat, .sequence slot bound], ⟨[], []⟩⟩
  body := putBody slot bound

/-- The read as a definition over a vocabulary, with `naturals` natural parameters. -/
def readDef (vocabulary : Vocabulary) (naturals : Nat) (slot : Ty) (bound : Size) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨naturals, [.sequence slot bound, .nat], slot, ⟨[], []⟩⟩
  body := readBody slot bound

/-- A vocabulary of nothing. -/
def emptyVocabulary : Vocabulary := ⟨[], [], [], []⟩

/-- A vocabulary of one primitive type, a coin type of field elements. -/
def fieldVocabulary : Vocabulary := ⟨[⟨key% "field", true⟩], [], [], []⟩

/-- A slot of a store: none, or a field element. -/
def fieldSlot : Ty := .variant [Core.unit, .primitive key% "field"]

theorem put_checked_3 : passed (putDef emptyVocabulary 0 .nat (.literal 3)).check = true := by
  decide +kernel

theorem put_checked_32 :
    passed (putDef fieldVocabulary 0 fieldSlot (.literal 32)).check = true := by
  decide +kernel

/-- One definition for every length: the bound is the definition's natural parameter. -/
theorem put_checked_parameter :
    passed (putDef fieldVocabulary 1 fieldSlot (.parameter 0)).check = true := by
  decide +kernel

theorem read_checked_3 : passed (readDef emptyVocabulary 0 .nat (.literal 3)).check = true := by
  decide +kernel

theorem read_checked_parameter :
    passed (readDef fieldVocabulary 1 fieldSlot (.parameter 0)).check = true := by
  decide +kernel

/-- The one definition for every length, as code in hand, is checked code in the vocabulary of
the provider's test (`QuodLibraryTests.Tree.Provider.joint`), as the provider's tests check code
in hand. -/
theorem put_resolved_joint :
    (Resolved.mk (putDef emptyVocabulary 1 .nat (.parameter 0)) 1 [] [] [] []).checked
      QuodLibraryTests.Tree.Provider.joint = true := by
  decide +kernel

-- Controls of the check: a fresh value of another type than the slot's, and a sequence of
-- another length than the bound, are refused.
example : passed ({ putDef emptyVocabulary 0 .nat (.literal 3) with
    signature := ⟨0, [.sequence .nat (.literal 3), .nat, .bool],
      .tuple [.nat, .sequence .nat (.literal 3)], ⟨[], []⟩⟩ }).check = false := by decide +kernel
example : passed ({ putDef emptyVocabulary 0 .nat (.literal 3) with
    signature := ⟨0, [.sequence .nat (.literal 4), .nat, .nat],
      .tuple [.nat, .sequence .nat (.literal 3)], ⟨[], []⟩⟩ }).check = false := by decide +kernel

/-! ## Instances -/

section Instances

variable {v : Vocabulary} (I : Interpretation v) (environment : Environment I)

/-- Three naturals: 10, 20 and 30. -/
def three : El I.carrier (.sequence 3 fun _ => .nat) := fun place => (10 * (place.val + 1) : Nat)

/-- Thirty-two naturals: each its position. -/
def thirtyTwo : El I.carrier (.sequence 32 fun _ => .nat) := fun place => (place.val : Nat)

-- At three slots: the slot 1 replaced by 99, and the natural after it.
example : (putCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 1)
    (encode I.carrier .nat (99 : Nat)) .ret).run I environment [] [] =
      pure (.tuple [.nat 2, .sequence #[.nat 10, .nat 99, .nat 30]]) :=
  (putCode_run environment [] .nat (.literal 3) 3 (fun _ => sized_literal _ _ _) [] (three I) 1
    (99 : Nat) .ret).trans rfl

-- At three slots, past the length: a rejection.
example : (putCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 3)
    (encode I.carrier .nat (99 : Nat)) .ret).run I environment [] [] = exit .reject :=
  (putCode_run environment [] .nat (.literal 3) 3 (fun _ => sized_literal _ _ _) [] (three I) 3
    (99 : Nat) .ret).trans rfl

-- At thirty-two slots: the last replaced by 99, and the natural after it, the length.
example : (putCode .nat (.literal 32) (encode I.carrier _ (thirtyTwo I)) (.nat 31)
    (encode I.carrier .nat (99 : Nat)) .ret).run I environment [] [] =
      pure (.tuple [.nat 32, encode I.carrier (.sequence 32 fun _ => .nat)
        (fun position => if position.val = 31 then (99 : Nat) else (position.val : Nat))]) :=
  (putCode_run environment [] .nat (.literal 32) 32 (fun _ => sized_literal _ _ _) []
    (thirtyTwo I) 31 (99 : Nat) .ret).trans (by
      simp only [show (31 : Nat) < 32 by decide, ↓reduceIte, Code.run_ret]
      rfl)

-- The read at three slots: the slot 2, and a rejection past the length.
example :
    (readCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 2) .ret).run I environment
        [] [] = pure (.nat 30) :=
  (readCode_run environment [] .nat (.literal 3) 3 (fun _ _ _ => rfl)
    (fun _ => sized_literal _ _ _) [] (three I) 2 .ret).trans rfl
example :
    (readCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 3) .ret).run I environment
        [] [] = exit .reject :=
  (readCode_run environment [] .nat (.literal 3) 3 (fun _ _ _ => rfl)
    (fun _ => sized_literal _ _ _) [] (three I) 3 .ret).trans rfl

end Instances

/-! ## One checked definition for every length

The bound of the definition checked once (`put_checked_parameter`) is its natural parameter, so
its law at every length is the law at the natural `n`, at the interpreter. -/

section EveryLength

variable {v : Vocabulary} {I : Interpretation v} (environment : Environment I)

theorem parameter_sized (count : Nat) (indices : List Nat) :
    sized [count] indices (.parameter 0) = .ok count := by
  simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]

/-- The two readings of the put that gives its pair are related. -/
theorem putCode_related {α : Type} (slot : Ty) (bound : Size) (sequence index fresh : α) :
    Code.Related [fresh, index, sequence] (putCode slot bound 0 1 2 .ret)
      (putCode slot bound sequence index fresh .ret) := by
  unfold putCode putRound
  repeat (first | intro _ | exact rfl | exact rejected_related _ _ | constructor)

/-- **The law of the one checked definition at every length `n`**: the interpreter at its body,
with the natural `n`, at a typed sequence of `n` slots and a natural below `n`. -/
theorem put_everyLength (count : Nat) (itemType : GroundTy) (indices : List Nat)
    (sequence : El I.carrier (.sequence count fun _ => itemType)) (target : Fin count)
    (fresh : El I.carrier itemType) :
    evalBody I environment [count] (putDef fieldVocabulary 1 fieldSlot (.parameter 0)).body
        indices [encode I.carrier itemType fresh, .nat target.val, encode I.carrier _ sequence] =
      pure (.tuple [.nat (target.val + 1), encode I.carrier (.sequence count fun _ => itemType)
        (fun position => if position.val = target.val then fresh
          else itemAt sequence position)]) :=
  (Code.adequate_body I environment [count] (putCode_related fieldSlot (.parameter 0) _ _ _)
    indices).trans ((putCode_run environment [count] fieldSlot (.parameter 0) count
      (parameter_sized count) indices sequence target.val fresh .ret).trans (by
        simp only [target.isLt, ↓reduceIte, Code.run_ret]))

end EveryLength

/-! ## A control: a round that compares the rounds after it -/

/-- The round of the put with the rounds after it in place of the rounds done: it writes the
slot at the mirrored position. -/
def mirroredRound (slot : Ty) (bound : Size) {V : Type} (position fresh carried old : V) :
    Code V :=
  .compute .nat (.natural (.index 1)) fun round =>
  .compute .bool (.function Core.boundedIs.key ⟨[bound], []⟩ [round, position]) fun here =>
  .branch (.tuple [.nat, slot]) here
    (.compute (.tuple [.nat, slot]) (.tuple [carried, old]) .ret)
    (.compute .nat (.natural (.add (.index 0) (.literal 1))) fun next =>
      .compute (.tuple [.nat, slot]) (.tuple [next, fresh]) .ret)
    .ret

/-- The put with the mirrored round. -/
def mirroredCode (slot : Ty) (bound : Size) {V : Type} (sequence index fresh : V) : Code V :=
  .compute (.variant [Core.unit, .bounded bound])
    (.function Core.boundedOf.key ⟨[bound], []⟩ [index]) fun found =>
  .cases (.tuple [.nat, .sequence slot bound]) found [
    fun _ => rejected (.tuple [.nat, .sequence slot bound]),
    fun position =>
      .loop (.tuple [.nat, .sequence slot bound]) bound .nat index [sequence] slot
        (fun carried => .item fun old =>
          .code (mirroredRound slot bound position fresh carried old)) .ret] .ret

-- The mirrored code is checked code too: the check does not see which slot is written.
example : passed ({ putDef emptyVocabulary 0 .nat (.literal 3) with
    body := (mirroredCode .nat (.literal 3) (V := Nat) 0 1 2).body 3 }).check = true := by
  decide +kernel

section Control

variable {v : Vocabulary} (I : Interpretation v) (environment : Environment I)

theorem mirroredRound_run (position : Fin 3) (fresh old : Val I.carrier)
    (carried round after : Nat) :
    (mirroredRound .nat (.literal 3) (.nat position.val) fresh (.nat carried) old).run I
        environment [] [round, after] =
      pure (.tuple [.nat (if after = position.val then round + 1 else carried),
        if after = position.val then fresh else old]) := by
  have next : strict [] [round, after] (.add (.index 0) (.literal 1)) = .ok (round + 1) := by
    simp [strict, NatExpr.eval?]
  unfold mirroredRound
  simp only [Code.run_compute, Expression.value, orEnd,
    strict_index [] [round, after] 1 after rfl, except_map_ok, pure_bind,
    List.mapM_cons, List.mapM_nil, sized_literal, except_bind_ok, exceptBind_ok, except_pure_ok,
    List.map_nil, Interpretation.apply_boundedIs, Code.run_branch, decide_eq_true_eq,
    Code.run_ret, next]
  by_cases here : after = position.val <;> simp [here]

/-- At three slots, the mirrored code asked to write the slot 0 writes the slot 2. -/
theorem mirrored_run :
    (mirroredCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 0)
        (encode I.carrier .nat (99 : Nat))).run I environment [] [] =
      pure (.tuple [.nat 3, .sequence #[.nat 10, .nat 20, .nat 99]]) := by
  unfold mirroredCode
  simp only [Code.run_compute, Expression.value, orEnd, List.mapM_cons, List.mapM_nil,
    sized_literal, except_bind_ok, exceptBind_ok, except_pure_ok, List.map_nil,
    Interpretation.apply_boundedOf, pure_bind]
  simp only [show 0 < 3 from by decide, ↓reduceIte]
  rw [Code.run_cases_second]
  rw [Code.run_loop_over environment [] (fun carried : Nat => Val.nat carried)
    (encode I.carrier .nat) _ (.literal 3) _ _ _ _ [] 3 (sized_literal _ _ _) (three I)
    (fun round item state => pure (if 3 - round - 1 = 0 then round + 1 else state,
      if 3 - round - 1 = 0 then (99 : Nat) else item))
    (fun index carried => by
      simp only [Round.run_item, Round.run_code,
        mirroredRound_run I environment ⟨0, by decide⟩, pure_bind]
      by_cases here : 3 - index.val - 1 = 0 <;> simp [here])
    0]
  rfl

/-- **The control**: the mirrored code does not satisfy the law's statement at three slots, the
slot 0 and the fresh value 99. -/
theorem mirrored_fails :
    (mirroredCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 0)
        (encode I.carrier .nat (99 : Nat))).run I environment [] [] ≠
      pure (.tuple [.nat 1, encode I.carrier (.sequence 3 fun _ => .nat)
        (fun position => if position.val = 0 then (99 : Nat) else itemAt (three I) position)]) := by
  rw [mirrored_run]
  intro same
  have values := (OracleComp.pure_inj _ _).mp same
  have : (.tuple [.nat 3, .sequence #[.nat 10, .nat 20, .nat 99]] : Val I.carrier) =
      .tuple [.nat 1, .sequence #[.nat 99, .nat 20, .nat 30]] := values.trans rfl
  simp at this

end Control

end QuodLibraryTests.Provider.Store
