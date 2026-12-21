module

public import QuodLibrary.Provider.Store
import QuodLibraryTests.Tree.Provider
import Quod.Datum.Check.Code
import Demonstrandum.Semantics.Sequences
import Demonstrandum.Semantics.Plain

/-! The store of slots: the put and the read, checked and run.

The number of statements of each does not depend on the bound: the put is eight statements and
the read five, at every slot and every bound; and so the receipt's body is eighteen statements
and that of the answers twenty-two, at every bound of handles and of openings.

The check: the put and the read, each as the body of a definition, are checked at a literal
bound and at a bound that is a natural parameter; a fresh value of another type than the
slot's, and a sequence of another length than the bound, are refused.

The instances: at a sequence of three naturals the put sets the natural asked, keeps the others
and gives the natural after it, and past the length rejects; at thirty-two it sets the last.
One checked definition has the law at every length, its bound a natural parameter.

The control: a put that adds zero to the natural asked, where the store's adds one, is checked
code too, and it gives the natural asked, so its run is not what the law says. -/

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

/-- **The put has eight statements at every slot type and every bound.** -/
theorem putBody_count (slot : Ty) (bound : Size) : bodyCount (putBody slot bound) = 8 := rfl

/-- The read has five statements at every slot type and every bound. -/
theorem readBody_count (slot : Ty) (bound : Size) : bodyCount (readBody slot bound) = 5 := rfl

/-- **The receipt's body has eighteen statements at every bound of handles**, at every
commitment and kind. -/
theorem receiveBody_count (com opening : Ty) (handles openings : Nat) (kind : KindDecl) :
    bodyCount (receiveBody com opening handles openings kind) = 18 := by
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
  (putCode_run environment [] .nat (.literal 3) 3 (fun _ _ _ => rfl) (fun _ => sized_literal _ _ _)
    [] (three I) 1 (99 : Nat) .ret).trans rfl

-- At three slots, past the length: a rejection.
example : (putCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 3)
    (encode I.carrier .nat (99 : Nat)) .ret).run I environment [] [] = exit .reject :=
  (putCode_run environment [] .nat (.literal 3) 3 (fun _ _ _ => rfl) (fun _ => sized_literal _ _ _)
    [] (three I) 3 (99 : Nat) .ret).trans rfl

-- At thirty-two slots: the last replaced by 99, and the natural after it, the length.
example : (putCode .nat (.literal 32) (encode I.carrier _ (thirtyTwo I)) (.nat 31)
    (encode I.carrier .nat (99 : Nat)) .ret).run I environment [] [] =
      pure (.tuple [.nat 32, encode I.carrier (.sequence 32 fun _ => .nat)
        (fun position => if position.val = 31 then (99 : Nat) else (position.val : Nat))]) :=
  (putCode_run environment [] .nat (.literal 32) 32 (fun _ _ _ => rfl)
    (fun _ => sized_literal _ _ _) [] (thirtyTwo I) 31 (99 : Nat) .ret).trans (by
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
  unfold putCode
  repeat (first | intro _ | exact rfl | exact rejected_related _ _ | constructor)

/-- The ground type of a slot of field elements: none, or a field element. -/
def fieldGround : GroundTy := .variant [.tuple [], .primitive key% "field"]

/-- **The law of the one checked definition at every length `n`**: the interpreter at its body,
with the natural `n`, at a typed sequence of `n` slots and a natural below `n`. -/
theorem put_everyLength (count : Nat) (indices : List Nat)
    (sequence : El I.carrier (.sequence count fun _ => fieldGround)) (target : Fin count)
    (fresh : El I.carrier fieldGround) :
    evalBody I environment [count] (putDef fieldVocabulary 1 fieldSlot (.parameter 0)).body
        indices [encode I.carrier fieldGround fresh, .nat target.val, encode I.carrier _ sequence] =
      pure (.tuple [.nat (target.val + 1), encode I.carrier (.sequence count fun _ => fieldGround)
        (fun position => if position.val = target.val then fresh
          else itemAt sequence position)]) :=
  (Code.adequate_body I environment [count] (putCode_related fieldSlot (.parameter 0) _ _ _)
    indices).trans ((putCode_run environment [count] fieldSlot (.parameter 0) count
      (fun _ _ _ => rfl) (parameter_sized count) indices sequence target.val fresh .ret).trans (by
        simp only [target.isLt, ↓reduceIte, Code.run_ret]))

end EveryLength

/-! ## A control: a put that gives the natural asked -/

/-- The put that adds zero: it gives the natural asked and not the one after it. -/
def stillCode (slot : Ty) (bound : Size) {V : Type} (sequence index fresh : V) : Code V :=
  .compute (.variant [Core.unit, .bounded bound])
    (.function Core.boundedOf.key ⟨[bound], []⟩ [index]) fun found =>
  .cases (.bounded bound) found [fun _ => rejected (.bounded bound), .ret] fun position =>
  .compute (.sequence slot bound)
    (.function Core.sequenceUpdate.key ⟨[bound], [slot]⟩ [sequence, position, fresh])
    fun updated =>
  .compute .nat (.natural (.literal 0)) fun nought =>
  .compute .nat (.function Core.natAdd.key ⟨[], []⟩ [index, nought]) fun next =>
  .compute (.tuple [.nat, .sequence slot bound]) (.tuple [next, updated]) .ret

-- The put that adds zero is checked code too: the check does not see which natural it gives.
example : passed ({ putDef emptyVocabulary 0 .nat (.literal 3) with
    body := (stillCode .nat (.literal 3) (V := Nat) 0 1 2).body 3 }).check = true := by
  decide +kernel

section Control

variable {v : Vocabulary} (I : Interpretation v) (environment : Environment I)

/-- At three slots, the put that adds zero, asked to write the slot 0, gives the natural 0. -/
theorem still_run :
    (stillCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 0)
        (encode I.carrier .nat (99 : Nat))).run I environment [] [] =
      pure (.tuple [.nat 0, .sequence #[.nat 99, .nat 20, .nat 30]]) := by
  unfold stillCode
  simp only [Code.run_compute, Expression.value, orEnd, List.mapM_cons, List.mapM_nil,
    sized_literal, except_bind_ok, exceptBind_ok, except_pure_ok, List.map_nil,
    Interpretation.apply_boundedOf, pure_bind]
  simp only [show 0 < 3 from by decide, ↓reduceIte]
  rw [Code.run_cases_second]
  simp only [Code.run_ret, pure_bind, Code.run_compute, Expression.value, List.mapM_cons,
    List.mapM_nil, sized_literal, except_pure_ok, except_bind_ok, exceptBind_ok, List.map_cons,
    List.map_nil]
  rw [show Ty.family [] environment.families [] .nat = fun _ => .nat from rfl,
    apply_sequenceUpdate_typed I .nat 3 (three I) ⟨0, by decide⟩ (99 : Nat)]
  simp only [orEnd, pure_bind, strict_literal, except_map_ok, Interpretation.apply_natAdd]
  rfl

/-- **The control**: the put that adds zero does not satisfy the law's statement at three
slots, the slot 0 and the fresh value 99. -/
theorem still_fails :
    (stillCode .nat (.literal 3) (encode I.carrier _ (three I)) (.nat 0)
        (encode I.carrier .nat (99 : Nat))).run I environment [] [] ≠
      pure (.tuple [.nat 1, encode I.carrier (.sequence 3 fun _ => .nat)
        (fun position => if position.val = 0 then (99 : Nat) else itemAt (three I) position)]) := by
  rw [still_run]
  intro same
  have values := (OracleComp.pure_inj _ _).mp same
  have : (.tuple [.nat 0, .sequence #[.nat 99, .nat 20, .nat 30]] : Val I.carrier) =
      .tuple [.nat 1, .sequence #[.nat 99, .nat 20, .nat 30]] := values.trans rfl
  simp at this

end Control

end QuodLibraryTests.Provider.Store
