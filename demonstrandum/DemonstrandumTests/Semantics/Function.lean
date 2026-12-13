module

import Demonstrandum.Bridge.Store
import Demonstrandum.Semantics.Checked.Congruence
import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Types.Size
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import Quod.Datum.Check.Code

/-!
# Passing a type through a loop, a call and a query

At round i the payload is a number below i + 1. Writing i as an index in the loop or
passing it to a helper as a natural gives different closures. At the declared arity
they give the same type. Even a reader which inspects its type argument must agree.
-/

namespace DemonstrandumTests.Semantics.Function

open Quod.Datum Demonstrandum

def kind : KindDecl :=
  ⟨key% "cell", ⟨0, [.data]⟩, .parameter 0 [], .bool, .bool, key% "cell.read", ⟨[], [.parameter 0 []]⟩⟩

def reader : FunctionDecl :=
  ⟨kind.read, kind.statics.signature, [kind.payload, kind.index], kind.answer, false, false⟩

def vocabulary : Vocabulary := ⟨[], [reader], [], [kind]⟩

def inspect : FunctionMeaning (fun _ => Unit) reader :=
  .total fun inputs _ => decide (inputs.family ⟨0, by decide⟩ [] rfl = .bounded 2)

def model : Interpretation vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ⟨inspect, ()⟩
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

def cell (i : Size) : Ty := .bounded (i.add (.literal 1))

def computeAt (i : Size) : Statement :=
  .compute .bool (.function reader.key ⟨[], [cell i]⟩ [1, 0])

def helper : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [cell (.parameter 0), .bool], .bool, ⟨[], []⟩⟩
  body := .mk [computeAt (.parameter 0)] 0

def round (useCall : Bool) : Body :=
  .mk [if useCall then .call .bool 0 [.index 0] [1, 0] else computeAt (.index 0),
       .compute (.tuple []) (.tuple []),
       .compute (.tuple [.bool, .tuple []]) (.tuple [1, 0])] 0

def loop (useCall : Bool) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [helper.signature]
  packages := []
  signature := ⟨1, [.sequence (cell (.index 0)) (.parameter 0), .bool], .bool, ⟨[], []⟩⟩
  body := .mk [
    .loop (.tuple [.bool, .sequence (.tuple []) (.parameter 0)]) (.parameter 0)
       .bool 0 [1] (.tuple []) (round useCall),
    .compute .bool (.project 0 0)] 0

def program (useCall : Bool) : Resolved :=
  .mk (loop useCall) 0 [] [] [(.mk helper 0 [] [] [] [], [])] []

theorem accepted (useCall : Bool) :
    (program useCall).checked vocabulary = true ∧ (program useCall).linked vocabulary = true := by
  cases useCall <;> decide +kernel

def inRound (i after : Nat) (sizes : List Nat := []) : Statics :=
  ⟨[], [Ty.family sizes [] [i, after] (cell (.index 0))]⟩

def inside (i : Nat) : Statics :=
  ⟨[], [Ty.family [i] [] [] (cell (.parameter 0))]⟩

def label (i : Nat) : OracleLabel := ⟨kind.key, [], [.bounded (i + 1)]⟩

-- The two closures actually disagree outside the declared arity.
example : ((inRound 0 0).families[0]'(by decide)) [1] = .bounded 2 := rfl
example : ((inside 0).families[0]'(by decide)) [1] = .bounded 1 := rfl

private theorem inRound_agrees (i after : Nat) (sizes : List Nat) :
    Statics.Agree reader.statics (inRound i after sizes) (label i).statics := by
  simpa [reader, inRound, label, cell, OracleLabel.statics, Ty.eval, Size.eval_add, Size.eval_index,
    Size.eval_literal, List.getD] using
      (Statics.agree_kind kind
        sizes [] [i, after] [cell (.index 0)] [])

private theorem inside_agrees (i : Nat) :
    Statics.Agree reader.statics (inside i) (label i).statics := by
  simpa [reader, inside, label, cell, OracleLabel.statics, Ty.eval, Size.eval_add, Size.eval_parameter,
    Size.eval_literal, List.getD] using
      (Statics.agree_kind kind
        [i] [] [] [cell (.parameter 0)] [])

/-- The two calls agree at every interpretation and on all arguments, including malformed
ones. -/
theorem apply_inside (I : Interpretation vocabulary) (i after : Nat) (sizes : List Nat)
    (arguments : List (Val I.carrier)) :
    I.apply reader.key (inRound i after sizes) arguments =
      I.apply reader.key (inside i) arguments := by
  rw [I.apply_congr (declaration := reader) rfl rfl rfl (inRound_agrees i after sizes),
    I.apply_congr (declaration := reader) rfl rfl rfl (inside_agrees i)]

example (I : Interpretation vocabulary) (b : Bool) :
    I.apply reader.key (inRound 0 0) [.nat 0, .bool b] =
      .ok (.bool (I.read (label 0) (0 : Fin 1) ⟨b, rfl⟩)) := by
  rw [I.apply_congr (declaration := reader) rfl rfl rfl (inRound_agrees 0 0 [])]
  exact I.apply_written_reader [] [] [0, 0] kind.key [] [cell (.index 0)] kind rfl (0 : Fin 1) ⟨b, rfl⟩

/-! ## Reading a cell through the actual handler -/

abbrev Request (I : Interpretation vocabulary) :=
  { op : Operation I // within (storeKeys vocabulary) op = true }

def send (I : Interpretation vocabulary) (i : Nat) (x : Fin (i + 1)) : Request I :=
  ⟨⟨kind.operation .send, [], [.bounded (i + 1)], rfl, (x, ())⟩, rfl⟩

def ask (I : Interpretation vocabulary) (i name : Nat) (b : Bool) : Request I :=
  ⟨⟨kind.operation .query, [], [.bounded (i + 1)], rfl, (⟨name⟩, b, ())⟩, rfl⟩

theorem appendCell (I : Interpretation vocabulary) (i : Nat) (x : Fin (i + 1))
    (earlier : List (Sent I)) :
    ∃ answer : El I.carrier (send I i x).val.reply,
      encode I.carrier _ answer = .handle kind.key [] [.bounded (i + 1)] earlier.length ∧
      Execution.step (send I i x).val earlier = some (answer, earlier ++ [⟨label i, x⟩]) :=
  Execution.step_send (op := (send I i x).val) (key := kind.key) rfl earlier x rfl

/-- At any round and even after other messages have been sent, a query through the
returned handle, a call in the loop and a call in the helper give one answer. -/
theorem queryCell (I : Interpretation vocabulary) (i after : Nat) (sizes : List Nat)
    (x : Fin (i + 1)) (b : Bool) (earlier later : List (Sent I)) :
    ∃ answer, Execution.step (ask I i earlier.length b).val (earlier ++ ⟨label i, x⟩ :: later) =
        some (answer, earlier ++ ⟨label i, x⟩ :: later) ∧
      I.apply reader.key (inRound i after sizes) [.nat x.val, .bool b] = .ok (.bool answer) ∧
      I.apply reader.key (inside i) [.nat x.val, .bool b] = .ok (.bool answer) := by
  refine ⟨(I.read (label i) x ⟨b, rfl⟩), ?_, ?_⟩
  · apply Execution.step_read (op := (ask I i earlier.length b).val)
      (request := ⟨label i, earlier.length, b, rfl⟩) rfl (payload := x)
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [apply_inside]
    apply and_self_iff.mpr
    rw [I.apply_congr (declaration := reader) rfl rfl rfl (inside_agrees i)]
    exact I.apply_label (label i) kind rfl x ⟨b, rfl⟩

def environment (I : Interpretation vocabulary) : Environment I :=
  ⟨[], meanings I [] [(.mk helper 0 [] [] [] [], [])], []⟩

theorem inHelper (I : Interpretation vocabulary) (i : Nat) (a b : Val I.carrier) :
    meaning I (.mk helper 0 [] [] [] []) [i] [a, b] =
      orEnd (I.apply reader.key (inside i) [a, b]) := by
  rw [meaning_mk]
  have held : vocabulary.holds vocabulary = true := by decide +kernel
  simp only [helper, eval, held, List.length_cons, List.length_nil, List.drop_zero,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Nat.zero_le,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, evalBody_mk, evalStatements_cons,
    computeAt, evalStatement_compute, evalStatements_nil]
  change (orEnd (I.apply reader.key (inside i) [a, b]) >>= fun result => pure result) = _
  exact bind_pure _

theorem oneStep (I : Interpretation vocabulary) (i after : Nat) (sizes : List Nat)
    (values : List (Val I.carrier)) :
    evalStatement I (environment I) sizes (computeAt (.index 0)) [i, after] values =
    evalStatement I (environment I) sizes (.call .bool 0 [.index 0] [1, 0]) [i, after] values := by
  rw [computeAt, evalStatement_compute, evalStatement_call]
  cases values with
  | nil => rfl
  | cons b more =>
    cases more with
    | nil => rfl
    | cons a rest =>
      have placed : sized sizes [i, after] (.index 0) = .ok i := by
        unfold sized
        rw [Size.eval_index]
        rfl
      have invoked : callMeaning (environment I) sizes [i, after] (b :: a :: rest) 0
          [.index 0] [1, 0] = meaning I (.mk helper 0 [] [] [] []) [i] [a, b] := by
        simp only [callMeaning, environment, meanings_cons, List.getElem?_cons_zero, inScope,
          valuesAt, List.getElem?_cons_succ, List.mapM_cons, List.mapM_nil, placed, bind,
          Except.bind, pure, Except.pure, List.nil_append]
      rw [invoked, inHelper, ← apply_inside I i after sizes]
      rfl

/-- Extracting the reader call into a separate definition preserves the whole process
for every possible interpretation, length, input and pattern of failures. -/
theorem extractingHelper (I : Interpretation vocabulary) :
    meaning I (program false) = meaning I (program true) := by
  funext sizes values
  rw [program, program, meaning_mk, meaning_mk]
  simp only [eval, loop, List.map_nil, List.take_zero, packageMeanings_nil, List.drop_zero,
    Nat.zero_le, ↓reduceIte]
  congr 1
  rw [evalBody_mk, evalBody_mk, evalStatements_cons, evalStatements_cons]
  congr 1
  rw [evalStatement_loop, evalStatement_loop]
  congr 1
  funext done after carried items
  simp only [round, Bool.false_eq_true, ↓reduceIte, evalBody_mk, evalStatements_cons]
  congr 1
  exact oneStep I done after sizes _

-- A change at the declared arity really is observable.
example : model.read (label 0) (0 : Fin 1) ⟨false, rfl⟩ = false := rfl
example : model.read (label 1) (0 : Fin 2) ⟨false, rfl⟩ = true := rfl

example (useCall : Bool) :
    meaning model (program useCall) [1] [.sequence #[.nat 0], .bool false] =
      pure (.bool false) := by
  cases useCall <;> kernel_rfl

example (useCall : Bool) :
    meaning model (program useCall) [2] [.sequence #[.nat 0, .nat 1], .bool false] =
      pure (.bool true) := by
  cases useCall <;> kernel_rfl

/-! ## Replacing the loop under two calls to one sender

The sender itself is shared. The leading length and the effect are per occurrence.
The caller knows only the two families, whose values come from its own two naturals. -/

def sender : Def :=
  { loop false with
    slots := [(loop false).signature]
    signature := { (loop false).signature with interface := [Core.send.key] }
    body := .mk [.call .bool 0 [.parameter 0] [1, 0],
      .op (.tuple []) Core.send.key ⟨[], [.bool]⟩ [0]] 1 }

def sending (useCall : Bool) : Resolved :=
  .mk sender 0 [] [] [(program useCall, [])] []

def consumer : Def where
  vocabulary := vocabulary
  families := [⟨0, .data⟩, ⟨0, .data⟩]
  interfaces := []
  slots := [⟨0, [.parameter 0 [], .bool], .bool, [Core.send.key]⟩,
    ⟨0, [.parameter 1 [], .bool], .bool, [Core.send.key]⟩]
  packages := []
  signature := ⟨0, [.parameter 0 [], .parameter 1 [], .bool], .bool, [Core.send.key]⟩
  body := .mk [.call .bool 0 [] [2, 0], .call .bool 1 [] [2, 0]] 0

def rows : List Ty :=
  [.sequence (cell (.index 0)) (.parameter 0), .sequence (cell (.index 0)) (.parameter 1)]

def twice (useCall : Bool) : Resolved :=
  .mk consumer 2 rows [] [(sending useCall, [.parameter 0]), (sending useCall, [.parameter 1])] []

theorem checkedTwice (useCall : Bool) : (twice useCall).checked vocabulary = true := by
  cases useCall <;> decide +kernel

-- Swapping the leading arguments alone breaks the correspondence to the two families.
example : (Resolved.mk consumer 2 rows []
    [(sending true, [.parameter 1]), (sending true, [.parameter 0])] []).checked vocabulary =
    false := by decide +kernel

theorem replacingLoop (I : Interpretation vocabulary) :
    meaning I (sending false) = meaning I (sending true) := by
  apply meaning_congr I (statement := false) (by decide +kernel)
  intro ns _
  exact .of_fillings rfl (.cons ⟨extractingHelper I, rfl⟩ .nil) .nil

theorem replacingSender (I : Interpretation vocabulary) :
    meaning I (twice false) = meaning I (twice true) := by
  apply meaning_congr I (statement := false) (by decide +kernel)
  intro ns _
  exact .of_fillings rfl (.cons ⟨replacingLoop I, rfl⟩ (.cons ⟨replacingLoop I, rfl⟩ .nil)) .nil

def announce (value : Bool) : Process model Unit :=
  perform ⟨Core.send, [], [.bool], rfl, (value, ())⟩

example : meaning model (twice true) [1, 2]
    [.sequence #[.nat 0], .sequence #[.nat 0, .nat 1], .bool false] =
    (do
      announce false
      announce true
      pure (.bool true)) := by kernel_rfl

example : meaning model (twice true) [1, 1]
    [.sequence #[.nat 0], .sequence #[.nat 0], .bool false] =
    (do
      announce false
      announce false
      pure (.bool false)) := by kernel_rfl

-- A failure on the second use does not erase the first operation.
example : meaning model (twice true) [1, 1]
    [.sequence #[.nat 0], .sequence #[], .bool false] =
    (do
      announce false
      exit .fault) := by
  apply congrArg (OracleComp.queryBind (spec := signature model)
    (.inl ⟨Core.send, [], [.bool], rfl, (false, ())⟩))
  funext _
  exact eq_exit_of_exitAt (by kernel_rfl)

/-! ## Replacing the loop inside a handler

The package answers a polymorphic send. It runs the supplied loop on its own sequence
and previous state, using the result as its new state. The send is handled locally. -/

def handler : Package where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [(loop false).signature]
  packages := []
  naturals := 1
  parameters := [.sequence (cell (.index 0)) (.parameter 0)]
  state := .bool
  uses := ⟨[], []⟩
  operations := [(Core.send.key, .mk [
    .call .bool 0 [.parameter 0] [2, 1],
    .compute (.tuple []) (.tuple []),
    .compute (.tuple [.bool, .tuple []]) (.tuple [1, 0])] 0)]

def handling (useCall : Bool) : ResolvedPackage :=
  .mk handler 0 [] [] [(program useCall, [])] []

def host : Def :=
  { loop false with
    slots := []
    packages := [handler.signature]
    body := .mk [
      .run (.tuple [.tuple [], .bool]) (.mk [
        .op (.tuple []) Core.send.key ⟨[], [.bool]⟩ [0]] 0) 0 [.parameter 0] [1] 0,
      .compute .bool (.project 0 1)] 0 }

def hosted (useCall : Bool) : Resolved :=
  .mk host 0 [] [] [] [(handling useCall, [])]

theorem checkedHost (useCall : Bool) : (hosted useCall).checked vocabulary = true := by
  cases useCall <;> decide +kernel

theorem replacingHandler (I : Interpretation vocabulary) :
    packageMeaning I (handling false) = packageMeaning I (handling true) := by
  apply packageMeaning_congr I (statement := false) (by decide +kernel)
  intro ns _
  exact .of_fillings rfl (.cons ⟨extractingHelper I, rfl⟩ .nil) .nil

theorem replacingPackage (I : Interpretation vocabulary) :
    meaning I (hosted false) = meaning I (hosted true) := by
  apply meaning_congr I (statement := false) (by decide +kernel)
  intro ns _
  exact .of_fillings rfl .nil (.cons ⟨replacingHandler I, rfl⟩ .nil)

example : meaning model (hosted true) [2] [.sequence #[.nat 0, .nat 1], .bool false] =
    pure (.bool true) := by kernel_rfl

/-! ## The scope hypothesis matters -/

def proxy (xs : List Size) : Def :=
  { helper with
    families := [⟨0, .data⟩]
    signature := ⟨0, [.parameter 0 [], .bool], .bool, ⟨[], []⟩⟩
    body := .mk [.compute .bool (.function reader.key ⟨[], [.parameter 0 xs]⟩ [1, 0])] 0 }

def atLoop (I : Interpretation vocabulary) : Environment I :=
  ⟨(inRound 0 0).families, [], []⟩

def atHelper (I : Interpretation vocabulary) : Environment I :=
  ⟨(inside 0).families, [], []⟩

theorem agreeAtZero (I : Interpretation vocabulary) :
    Environment.Agree (proxy []).families (atLoop I) (atHelper I) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro position arity present xs count
  cases position with
  | succ i => simp [proxy] at present
  | zero =>
    have zero : arity = 0 := by simpa [proxy] using present.symm
    obtain rfl := List.length_eq_zero_iff.mp (count.trans zero)
    rfl

example (I : Interpretation vocabulary) :
    eval I (atLoop I) (proxy []) = eval I (atHelper I) (proxy []) :=
  eval_congr (statement := false) (by decide +kernel) (agreeAtZero I)

-- In the unchecked program the *caller* reads the nullary parameter at an extra
-- argument. The callee itself receives the declared arity in both runs.
example : (proxy [.literal 1]).check = .error (.type "static family") := by decide +kernel
example : eval model (atLoop model) (proxy [.literal 1]) [] [.nat 0, .bool false] =
    pure (.bool true) := by kernel_rfl
example : eval model (atHelper model) (proxy [.literal 1]) [] [.nat 0, .bool false] =
    pure (.bool false) := by kernel_rfl

/-! ## A family with a binder

One family may be observed at several arguments. Agreement at the first index
alone would be too weak to justify replacing it by a constant. -/

def varies : FunctionDecl :=
  ⟨key% "varies", ⟨0, [⟨1, .data⟩]⟩, [], .bool, false, false⟩

def compareCells : FunctionMeaning (fun _ => Unit) varies :=
  .total fun inputs _ =>
    let atIndex := inputs.family ⟨0, by decide⟩
    decide (atIndex [0] rfl ≠ atIndex [1] rfl)

def compareAt (i : Nat) : Def :=
  { helper with
    vocabulary := ⟨[], [varies], [], []⟩
    signature := ⟨0, [], .bool, ⟨[], []⟩⟩
    body := .mk [.compute .bool (.function varies.key ⟨[], [cell (.index i)]⟩ [])] 0 }

example : (compareAt 0).check = .ok () := by decide +kernel
example : (compareAt 1).check = .error (.type "static family") := by decide +kernel
example : compareCells.call (inRound 0 0) [] = .ok (.bool true) := rfl
example : compareCells.call (inside 0) [] = .ok (.bool false) := rfl

/-! ## Shape errors and guarded results -/

def partialReader : FunctionDecl := { reader with guarded := true, result := .variant [] }

def decline : FunctionMeaning (fun _ => Unit) partialReader := .guarded rfl fun _ _ => none

example : decline.call (inRound 0 0) [.nat 0, .bool true] = .error .stop := rfl
example : decline.call (inRound 0 0) [.nat 1, .bool true] = .error .fault := rfl
example : decline.call (.ofTypes [] []) [.nat 0, .bool true] = .error .fault := rfl
example : decline.call (.ofTypes [0] [.bool]) [.bool true, .bool true] = .error .fault := rfl

/-! ## A symbolic length

The obligation to return is a proof. Requiring a decision of `hasValue` before
computing would block reduction on a variable length. -/

def array : FunctionDecl :=
  ⟨key% "freeze", ⟨1, []⟩, [], .sequence .bool (.parameter 0), false, false⟩

def freeze : FunctionMeaning (fun _ => Unit) array := .total fun _ _ _ => false

example (n : Nat) :
    freeze.call (.ofTypes [n] []) [] =
      .ok (encode (fun _ => Unit) ((Statics.ofTypes [n] []).ground array.result)
        (fun _ => false)) := rfl

/-! ## Inhabitation from a parameter -/

def mark : FunctionDecl :=
  ⟨key% "mark", ⟨1, []⟩, [.bounded (.parameter 0)],
    .tuple [.bool, .bounded (.parameter 0)], false, false⟩

def marked : FunctionMeaning (fun _ => Unit) mark := .total fun _ values => (true, values.1, ())

example : (Vocabulary.mk [] [mark] [] []).check = .ok () := by decide +kernel
example : marked.call (.ofTypes [2] []) [.nat 1] = .ok (.tuple [.bool true, .nat 1]) := rfl
example : marked.call (.ofTypes [0] []) [.nat 0] = .error .fault := rfl

end DemonstrandumTests.Semantics.Function
