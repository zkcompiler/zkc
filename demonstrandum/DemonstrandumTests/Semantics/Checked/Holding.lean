module

import Demonstrandum.Semantics.Checked.EffectBound
import Demonstrandum.Semantics.Checked.HeldHandles
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.PackageStep
import Demonstrandum.Semantics.Signature
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import QuodTests.Datum.Check.Holding

/-!
# A package that holds a kind, run

The keeper of `QuodTests.Datum.Check.Holding` at an interpretation: the interpreter makes the
handles of its kinds, one name after another over both, and gives a query's body what is held of
the handle that is asked. A name past the end of the table and a name of another kind are answered
with a rejection. The code in hand that holds the keeper is checked code, so its meaning is safe and
within its operations by the laws of checked code, and the keeper is safe at its signature.

The handles of the kinds that the keeper holds stay with it in that code, by the law of held
handles.

Then runs that the check refuses, which show what its rules keep out: a handle of an outer keeper
asked of an inner one is answered with the entry of another handle. And a package that holds nothing
answers by the step of its state, from any table, which it leaves as it was.
-/

namespace DemonstrandumTests.Semantics.Checked.Holding

open Demonstrandum Quod.Datum
open QuodTests.Datum.Check.Provider QuodTests.Datum.Check.Holding

/-- No primitive type. -/
def carrier : Carriers := fun _ => Unit

/-- The next count is one more. -/
def counting : Interpretation vocabulary where
  checked := by decide +kernel
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions :=
    ((.total fun _ ((payload : Bool), _, ()) => payload : FunctionMeaning carrier flagRead),
     (.total fun _ ((count : Nat), ()) => count + 1 : FunctionMeaning carrier countNext), ())

/-- The meaning of code whose packages have no package and no slot of their own. -/
def run (code : Def) (packages : List Package) (values : List (Val carrier)) :
    Process counting (Val carrier) :=
  meaning counting (.mk code 0 [] [] []
    (packages.map fun package => (.mk package 0 [] [] [] [], []))) [] values

/-! ## The run -/

-- A flag is received, false is sent as a flag and a mark is received; each query is answered with
-- what is held of its own handle, and the state counts the two queries of a flag. What is held of
-- the mark is the count at its receive, so its answer says whether that was zero.
example : run asksAll [keeper] [.nat 0] =
    pure (.tuple [.tuple [.bool true, .bool false, .bool true], .nat 2]) := by kernel_rfl
example : run asksAll [keeper] [.nat 3] =
    pure (.tuple [.tuple [.bool true, .bool false, .bool false], .nat 5]) := by kernel_rfl

/-- The handler of the keeper. -/
def keeping : PackageMeaning counting := evalPackage counting ⟨[], [], []⟩ keeper

/-- One operation under the keeper, from a state and a table: what it gives as a value, and the
state and the table after it. -/
def step (operation : Operation counting) (state : PackageState counting) :
    Process counting (Val carrier × PackageState counting) :=
  match keeping [] [] with
  | .ok handler => (fun result => (encode carrier _ result.1, result.2)) <$>
      (handler operation).run state
  | .error which => exit which

/-- The label of a flag, and of a mark. -/
def flags : OracleLabel := ⟨flag.key, [], []⟩
def marks : OracleLabel := ⟨mark.key, [], []⟩

def sendsFalse : Operation counting :=
  ⟨flag.operation .send, [], [], by decide +kernel, (false, ())⟩
def receivesMark : Operation counting :=
  ⟨mark.operation .receive, [], [], by decide +kernel, ()⟩
def asksFlag (name : Nat) : Operation counting :=
  ⟨flag.operation .query, [], [], by decide +kernel, (⟨name⟩, (), ())⟩

-- A handle's name is its place in the table, over all the kinds that are held.
example : step sendsFalse (.nat 4, []) =
    pure (.handle flag.key [] [] 0, (.nat 4, [(flags, .bool false)])) := by kernel_rfl
example : step receivesMark (.nat 4, [(flags, .bool false)]) =
    pure (.handle mark.key [] [] 1, (.nat 4, [(flags, .bool false), (marks, .nat 4)])) := by
  kernel_rfl

-- A query gives what is held at the name, and leaves the table as it was.
example : step (asksFlag 0) (.nat 4, [(flags, .bool false), (marks, .nat 4)]) =
    pure (.bool false, (.nat 5, [(flags, .bool false), (marks, .nat 4)])) := by kernel_rfl
-- At a name of another kind, and at a name that is not in the table, it rejects.
example : step (asksFlag 1) (.nat 4, [(flags, .bool false), (marks, .nat 4)]) = exit .reject :=
  eq_exit_of_exitAt rfl
example : step (asksFlag 2) (.nat 4, [(flags, .bool false), (marks, .nat 4)]) = exit .reject :=
  eq_exit_of_exitAt rfl

/-! ## The laws of checked code -/

-- Code under the keeper, at every value that reads as its count, does not fault, and gives a value
-- that reads at its result type.
example (values : List (Val counting.carrier)) (read : ReadsAll counting [.nat] values) :
    Safe counting (keyed counting asksAllInHand.signature.interface.keys)
      (Reads counting (asksAllInHand.signature.result.eval [] [] []))
      (meaning counting asksAllInHand [] values) := by
  have parameters : asksAllInHand.signature.parameters = [.nat] := by decide +kernel
  exact meaning_safe counting false asksAllInHand (by decide +kernel) [] values rfl
    (by rw [parameters]; exact read)

-- It performs no operation: those of the two kinds are answered by the keeper.
example (values : List (Val carrier)) :
    Effects.Only [] (meaning counting asksAllInHand [] values) :=
  Effects.of_checked counting false asksAllInHand (by decide +kernel) [] values

-- The keeper is safe at its signature.
example : PackageSafe counting [] [] keeper.signature keeping :=
  evalPackage_safe counting keeper false (by decide +kernel) [] ⟨[], [], []⟩ fun _ counted =>
    ⟨by decide +kernel, counted, rfl, (fun _ _ found => nomatch found),
      (fun _ member => nomatch member), (fun _ member => nomatch member), .nil, .nil⟩

-- The handles of flags and marks stay with the keeper. In the environment where the code runs, take
-- the run of its body under the keeper, at the count that it is given: every flag and mark that
-- this body asks for is one that the keeper made, whatever is said of those that it made, and no
-- operation past the keeper is given one.
example (count : Nat) (made : OracleLabel → Nat → Prop) : ∃ own naturals,
    meaning counting asksAllInHand [] [.nat count] =
      eval counting (instanceEnvironment counting own [] [] [(keeperInHand, [])]) asksAll
        naturals [.nat count] ∧
    Provenance.Confined [flag.key, mark.key] keeper.signature.provides made
      (Provenance.Known (Provenance.outside [flag.key, mark.key]))
      (evalBody counting (instanceEnvironment counting own [] [] [(keeperInHand, [])])
        naturals (.mk askAll 0) [] [.nat count]) := by
  have parameters : asksAllInHand.signature.parameters = [.nat] := by decide +kernel
  obtain ⟨own, naturals, meant, apart⟩ := Provenance.code_holdsApart (I := counting) false
    (show asksAllInHand.checked vocabulary false = true by decide +kernel) [] [.nat count] rfl
    (by change ReadsAll counting (groundAll [] [] [] asksAllInHand.signature.parameters) _
        rw [parameters]; rfl)
  refine ⟨own, naturals, meant, ?_⟩
  have checked : (asksAll.place false).checkStatement ⟨[], []⟩ 0 [.nat]
      (.run (.tuple [.tuple [.bool, .bool, .bool], .nat]) (.mk askAll 0) 0 [] [] 0) = .ok () := by
    decide +kernel
  have typed : ReadsAll counting (groundAll naturals
      (instanceEnvironment counting own [] [] [(keeperInHand, [])]).families [] [.nat])
      [.nat count] := rfl
  exact (apart ⟨[], []⟩ [] [.nat] [.nat count] _ (.mk askAll 0) 0 [] [] 0 keeper.signature rfl
    checked typed).2.1 made

/-! ## A handle where a kind is not held, and a held type with statics -/

/-- Under the package that holds flags and serves marks: false is sent as a flag, a mark is
received, and each is asked. -/
def asksBoth : Def := under [mixed] [] (.tuple [.bool, .bool]) [
  .compute .bool (.boolean false),
  .op flagHandle flagSend noStatics [0],
  .op markHandle markReceive noStatics [],
  .compute (.tuple []) (.tuple []),
  .op .bool flagQuery noStatics [2, 0],
  .op .bool markQuery noStatics [2, 1],
  .compute (.tuple [.bool, .bool]) (.tuple [1, 0])]

-- The flag is answered with what is held of it, and counted. The mark is made by the package's own
-- body, which names it by the count, and the body of its query has the handle and gives its name as
-- the state.
example : asksBoth.check = .ok () := by decide +kernel
example : [0, 3].map (fun count => run asksBoth [mixed] [.nat count]) =
    [pure (.tuple [.tuple [.bool false, .bool true], .nat 0]),
      pure (.tuple [.tuple [.bool false, .bool true], .nat 3])] := by kernel_rfl

/-- The type of a row of Booleans, of the length that is the parameter at a position. -/
def rowType (position : Nat) : Ty := .sequence .bool (.parameter position)

/-- A kind with a natural of its own, whose payload is a row of that length. -/
def row : KindDecl :=
  ⟨key% "row", ⟨1, []⟩, rowType 0, .tuple [], rowType 0, key% "row.read", ⟨[.parameter 0], []⟩⟩

def rowRead : FunctionDecl :=
  ⟨key% "row.read", ⟨1, []⟩, [rowType 0, .tuple []], rowType 0, false, false⟩

def rows : Vocabulary := ⟨[], [rowRead], [], [row]⟩

/-- A row is read as it is. -/
def reading : Interpretation rows where
  checked := by decide +kernel
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions := ((.total fun _ (payload, _, ()) => payload : FunctionMeaning carrier rowRead), ())

/-- A package with a natural, the bound of its state, that holds a row for each handle. The type
held is over the package's natural and then the kind's, so the row is as long as the parameter at a
position of the two. -/
def keepsRows (position : Nat) : Package where
  vocabulary := rows
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 1
  parameters := []
  state := .bounded (.parameter 0)
  uses := ⟨[], []⟩
  operations := [
    (.ofKind row.key .send, .mk [.compute (.tuple [.bounded (.parameter 0), rowType 1])
      (.tuple [1, 0])] 0),
    (.ofKind row.key .query, .mk [.compute (.tuple [.bounded (.parameter 0), rowType 1])
      (.tuple [2, 1])] 0)]
  holds := [(row.key, rowType position)]

example : (keepsRows 1).check = .ok () := by decide +kernel
example : (keepsRows 0).check ≠ .ok () := by decide +kernel

/-- The type of a row of a length, and of its handle. -/
def rowOf (length : Nat) : Ty := .sequence .bool (.literal length)
def handleOf (length : Nat) : Ty := .handle row.key [.literal length] []

/-- A row of one and a row of two are sent under the package at five, and each is asked. -/
def asksRows : Def where
  vocabulary := rows
  families := []
  interfaces := []
  slots := []
  packages := [(keepsRows 1).signature]
  signature := ⟨0, [.bounded (.literal 5)],
    .tuple [.tuple [rowOf 1, rowOf 2], .bounded (.literal 5)], ⟨[], []⟩⟩
  body := .mk [.run (.tuple [.tuple [rowOf 1, rowOf 2], .bounded (.literal 5)]) (.mk [
    .compute .bool (.boolean true),
    .compute (rowOf 1) (.sequence [0]),
    .compute (rowOf 2) (.sequence [1, 1]),
    .op (handleOf 1) (.ofKind row.key .send) ⟨[.literal 1], []⟩ [1],
    .op (handleOf 2) (.ofKind row.key .send) ⟨[.literal 2], []⟩ [1],
    .compute (.tuple []) (.tuple []),
    .op (rowOf 1) (.ofKind row.key .query) ⟨[.literal 1], []⟩ [2, 0],
    .op (rowOf 2) (.ofKind row.key .query) ⟨[.literal 2], []⟩ [2, 1],
    .compute (.tuple [rowOf 1, rowOf 2]) (.tuple [1, 0])] 0) 0 [.literal 5] [] 0] 0

example : asksRows.check = .ok () := by decide +kernel
example : meaning reading (.mk asksRows 0 [] [] [] [(.mk (keepsRows 1) 0 [] [] [] [], [])]) []
      [.nat 3] =
    pure (.tuple [.tuple [.sequence #[.bool true], .sequence #[.bool true, .bool true]], .nat 3]) :=
        by
  kernel_rfl

/-! ## What the rules of a body keep out -/

-- Under two keepers, one inside the other, the handle of the outer one is asked inside: what was
-- received as true is answered with the false that was sent inside. The check refuses this code
-- (`QuodTests.Datum.Check.Holding`).
example : run (nested keeper keeper 3) [keeper, keeper] [.nat 0] =
    pure (.tuple [.bool false, .nat 0]) := by kernel_rfl

-- So is a flag that the outer keeper makes while the inner body runs: the sender inside answers
-- with the false that was sent there. The check refuses this code too, and passes the code that
-- asks the flag that the sender made.
example : run foreign [keeper, sender] [.nat 0] = pure (.tuple [.bool false, .nat 0]) := by
  kernel_rfl
example : run own [keeper, sender] [.nat 0] = pure (.tuple [.bool false, .nat 0]) := by kernel_rfl

-- A handle made by a package that serves the kind and does not hold it, inside a body under the
-- keeper: at the name of the mark and past the end the keeper rejects, and at the name of the
-- keeper's own flag it answers with that flag. The check refuses this code too.
example : [0, 1, 2].map (fun count => (run (stray count) [keeper, namer] [.nat 0])) =
    [exit .reject, pure (.tuple [.bool true, .nat 1]), exit .reject] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨eq_exit_of_exitAt rfl, by kernel_rfl, eq_exit_of_exitAt rfl⟩

/-! ## A package that holds nothing -/

-- The provider answers every operation, from every state and every table, by the step of its state,
-- and leaves the table as it was.
example (handler : PackageHandler counting)
    (installed : evalPackage counting ⟨[], [], []⟩ counter [] [] = .ok handler)
    (operation : Operation counting) (state : Val carrier) (table : HeldTable counting) :
    (handler operation).run (state, table) =
      (fun result => (result.1, (result.2, table))) <$>
        packageStep counting ⟨[], [], []⟩ counter [] [] operation state :=
  evalPackage_none installed rfl operation (state, table)

end DemonstrandumTests.Semantics.Checked.Holding
