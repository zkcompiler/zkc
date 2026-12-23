module

import Demonstrandum.Bridge.World.PackageLaw
import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Statement.World
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Kinds

/-!
# A package that holds a kind and serves another, simulated by a notebook

The shelf holds a row of Booleans for each handle of a kind whose static value is the row's length,
and serves marks as a provider does: it makes the handle of a mark itself and holds nothing of it.
Its state is the length of the row last asked, a natural and a Boolean are its own parameters, and
it has no body for the receipt of a row, which it passes on. So each of the four cases of a
package's step is met at one of its operations.

A notebook is a hand-written handler of the same operations: it keeps that length and the list of
the rows, with no value of code and no label. Written as a state and a table (`kept`), it answers
each operation as the shelf does (`answers`), so it simulates the shelf installed (`simulates`), and
a program run under the shelf is the program run under the notebook.

Two controls, one for each premise of the law. The notebook that notes the opposite of each Boolean
sent replies the same handle and leaves the same length, and differs in the table alone, at that one
operation. The notebook that ends with a fault where the program itself exits with a rejection
answers every operation as the shelf does and differs at that end alone. Neither simulates the
shelf.
-/

namespace DemonstrandumTests.Bridge.World.PackageLaw

open Demonstrandum Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Kinds QuodTests.Datum.Check.Provider

/-! ## The shelf -/

/-- What is sent is what is held. In scope are the payload, the state and the package's Boolean. -/
def keepsRow : Body := .mk [.compute (.tuple [.nat, rowType 1]) (.tuple [1, 0])] 0

/-- The answer is the row held, and the state is its length: the static value of the kind, after the
one of the package. In scope are the index, the row held, the state and the package's Boolean. -/
def answersRow : Body := .mk [
  .compute .nat (.natural (.parameter 1)),
  .compute (.tuple [.nat, rowType 1]) (.tuple [0, 2])] 0

/-- The handle of a mark is the one that the state names. In scope are the state and the package's
Boolean. -/
def makesMark : Body := .mk [
  .compute mark.handle (.namedHandle mark.key noStatics 0),
  .compute (.tuple [.nat, mark.handle]) (.tuple [1, 0])] 0

/-- The answer of a mark is the package's Boolean. In scope are the index, the handle, the state and
that Boolean. -/
def answersMark : Body := .mk [.compute (.tuple [.nat, .bool]) (.tuple [2, 3])] 0

/-- The package: it holds a row for each handle of `row` and serves `mark`. The type held is over
the package's natural and then the kind's, so a row is as long as the parameter at 1. -/
def shelf : Package where
  vocabulary := rows
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 1
  parameters := [.bool]
  state := .nat
  uses := ⟨[], []⟩
  operations := [(.ofKind row.key .send, keepsRow), (.ofKind row.key .query, answersRow),
    (.ofKind mark.key .receive, makesMark), (.ofKind mark.key .query, answersMark)]
  holds := [(row.key, rowType 1)]

example : shelf.check = .ok () := by decide +kernel

/-! ## The notebook -/

/-- A notebook: the length of the row last asked, and the rows in order. -/
structure Notebook where
  last : Nat
  rows : List (List Bool)

/-- A row as code has it. -/
def written (row : List Bool) : Val reading.carrier := .sequence (row.map .bool).toArray

/-- The Booleans of a row as code has it. -/
def bits : Val reading.carrier → List Bool
  | .sequence items => items.toList.map fun
    | .bool bit => bit
    | _ => false
  | _ => []

/-- A reply, read at the reply type of the operation, and the notebook after it. -/
def replying (operation : Operation reading) (reply : Val reading.carrier) (book : Notebook) :
    Process reading (El reading.carrier operation.reply × Notebook) :=
  (·, book) <$> orEnd (inScope (decode reading.carrier operation.reply reply))

/-- The notebook as a handler beside a shelf whose Boolean is `mine`, where each Boolean of a row
that is sent is noted as `noted` says, and a run ends as `ended` says. A row that is sent goes to
the end of the list, and its handle is replied. A query of a row is answered with the row at its
name where that row is of the length asked, which becomes the length last asked; it is a rejection
where it is of another length or there is none. The handle of a mark that is received is the one
that the length last asked names, and a query of a mark is answered with `mine`. Every other
operation is passed on. -/
def notebook (mine : Bool) (noted : Bool → Bool) (ended : Ending → Ending) :
    QueryImpl (signature reading) (StateT Notebook (Process reading)) :=
  ⟨fun
    | .inl operation => StateT.mk fun book =>
      let arguments := encodeAll reading.carrier _ operation.arguments
      if sends : operation.declaration.key = .ofKind row.key .send then
        pure (operation.made sends nofun book.rows.length,
          { book with rows := book.rows ++ [(arguments.flatMap bits).map noted] })
      else if operation.declaration.key = .ofKind row.key .query then
        match arguments with
        | [.handle _ sizes _ name, _] =>
          match book.rows[name]? with
          | some found =>
            if [found.length] = sizes then
              replying operation (written found) { book with last := found.length }
            else exit .reject
          | none => exit .reject
        | _ => exit .fault
      else if receives : operation.declaration.key = .ofKind mark.key .receive then
        pure (operation.made receives nofun book.last, book)
      else if operation.declaration.key = .ofKind mark.key .query then
        replying operation (.bool mine) book
      else (·, book) <$> perform operation
    | .inr which => liftM (liftM ((signature reading).query (.inr (ended which))) :
        Process reading Empty)⟩

/-- The entry of a row in the shelf's table: under the label of its length. -/
def entry (found : List Bool) : OracleLabel × Val reading.carrier :=
  (⟨row.key, [found.length], []⟩, written found)

/-- What the shelf keeps where the notebook is `book`: the length last asked as its state, and an
entry for each row as its table. -/
def kept (book : Notebook) : PackageState reading := (.nat book.last, book.rows.map entry)

/-! ## The operations of the shelf -/

/-- An operation of a row has one natural and no type. -/
theorem statics_of_row {operation : Operation reading} {action : KindOperation}
    (key : operation.declaration.key = .ofKind row.key action) :
    ∃ length, operation.naturals = [length] ∧ operation.types = [] := by
  obtain ⟨kind, found, declared⟩ := operation.declared_kind key
  obtain rfl : row = kind :=
    Option.some.inj ((by decide +kernel : rows.kind? row.key = some row).symm.trans found)
  have statics : operation.declaration.statics = ⟨1, []⟩ := by rw [declared]; cases action <;> rfl
  have counts := operation.admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at counts
  have types := length_of_admitsTypes _ _ counts.1.2
  rw [statics] at counts types
  exact ⟨_, List.eq_cons_of_length_one counts.1.1.2, List.eq_nil_of_length_eq_zero types⟩

/-- A value of the type of a row, as code has it, is a list of Booleans of the row's length. -/
theorem written_row {type : GroundTy} {length : Nat} (same : type = .sequence length fun _ => .bool)
    (payload : El reading.carrier type) :
    ∃ found : List Bool, found.length = length ∧
      encode reading.carrier type payload = written found := by
  subst same
  change Fin length → Bool at payload
  refine ⟨List.ofFn payload, List.length_ofFn, ?_⟩
  rw [written, List.map_ofFn, List.toArray_ofFn]
  rfl

/-- What a row that is sent is: a list of Booleans of the length that is its static value. -/
theorem sent_row {operation : Operation reading}
    (sends : operation.declaration.key = .ofKind row.key .send) :
    ∃ found : List Bool, operation.naturals = [found.length] ∧ operation.types = [] ∧
      encodeAll reading.carrier _ operation.arguments = [written found] := by
  obtain ⟨length, naturals, types⟩ := statics_of_row sends
  obtain ⟨-, payload, sent⟩ := operation.send_shape sends
  have type : (operation.label row.key).payload rows = .sequence length fun _ => .bool := by
    rw [Operation.label, naturals, types]
    change GroundTy.sequence ((Size.parameter 0).eval [length] []) (fun _ => .bool) = _
    rw [Size.eval_parameter]
    rfl
  obtain ⟨found, rfl, same⟩ := written_row type payload
  exact ⟨found, naturals, types, by rw [sent, same]⟩

/-- An operation with the key of a declaration that takes no static value is that declaration at
no static value. -/
theorem of_key (target : OperationDecl) (found : rows.operationInScope? target.key = some target)
    (plain : target.statics = ⟨0, []⟩) (operation : Operation reading)
    (key : operation.declaration.key = target.key) :
    ∃ admitted arguments, operation = ⟨target, [], [], admitted, arguments⟩ := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  obtain rfl := declaration_of_key target declaration naturals types admitted found
    (by simpa using key)
  have counts := admitted
  simp only [admits, plain, Bool.and_eq_true, beq_iff_eq] at counts
  obtain rfl := List.eq_nil_of_length_eq_zero counts.1.1.2
  obtain rfl := List.eq_nil_of_length_eq_zero (length_of_admitsTypes _ _ counts.1.2)
  exact ⟨admitted, arguments, rfl⟩

def receivesMark : Operation reading := ⟨mark.operation .receive, [], [], by decide +kernel, ()⟩
def asksMark (name : Nat) : Operation reading :=
  ⟨mark.operation .query, [], [], by decide +kernel, (⟨name⟩, (), ())⟩

/-- The type of the handler of an installed package. -/
abbrev Handler :=
  QueryImpl.Stateful (signature reading) (operations reading) (PackageState reading)

/-- One operation under the shelf at a natural and a Boolean, from what is kept. -/
def shelving (wide : Nat) (mine : Bool) (operation : Operation reading)
    (state : PackageState reading) :
    Process reading (El reading.carrier operation.reply × PackageState reading) :=
  packageTableStep reading ⟨[], [], []⟩ shelf [wide] [.bool mine] operation state

/-- An operation answered by the notebook, with what is kept after it. -/
def answered (mine : Bool) (noted : Bool → Bool) (ended : Ending → Ending)
    (operation : Operation reading) (book : Notebook) :
    Process reading (El reading.carrier operation.reply × PackageState reading) :=
  Prod.map id kept <$> (notebook mine noted ended (.inl operation)).run book

/-! ## The equation of each operation -/

section Steps

variable (wide : Nat) (mine : Bool) (noted : Bool → Bool) (ended : Ending → Ending)

/-- A reply of the notebook with what is kept after it. -/
theorem kept_replying (operation : Operation reading) (reply : Val reading.carrier)
    (book : Notebook) :
    Prod.map id kept <$> replying operation reply book =
      (·, kept book) <$> orEnd (inScope (decode reading.carrier operation.reply reply)) := by
  rw [replying, Functor.map_map]
  rfl

theorem bits_written (found : List Bool) : bits (written found) = found := by
  simp [bits, written, Function.comp_def]

/-- A row sent to the shelf goes to the end of the table under the label of its length, and the
reply is the handle of its place. -/
theorem shelving_send {operation : Operation reading}
    (sends : operation.declaration.key = .ofKind row.key .send) {found : List Bool}
    (naturals : operation.naturals = [found.length]) (types : operation.types = [])
    (sent : encodeAll reading.carrier _ operation.arguments = [written found])
    (state : PackageState reading) :
    shelving wide mine operation state =
      pure (operation.made sends nofun state.2.length, (state.1, state.2 ++ [entry found])) := by
  rw [shelving, packageTableStep_maker (type := rowType 1) (body := keepsRow) sends nofun rfl
    (by rw [sends]; rfl), sent]
  have run : evalBody reading ⟨operation.statics.families, [], []⟩ ([wide] ++ operation.naturals)
      keepsRow [] [written found, state.1, .bool mine] =
        pure (.tuple [state.1, written found]) := by kernel_rfl
  refine (congrArg (· >>= _) run).trans ((pure_bind _ _).trans ?_)
  simp only [entry, Operation.label, naturals, types]

/-- A row sent to the notebook, with what is kept after it. -/
theorem answered_send {operation : Operation reading}
    (sends : operation.declaration.key = .ofKind row.key .send) {found : List Bool}
    (sent : encodeAll reading.carrier _ operation.arguments = [written found]) (book : Notebook) :
    answered mine noted ended operation book =
      pure (operation.made sends nofun book.rows.length,
        (.nat book.last, book.rows.map entry ++ [entry (found.map noted)])) := by
  have step : (notebook mine noted ended (.inl operation)).run book =
      pure (operation.made sends nofun book.rows.length,
        { book with rows := book.rows ++ [found.map noted] }) := by
    simp only [notebook, StateT.run_mk, sends, ↓reduceDIte, sent, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, bits_written]
    rfl
  rw [answered, step, map_pure]
  simp only [Prod.map, kept, List.map_append, List.map_cons, List.map_nil, id]

theorem send_step {operation : Operation reading}
    (sends : operation.declaration.key = .ofKind row.key .send) (book : Notebook) :
    answered mine id ended operation book = shelving wide mine operation (kept book) := by
  obtain ⟨found, naturals, types, sent⟩ := sent_row sends
  rw [answered_send mine id ended sends sent, shelving_send wide mine sends naturals types sent,
    List.map_id]
  simp only [kept, List.length_map]

theorem query_step {operation : Operation reading}
    (asks : operation.declaration.key = .ofKind row.key .query) (book : Notebook) :
    answered mine noted ended operation book = shelving wide mine operation (kept book) := by
  obtain ⟨length, naturals, types⟩ := statics_of_row asks
  obtain ⟨-, name, index, asked⟩ := operation.query_shape asks
  rw [shelving, packageTableStep_query (type := rowType 1) (body := answersRow) asks rfl
    (by rw [asks]; rfl) asked, kept, HeldTable.at?_map]
  have step : answered mine noted ended operation book =
      Prod.map id kept <$> (match book.rows[name]? with
        | some found =>
          if [found.length] = operation.naturals then
            replying operation (written found) { book with last := found.length }
          else exit .reject
        | none => exit .reject) := by
    simp only [answered, notebook, StateT.run_mk, asked, asks, ↓reduceIte]
    rfl
  rw [step]
  cases book.rows[name]? with
  | none => exact map_exit _ _
  | some found =>
    by_cases same : found.length = length
    · subst same
      have label : (entry found).1 = operation.label row.key := by
        rw [Operation.label, naturals, types, entry]
      have run : evalBody reading ⟨operation.statics.families, [], []⟩
          ([wide] ++ [found.length]) answersRow []
          [encode reading.carrier _ index, written found, .nat book.last, .bool mine] =
            pure (.tuple [.nat found.length, written found]) := by kernel_rfl
      simp only [Option.bind_some, label, naturals, ↓reduceIte]
      refine (kept_replying _ _ _).trans (Eq.trans ?_ (congrArg (· >>= _) run.symm))
      exact (pure_bind _ _).symm
    · have label : ¬ (entry found).1 = operation.label row.key := by
        simp [Operation.label, naturals, types, entry, same]
      have unequal : ¬ [found.length] = operation.naturals := by simp [naturals, same]
      simp only [Option.bind_some, label, unequal, ↓reduceIte]
      exact map_exit _ _

theorem mark_step (book : Notebook) :
    answered mine noted ended receivesMark book =
      shelving wide mine receivesMark (kept book) := by
  rw [shelving, packageTableStep_unheld (by rintro _ ⟨⟩; rfl),
    packageStep_body (body := makesMark) rfl]
  have run : evalBody reading ⟨[], [], []⟩ [wide] makesMark [] [.nat book.last, .bool mine] =
      pure (.tuple [.nat book.last, .handle mark.key [] [] book.last]) := by kernel_rfl
  refine Eq.trans ?_ (congrArg (fun process => _ <$> (process >>= _)) run.symm)
  rw [pure_bind]
  rfl

theorem answer_step (name : Nat) (book : Notebook) :
    answered mine noted ended (asksMark name) book =
      shelving wide mine (asksMark name) (kept book) := by
  rw [shelving, packageTableStep_unheld (by rintro _ ⟨⟩; rfl),
    packageStep_body (body := answersMark) rfl]
  have run : evalBody reading ⟨[], [], []⟩ [wide] answersMark []
      [.tuple [], .handle mark.key [] [] name, .nat book.last, .bool mine] =
        pure (.tuple [.nat book.last, .bool mine]) := by kernel_rfl
  refine Eq.trans ?_ (congrArg (fun process => _ <$> (process >>= _)) run.symm)
  rw [pure_bind]
  rfl

/-- **Each operation, answered by the notebook and written as what the shelf keeps, is the shelf's
step from what is kept**: at every operation and however a run ends, but where a row is sent only
if the notebook notes what is sent. -/
theorem answers (operation : Operation reading) (book : Notebook)
    (truly : operation.declaration.key = .ofKind row.key .send → noted = id) :
    answered mine noted ended operation book = shelving wide mine operation (kept book) := by
  by_cases sends : operation.declaration.key = .ofKind row.key .send
  · obtain rfl := truly sends
    exact send_step wide mine ended sends book
  by_cases asks : operation.declaration.key = .ofKind row.key .query
  · exact query_step wide mine noted ended asks book
  by_cases receives : operation.declaration.key = .ofKind mark.key .receive
  · obtain ⟨_, ⟨⟩, rfl⟩ := of_key (mark.operation .receive) rfl rfl operation receives
    exact mark_step wide mine noted ended book
  by_cases asksIt : operation.declaration.key = .ofKind mark.key .query
  · obtain ⟨_, ⟨⟨name⟩, ⟨⟩, ⟨⟩⟩, rfl⟩ := of_key (mark.operation .query) rfl rfl operation asksIt
    exact answer_step wide mine noted ended name book
  have absent : shelf.body? operation.declaration.key = none := by
    simp [Package.body?, shelf, Ne.symm sends, Ne.symm asks, Ne.symm receives, Ne.symm asksIt]
  rw [shelving, packageTableStep_absent absent]
  simp only [answered, notebook, StateT.run_mk, sends, asks, receives, asksIt, ↓reduceDIte,
    ↓reduceIte]
  rfl

end Steps

/-! ## The law -/

/-- The shelf installed at a natural and a Boolean. -/
def Installed (wide : Nat) (mine : Bool) (handler : Handler) : Prop :=
  evalPackage reading ⟨[], [], []⟩ shelf [wide] [.bool mine] = .ok handler

/-- **The notebook simulates the shelf installed**, through what the shelf keeps. -/
theorem simulates {wide : Nat} {mine : Bool} {handler : Handler}
    (installed : Installed wide mine handler) :
    Simulates (underPackage reading handler) (notebook mine id id) kept :=
  .ofInstalled installed (fun _ => rfl) fun operation book =>
    answers wide mine id id operation book fun _ => rfl

-- The shelf is installed at every natural and every Boolean.
example (wide : Nat) (mine : Bool) : ∃ handler, Installed wide mine handler :=
  evalPackage_installed _ (by decide +kernel) rfl rfl

-- So every program run under the shelf, from what is kept of a notebook, is the program run under
-- the notebook, with what is kept of it at the end.
example {wide : Nat} {mine : Bool} {handler : Handler} (installed : Installed wide mine handler)
    {α : Type} (program : Process reading α) (book : Notebook) :
    (simulateQ (underPackage reading handler) program).run (kept book) =
      Prod.map id kept <$> (simulateQ (notebook mine id id) program).run book :=
  ((simulates installed).run program book).symm

/-- The type of a row of a length, and of its handle. -/
def rowOf (length : Nat) : Ty := .sequence .bool (.literal length)
def handleOf (length : Nat) : Ty := .handle row.key [.literal length] []

/-- Code that sends a row of one and a row of two, asks the second, receives a mark and asks it, and
asks the first. It gives the two answers of the rows, the handle of the mark and its answer. -/
def asking : Process reading (Val reading.carrier) :=
  evalBody reading ⟨[], [], []⟩ [] (.mk [
    .compute .bool (.boolean true),
    .compute .bool (.boolean false),
    .compute (rowOf 1) (.sequence [1]),
    .compute (rowOf 2) (.sequence [1, 2]),
    .op (handleOf 1) (.ofKind row.key .send) ⟨[.literal 1], []⟩ [1],
    .op (handleOf 2) (.ofKind row.key .send) ⟨[.literal 2], []⟩ [1],
    .compute (.tuple []) (.tuple []),
    .op (rowOf 2) (.ofKind row.key .query) ⟨[.literal 2], []⟩ [1, 0],
    .op mark.handle (.ofKind mark.key .receive) noStatics [],
    .op .bool (.ofKind mark.key .query) noStatics [0, 2],
    .op (rowOf 1) (.ofKind row.key .query) ⟨[.literal 1], []⟩ [5, 3],
    .compute (.tuple [rowOf 1, rowOf 2, mark.handle, .bool]) (.tuple [0, 3, 2, 1])] 0) [] []

/-- That code under the notebook, from an empty one. The mark's handle is the one that the length of
the row last asked names, which is two there. -/
theorem asking_noted (mine : Bool) :
    (simulateQ (notebook mine id id) asking).run ⟨0, []⟩ =
      pure (.tuple [written [true], written [false, true], .handle mark.key [] [] 2, .bool mine],
        ⟨1, [[true], [false, true]]⟩) := by
  kernel_rfl

-- So under the shelf from the state zero and the empty table it gives these answers, the state one
-- and a table of two entries under two labels, which is read here off the notebook.
example {wide : Nat} {mine : Bool} {handler : Handler} (installed : Installed wide mine handler) :
    (simulateQ (underPackage reading handler) asking).run (.nat 0, []) =
      pure (.tuple [written [true], written [false, true], .handle mark.key [] [] 2, .bool mine],
        (.nat 1, [(⟨row.key, [1], []⟩, written [true]),
          (⟨row.key, [2], []⟩, written [false, true])])) := by
  refine ((simulates installed).run asking ⟨0, []⟩).symm.trans ?_
  rw [asking_noted, map_pure]
  rfl

/-- The first place asked for a row of one, and for a row of two. -/
def asksOne : Operation reading :=
  ⟨row.operation .query, [1], [], by decide +kernel, (⟨0⟩, (), ())⟩
def asksTwo : Operation reading :=
  ⟨row.operation .query, [2], [], by decide +kernel, (⟨0⟩, (), ())⟩

-- A row of one is found where a row of one is asked, and the state is one after it; where a row of
-- two is asked at that place the shelf rejects.
example (wide : Nat) (mine : Bool) :
    (fun result => (encode reading.carrier _ result.1, result.2)) <$>
        shelving wide mine asksOne (.nat 0, [entry [true]]) =
      pure (written [true], (.nat 1, [entry [true]])) :=
  (congrArg (_ <$> ·)
    (query_step wide mine id id (operation := asksOne) rfl ⟨0, [[true]]⟩)).symm.trans
      (by kernel_rfl)
example (wide : Nat) (mine : Bool) :
    shelving wide mine asksTwo (.nat 0, [entry [true]]) = exit .reject :=
  (query_step wide mine id id (operation := asksTwo) rfl ⟨0, [[true]]⟩).symm.trans
    (eq_exit_of_exitAt rfl)

/-! ## The control of the equation of an operation -/

/-- A row of one Boolean, true, is sent. -/
def sendsTrue : Operation reading :=
  ⟨row.operation .send, [1], [], by decide +kernel, (fun _ => true, ())⟩

-- The notebook that notes the opposite answers every other operation as the shelf does.
example (wide : Nat) (mine : Bool) (operation : Operation reading) (book : Notebook)
    (other : operation.declaration.key ≠ .ofKind row.key .send) :
    answered mine not id operation book = shelving wide mine operation (kept book) :=
  answers wide mine not id operation book fun sends => absurd sends other

/-- That row sent to a notebook, with what is kept after it. -/
theorem sendsTrue_noted (mine : Bool) (noted : Bool → Bool) (book : Notebook) :
    answered mine noted id sendsTrue book =
      pure (⟨book.rows.length⟩, (.nat book.last, book.rows.map entry ++ [entry [noted true]])) :=
  answered_send mine noted id rfl (found := [true]) (by kernel_rfl) book

-- The reply and the state are the shelf's: the two differ in the table alone.
example (wide : Nat) (mine : Bool) (book : Notebook) :
    (fun result => (result.1, result.2.1)) <$> answered mine not id sendsTrue book =
      (fun result => (result.1, result.2.1)) <$> shelving wide mine sendsTrue (kept book) := by
  rw [← send_step wide mine id rfl, sendsTrue_noted, sendsTrue_noted, map_pure, map_pure]

/-- The equation fails for that notebook where a true is sent, from every notebook. -/
theorem sendsTrue_differs (wide : Nat) (mine : Bool) (book : Notebook) :
    answered mine not id sendsTrue book ≠ shelving wide mine sendsTrue (kept book) := by
  rw [← send_step wide mine id rfl, sendsTrue_noted, sendsTrue_noted]
  intro same
  have tables := List.append_cancel_left (Prod.mk.inj (Prod.mk.inj
    ((OracleComp.pure_inj _ _).mp same)).2).2
  simp [entry, written] at tables

-- So the notebook that notes the opposite does not simulate the shelf.
example {wide : Nat} {mine : Bool} {handler : Handler} (installed : Installed wide mine handler) :
    ¬ Simulates (underPackage reading handler) (notebook mine not id) kept := fun law =>
  sendsTrue_differs wide mine ⟨0, []⟩
    ((law.step (.inl sendsTrue) ⟨0, []⟩).trans (evalPackage_tableStep installed sendsTrue _))

/-! ## The control of the ends -/

/-- A rejection ends as a fault, and every other end as it is. -/
def faulting : Ending → Ending
  | .reject => .fault
  | which => which

-- The notebook that ends so answers every operation as the shelf does, and passes on every end but
-- a rejection.
example (wide : Nat) (mine : Bool) (operation : Operation reading) (book : Notebook) :
    answered mine id faulting operation book = shelving wide mine operation (kept book) :=
  answers wide mine id faulting operation book fun _ => rfl
example (mine : Bool) (which : Ending) (other : which ≠ .reject) :
    notebook mine id faulting (.inr which) = notebook mine id id (.inr which) := by
  cases which <;> first | rfl | exact absurd rfl other

-- It does not simulate the shelf: where the program itself exits with a rejection, the run under
-- the shelf ends with a rejection and the run under it with a fault. So the premise of the law that
-- speaks of the ends is not met by the operations.
example {handler : Handler} (mine : Bool) :
    ¬ Simulates (underPackage reading handler) (notebook mine id faulting) kept := fun law => by
  have ends := congrArg exitAt (law.step (.inr .reject) ⟨0, []⟩)
  have same : some Ending.fault = some Ending.reject := ends
  cases same

end DemonstrandumTests.Bridge.World.PackageLaw
