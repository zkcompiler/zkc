module

import Demonstrandum.Bridge.World.PackageLaw
import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Steps
import Demonstrandum.Statement.World
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import QuodTests.Datum.Check.Holding

/-!
# A package that holds two kinds, simulated by a notebook

The keeper of `QuodTests.Datum.Check.Holding` holds a Boolean for each flag and a natural for each
mark, and its state counts the queries of a flag. A notebook is a hand-written handler of the same
operations: it keeps a count and the list of the messages, each a flag or a mark, with no value of
code and no label. Written as a state and a table (`kept`), it answers each operation as the keeper
does (`answers`), so it simulates the keeper installed (`simulates`), and a program run under the
keeper is the program run under the notebook.

The control is the notebook that notes false for a flag that is received, where the keeper holds
true. It replies the same handle and leaves the same count, and differs in the table alone, at that
one operation: the equation holds at every other operation and fails there, and the notebook
does not simulate the keeper.
-/

namespace DemonstrandumTests.Bridge.World.PackageLaw

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodTests.Datum.Check.Provider QuodTests.Datum.Check.Holding

/-- No primitive type. -/
def carrier : Carriers := fun _ => Unit

/-- The read of a kind gives the payload; the next count is one more. -/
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

/-! ## The notebook -/

/-- A message as the notebook has it: a flag with a Boolean, or a mark with a natural. -/
inductive Note where
  | ofFlag (held : Bool)
  | ofMark (count : Nat)

/-- A notebook: how many queries of a flag were answered, and the messages in order. -/
structure Notebook where
  asked : Nat
  notes : List Note

/-- A reply, read at the reply type of the operation, and the notebook after it. -/
def replying (operation : Operation counting) (reply : Val counting.carrier) (book : Notebook) :
    Process counting (El counting.carrier operation.reply × Notebook) :=
  (·, book) <$> orEnd (inScope (decode counting.carrier operation.reply reply))

/-- A message of a kind goes to the end of the notebook, and its handle is replied. -/
def noting (operation : Operation counting) (kind : Key) (note : Note) (book : Notebook) :
    Process counting (El counting.carrier operation.reply × Notebook) :=
  replying operation (.handle kind [] [] book.notes.length)
    { book with notes := book.notes ++ [note] }

/-- The notebook as a handler, where a flag that is received is noted with `received`. A flag that
is sent is noted with what is sent, and a mark that is received with the count. A query of a flag
is answered with what is noted at its name, and counted; a query of a mark is answered with whether
the natural noted is zero. A query at a name of the other kind or past the end is a rejection.
Every other operation and every end is passed on. -/
def notebook (received : Bool) :
    QueryImpl (signature counting) (StateT Notebook (Process counting)) :=
  ⟨fun
    | .inl operation => StateT.mk fun book =>
      let key := operation.declaration.key
      let arguments := encodeAll counting.carrier _ operation.arguments
      if key = flagReceive then noting operation flag.key (.ofFlag received) book
      else if key = flagSend then
        match arguments with
        | [.bool sent] => noting operation flag.key (.ofFlag sent) book
        | _ => exit .fault
      else if key = markReceive then noting operation mark.key (.ofMark book.asked) book
      else if key = flagQuery then
        match arguments with
        | [.handle _ _ _ name, _] =>
          match book.notes[name]? with
          | some (.ofFlag held) =>
            replying operation (.bool held) { book with asked := book.asked + 1 }
          | _ => exit .reject
        | _ => exit .fault
      else if key = markQuery then
        match arguments with
        | [.handle _ _ _ name, _] =>
          match book.notes[name]? with
          | some (.ofMark count) => replying operation (.bool (count == 0)) book
          | _ => exit .reject
        | _ => exit .fault
      else (·, book) <$> perform operation
    | .inr which => liftM (liftM ((signature counting).query (.inr which)) :
        Process counting (control.Range which))⟩

/-- The entry of a message in the keeper's table. -/
def Note.entry : Note → OracleLabel × Val counting.carrier
  | .ofFlag held => (⟨flag.key, [], []⟩, .bool held)
  | .ofMark count => (⟨mark.key, [], []⟩, .nat count)

/-- What the keeper keeps where the notebook is `book`: the count as its state, and an entry for
each message as its table. -/
def kept (book : Notebook) : PackageState counting :=
  (.nat book.asked, book.notes.map Note.entry)

/-! ## The operations of the keeper -/

def receivesFlag : Operation counting := ⟨flag.operation .receive, [], [], by decide +kernel, ()⟩
def sendsFlag (sent : Bool) : Operation counting :=
  ⟨flag.operation .send, [], [], by decide +kernel, (sent, ())⟩
def asksFlag (name : Nat) : Operation counting :=
  ⟨flag.operation .query, [], [], by decide +kernel, (⟨name⟩, (), ())⟩
def receivesMark : Operation counting := ⟨mark.operation .receive, [], [], by decide +kernel, ()⟩
def asksMark (name : Nat) : Operation counting :=
  ⟨mark.operation .query, [], [], by decide +kernel, (⟨name⟩, (), ())⟩

/-- An operation with the key of a declaration that takes no static value is that declaration at
no static value. -/
theorem of_key (target : OperationDecl)
    (found : vocabulary.operationInScope? target.key = some target)
    (plain : target.statics = ⟨0, []⟩) (operation : Operation counting)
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

/-- The type of the handler of an installed package. -/
abbrev Handler :=
  QueryImpl.Stateful (signature counting) (operations counting) (PackageState counting)

/-- An operation answered by the notebook that notes `received`, with what is kept after it. -/
def noted (received : Bool) (operation : Operation counting) (book : Notebook) :
    Process counting (El counting.carrier operation.reply × PackageState counting) :=
  Prod.map id kept <$> (notebook received (.inl operation)).run book

/-- One operation under the keeper, from what is kept. -/
def keeping (operation : Operation counting) (state : PackageState counting) :
    Process counting (El counting.carrier operation.reply × PackageState counting) :=
  packageTableStep counting ⟨[], [], []⟩ keeper [] [] operation state

/-! ## The equation of each operation -/

/-- A reply of the notebook with what is kept after it. -/
theorem kept_replying (operation : Operation counting) (reply : Val counting.carrier)
    (book : Notebook) :
    Prod.map id kept <$> replying operation reply book =
      (·, kept book) <$> orEnd (inScope (decode counting.carrier operation.reply reply)) := by
  rw [replying, Functor.map_map]
  rfl

/-- A receive or a send under the keeper, where its body gives the count as it was and the value
that the note is written as: the message is noted at the end and its handle is replied. -/
theorem keeping_maker {operation : Operation counting} {kind : Key} {action : KindOperation}
    {type : Ty} {body : Body} (note : Note) (book : Notebook)
    (key : operation.declaration.key = .ofKind kind action) (maker : action ≠ .query)
    (held : keeper.held? kind = some type)
    (found : keeper.body? operation.declaration.key = some body)
    (plain : operation.naturals = [] ∧ operation.types = [])
    (labelled : note.entry.1 = ⟨kind, [], []⟩)
    (run : operationBody counting ⟨[], [], []⟩ [] [] operation body
      (.nat book.asked :: encodeAll counting.carrier _ operation.arguments) =
        pure (.tuple [.nat book.asked, note.entry.2])) :
    keeping operation (kept book) = Prod.map id kept <$> noting operation kind note book := by
  rw [noting, kept_replying, keeping, packageTableStep_maker key maker held found]
  refine (congrArg (· >>= _) run).trans ((pure_bind _ _).trans ?_)
  simp only [kept, List.length_map, List.map_append, List.map_cons, List.map_nil, Operation.label,
    plain.1, plain.2, ← labelled]

/-- What the keeper's table has at a name under a label is what is noted there, where the note is
of that label. -/
theorem kept_at (book : Notebook) (label : OracleLabel) (name : Nat) :
    (kept book).2.at? label name = (book.notes[name]?).bind fun note =>
      if note.entry.1 = label then some note.entry.2 else none := by
  simp only [HeldTable.at?, kept, List.getElem?_map]
  cases book.notes[name]? <;> rfl

theorem receivesFlag_step (book : Notebook) :
    noted true receivesFlag book = keeping receivesFlag (kept book) :=
  (keeping_maker (action := .receive) (type := .bool) (body := heldTrue) (.ofFlag true) book
    rfl nofun rfl rfl ⟨rfl, rfl⟩ rfl (by kernel_rfl)).symm

theorem sendsFlag_step (received sent : Bool) (book : Notebook) :
    noted received (sendsFlag sent) book = keeping (sendsFlag sent) (kept book) :=
  (keeping_maker (action := .send) (type := .bool) (body := sendBody) (.ofFlag sent) book
    rfl nofun rfl rfl ⟨rfl, rfl⟩ rfl (by kernel_rfl)).symm

theorem receivesMark_step (received : Bool) (book : Notebook) :
    noted received receivesMark book = keeping receivesMark (kept book) :=
  (keeping_maker (action := .receive) (type := .nat) (body := heldCount) (.ofMark book.asked) book
    rfl nofun rfl rfl ⟨rfl, rfl⟩ rfl (by kernel_rfl)).symm

theorem map_exit {α β : Type} (change : α → β) (which : Ending) :
    change <$> (exit which : Process counting α) = exit which := by
  rw [map_eq_bind_pure_comp, exit_bind]

theorem asksFlag_step (received : Bool) (name : Nat) (book : Notebook) :
    noted received (asksFlag name) book = keeping (asksFlag name) (kept book) := by
  rw [keeping, packageTableStep_query (kind := flag.key) (type := .bool) (body := answerBody)
    (asked := flag.key) (sizes := []) (types := []) (name := name) (index := .tuple [])
    rfl rfl rfl rfl, kept_at]
  have answered : noted received (asksFlag name) book =
      Prod.map id kept <$> (match book.notes[name]? with
        | some (.ofFlag held) =>
          replying (asksFlag name) (.bool held) { book with asked := book.asked + 1 }
        | _ => exit .reject) := rfl
  rw [answered]
  match book.notes[name]? with
  | none => exact map_exit _ _
  | some (.ofMark _) => exact map_exit _ _
  | some (.ofFlag held) =>
    have run : operationBody counting ⟨[], [], []⟩ [] [] (asksFlag name) answerBody
        [.nat book.asked, .bool held, .tuple []] =
          pure (.tuple [.nat (book.asked + 1), .bool held]) := by kernel_rfl
    refine (kept_replying _ _ _).trans (Eq.trans ?_ (congrArg (· >>= _) run.symm))
    exact (pure_bind _ _).symm

theorem asksMark_step (received : Bool) (name : Nat) (book : Notebook) :
    noted received (asksMark name) book = keeping (asksMark name) (kept book) := by
  rw [keeping, packageTableStep_query (kind := mark.key) (type := .nat) (body := isZero)
    (asked := mark.key) (sizes := []) (types := []) (name := name) (index := .tuple [])
    rfl rfl rfl rfl, kept_at]
  have answered : noted received (asksMark name) book =
      Prod.map id kept <$> (match book.notes[name]? with
        | some (.ofMark count) => replying (asksMark name) (.bool (count == 0)) book
        | _ => exit .reject) := rfl
  rw [answered]
  match book.notes[name]? with
  | none => exact map_exit _ _
  | some (.ofFlag _) => exact map_exit _ _
  | some (.ofMark count) =>
    have run : operationBody counting ⟨[], [], []⟩ [] [] (asksMark name) isZero
        [.nat book.asked, .nat count, .tuple []] =
          pure (.tuple [.nat book.asked, .bool (count == 0)]) := by
      cases count with
      | zero => kernel_rfl
      | succ less =>
        have first : min (less + 1) (2 - 1) = 1 := by omega
        have positive : (less + 1 == 0) = false := by simp
        simp only [operationBody, isZero, evalBody_mk, evalStatements_cons, evalStatement_branch,
          List.nil_append, List.reverse_cons, List.reverse_nil, List.cons_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, branchMeaning, List.length_cons,
          List.length_nil, first, positive]
        rfl
    refine (kept_replying _ _ _).trans (Eq.trans ?_ (congrArg (· >>= _) run.symm))
    exact (pure_bind _ _).symm

/-- **Each operation, answered by the notebook and written as what the keeper keeps, is the
keeper's step from what is kept**: at every operation, but at the receipt of a flag only where the
notebook notes true for it. -/
theorem answers (received : Bool) (operation : Operation counting) (book : Notebook)
    (truly : operation.declaration.key = flagReceive → received = true) :
    noted received operation book = keeping operation (kept book) := by
  by_cases receives : operation.declaration.key = flagReceive
  · obtain ⟨_, ⟨⟩, rfl⟩ := of_key (flag.operation .receive) rfl rfl operation receives
    obtain rfl := truly rfl
    exact receivesFlag_step book
  by_cases sends : operation.declaration.key = flagSend
  · obtain ⟨_, ⟨sent, ⟨⟩⟩, rfl⟩ := of_key (flag.operation .send) rfl rfl operation sends
    exact sendsFlag_step received sent book
  by_cases marks : operation.declaration.key = markReceive
  · obtain ⟨_, ⟨⟩, rfl⟩ := of_key (mark.operation .receive) rfl rfl operation marks
    exact receivesMark_step received book
  by_cases asks : operation.declaration.key = flagQuery
  · obtain ⟨_, ⟨⟨name⟩, ⟨⟩, ⟨⟩⟩, rfl⟩ := of_key (flag.operation .query) rfl rfl operation asks
    exact asksFlag_step received name book
  by_cases asksIt : operation.declaration.key = markQuery
  · obtain ⟨_, ⟨⟨name⟩, ⟨⟩, ⟨⟩⟩, rfl⟩ := of_key (mark.operation .query) rfl rfl operation asksIt
    exact asksMark_step received name book
  have absent : keeper.body? operation.declaration.key = none := by
    simp [Package.body?, keeper, holding, ofOperations, Ne.symm receives, Ne.symm sends,
      Ne.symm marks, Ne.symm asks, Ne.symm asksIt]
  rw [keeping, packageTableStep_absent absent]
  simp only [noted, notebook, StateT.run_mk, receives, sends, marks, asks, asksIt, ↓reduceIte]
  rfl

/-! ## The law -/

/-- **The notebook simulates the keeper installed**, through what the keeper keeps. -/
theorem simulates {handler : Handler}
    (installed : evalPackage counting ⟨[], [], []⟩ keeper [] [] = .ok handler) :
    Simulates (underPackage counting handler) (notebook true) kept :=
  .ofInstalled installed (fun _ => rfl) fun operation book =>
    answers true operation book fun _ => rfl

-- The keeper is installed there.
example : ∃ handler, evalPackage counting ⟨[], [], []⟩ keeper [] [] = .ok handler :=
  evalPackage_installed _ (by decide +kernel) rfl rfl

-- So every program run under the keeper, from what is kept of a notebook, is the program run under
-- the notebook, with what is kept of it at the end.
example {handler : Handler}
    (installed : evalPackage counting ⟨[], [], []⟩ keeper [] [] = .ok handler) {α : Type}
    (program : Process counting α) (book : Notebook) :
    (simulateQ (underPackage counting handler) program).run (kept book) =
      Prod.map id kept <$> (simulateQ (notebook true) program).run book :=
  ((simulates installed).run program book).symm

/-- The body that receives a flag, sends false as a flag, receives a mark and asks each. -/
def asking : Process counting (Val counting.carrier) :=
  evalBody counting ⟨[], [], []⟩ [] (.mk askAll 0) [] []

/-- Under the notebook, from an empty one, that body gives its three answers, and the notebook has
the three messages and the count of two. What is noted for the flag received is its first answer, so
the notebook of the control below gives this program another answer than the keeper. -/
theorem asking_noted (received : Bool) :
    (simulateQ (notebook received) asking).run ⟨0, []⟩ =
      pure (.tuple [.bool received, .bool false, .bool true],
        ⟨2, [.ofFlag received, .ofFlag false, .ofMark 0]⟩) := by
  kernel_rfl

-- So under the keeper from the count zero and the empty table it gives these answers, the count
-- two and a table of three entries, which is read here off the notebook.
example {handler : Handler}
    (installed : evalPackage counting ⟨[], [], []⟩ keeper [] [] = .ok handler) :
    (simulateQ (underPackage counting handler) asking).run (.nat 0, []) =
      pure (.tuple [.bool true, .bool false, .bool true], (.nat 2,
        [(⟨flag.key, [], []⟩, .bool true), (⟨flag.key, [], []⟩, .bool false),
          (⟨mark.key, [], []⟩, .nat 0)])) := by
  refine ((simulates installed).run asking ⟨0, []⟩).symm.trans ?_
  rw [asking_noted, map_pure]
  rfl

/-! ## The control -/

-- The notebook that notes false for a flag that is received answers every other operation as the
-- keeper does.
example (operation : Operation counting) (book : Notebook)
    (other : operation.declaration.key ≠ flagReceive) :
    noted false operation book = keeping operation (kept book) :=
  answers false operation book fun receives => absurd receives other

/-- The receipt of a flag under a notebook: the handle of the next place is replied, the count
stays, and what is noted goes to the end of the table. -/
theorem receivesFlag_noted (received : Bool) (book : Notebook) :
    noted received receivesFlag book =
      pure (⟨book.notes.length⟩, (.nat book.asked,
        book.notes.map Note.entry ++ [(⟨flag.key, [], []⟩, .bool received)])) := by
  refine (kept_replying _ _ _).trans ?_
  simp only [kept, List.map_append]
  rfl

-- The reply and the count at the receipt are the keeper's: the two differ in the table alone.
example (book : Notebook) :
    (fun result => (result.1, result.2.1)) <$> noted false receivesFlag book =
      (fun result => (result.1, result.2.1)) <$> keeping receivesFlag (kept book) := by
  rw [← receivesFlag_step, receivesFlag_noted, receivesFlag_noted, map_pure, map_pure]

/-- The premise of the law fails for that notebook, at the receipt of a flag and from every
notebook. -/
theorem receivesFlag_differs (book : Notebook) :
    noted false receivesFlag book ≠ keeping receivesFlag (kept book) := by
  rw [← receivesFlag_step, receivesFlag_noted, receivesFlag_noted]
  intro same
  have tables := List.append_cancel_left (Prod.mk.inj (Prod.mk.inj
    ((OracleComp.pure_inj _ _).mp same)).2).2
  simp at tables

-- So the notebook that notes false does not simulate the keeper.
example {handler : Handler}
    (installed : evalPackage counting ⟨[], [], []⟩ keeper [] [] = .ok handler) :
    ¬ Simulates (underPackage counting handler) (notebook false) kept := fun law =>
  receivesFlag_differs ⟨0, []⟩
    ((law.step (.inl receivesFlag) ⟨0, []⟩).trans (evalPackage_tableStep installed receivesFlag _))

end DemonstrandumTests.Bridge.World.PackageLaw
