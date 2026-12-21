module

import Demonstrandum.Semantics.Checked.HandleOrigin
import Demonstrandum.Semantics.Checked.EffectBound
import Demonstrandum.Semantics.Checked.Law
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import QuodTests.Datum.Check.Provider

/-!
# A provider of a kind of oracle message, run

The provider of `QuodTests.Datum.Check.Provider` at an interpretation: code under it receives
twice, holds the handles named 0 and 1, and its query through the second reads what the
provider holds at 1. The code in hand that holds the provider is checked code, so its meaning
is safe and within its operations by the laws of checked code. It makes handles, so the law of
a handle's origin, which asks that no body in the reach of the code makes one, does not reach
it, and its conclusion fails there. What the provider owes instead is proved of it, at the
names of the kind from any natural on and the states whose count is at least that natural;
code under it complies by the law of a package that owes, and so does the code in hand that
runs it, from the count 0. The law of a checked package's safety takes the package's own
check, so it reaches the provider. The relay, which passes the queries of the kind on outward
and makes no handle, is reached by the law of a handle's origin; so is code under a package of
declared operations only, and every program of a checked description.
-/

namespace DemonstrandumTests.Semantics.Checked.Provider

open Demonstrandum Quod.Datum
open QuodTests.Datum.Check.Provider

/-- No primitive type. -/
def carrier : Carriers := fun _ => Unit

/-- The read of the kind gives the payload; the next count is one more. -/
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

/-- The value of the handle of the kind that a natural names. -/
def named (name : Nat) : Val carrier := .handle flag.key [] [] name

/-! ## The run -/

-- From the count 0 and the table that holds false at 0 and true at 1, the code receives the
-- handles 0 and 1, the query through the second answers true, and the provider's last count
-- is 2.
example : meaning counting userInHand [] [] =
    pure (.tuple [.tuple [named 0, named 1, .bool true],
      .tuple [.nat 2, .tuple [.bool false, .bool true]]]) := by
  kernel_rfl

/-! ## What the provider owes -/

/-- The names that are permitted: those of the kind from `low` on. -/
def permitted (low : Nat) (label : OracleLabel) (name : Nat) : Prop :=
  label = ⟨flag.key, [], []⟩ ∧ low ≤ name

/-- A state of the provider whose count is at least `low`. -/
def countsFrom (low : Nat) (state : Val carrier) : Prop :=
  ∃ count first second, state = .tuple [.nat count, .tuple [.bool first, .bool second]] ∧
    low ≤ count

/-- A process that computes to a value complies where the value holds what is asked. -/
theorem complies_of_eq {α : Type} {P : OracleLabel → Nat → Prop} {post : α → Prop}
    {process : Process counting α} (result : α) (computes : process = pure result)
    (holds : post result) : Provenance.Complies P post process := by
  rw [computes]
  exact Provenance.Complies.done holds

/-- **What the provider owes**, at the names of the kind from any natural on and the states
whose count is at least that natural: its receive makes the handle that the count names, which
is permitted, and counts on; its query reads a name and makes none; it passes every other
operation on. -/
theorem counter_owes (low : Nat) (sizes : List Nat) (values : List (Val carrier))
    (handler : PackageHandler counting)
    (installed : packageMeaning counting counterInHand sizes values = .ok handler) :
    Provenance.Owes (permitted low) (countsFrom low) handler := by
  simp only [counterInHand, packageMeaning, evalPackage, Nat.zero_le, ↓reduceIte] at installed
  split at installed
  case isFalse => cases installed
  rename_i condition
  simp only [Bool.and_eq_true, beq_iff_eq, List.length_drop] at condition
  obtain rfl : sizes = [] := List.eq_nil_of_length_eq_zero condition.1.2
  obtain rfl : values = [] := List.eq_nil_of_length_eq_zero condition.2
  injection installed with installed
  subst installed
  rintro ⟨declaration, naturals, types, admitted, arguments⟩ known state stateKnown
    ⟨count, first, second, rfl, atLeast⟩
  dsimp only [StateT.run_mk]
  split
  · exact Provenance.Complies.map (Provenance.Complies.request known)
      fun reply replyKnown => ⟨replyKnown, stateKnown, count, first, second, rfl, atLeast⟩
  · rename_i body found
    simp only [Package.body?, Option.map_eq_some_iff] at found
    obtain ⟨entry, foundEntry, rfl⟩ := found
    have keyIs : entry.1 = declaration.key := by simpa using List.find?_some foundEntry
    have member := List.mem_of_find?_eq_some foundEntry
    simp only [counter, ofOperations, List.mem_cons, List.not_mem_nil, or_false] at member
    have kindIs : vocabulary.kind? flag.key = some flag := by decide +kernel
    rcases member with rfl | rfl
    · obtain ⟨kind, kindFound, declared⟩ := Operation.declared_kind (I := counting)
        ⟨declaration, naturals, types, admitted, arguments⟩ keyIs.symm
      cases kindFound.symm.trans kindIs
      change declaration = flag.operation .receive at declared
      subst declared
      simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
      obtain rfl : naturals = [] := List.eq_nil_of_length_eq_zero admitted.1.1.2
      obtain rfl : types = [] := List.eq_nil_of_length_eq_zero
        (length_of_admitsTypes _ _ admitted.1.2)
      exact complies_of_eq (⟨count⟩, .tuple [.nat (count + 1), .tuple [.bool first, .bool second]])
        (by kernel_rfl)
        ⟨⟨rfl, atLeast⟩, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, count + 1, first, second,
          rfl, Nat.le_succ_of_le atLeast⟩
    · obtain ⟨kind, kindFound, declared⟩ := Operation.declared_kind (I := counting)
        ⟨declaration, naturals, types, admitted, arguments⟩ keyIs.symm
      cases kindFound.symm.trans kindIs
      change declaration = flag.operation .query at declared
      subst declared
      simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
      obtain rfl : naturals = [] := List.eq_nil_of_length_eq_zero admitted.1.1.2
      obtain rfl : types = [] := List.eq_nil_of_length_eq_zero
        (length_of_admitsTypes _ _ admitted.1.2)
      obtain ⟨⟨name⟩, index, ⟨⟩⟩ := arguments
      have post (answer : Bool) : Provenance.Known (permitted low) (.bool answer : Val carrier) ∧
          Provenance.Known (permitted low)
            (.tuple [.nat count, .tuple [.bool first, .bool second]] : Val carrier) ∧
          countsFrom low (.tuple [.nat count, .tuple [.bool first, .bool second]]) :=
        ⟨trivial, stateKnown, count, first, second, rfl, atLeast⟩
      rcases name with _ | _ | name
      · exact complies_of_eq (first, .tuple [.nat count, .tuple [.bool first, .bool second]])
          (by kernel_rfl) (post first)
      · exact complies_of_eq (second, .tuple [.nat count, .tuple [.bool first, .bool second]])
          (by kernel_rfl) (post second)
      · exact complies_of_eq (second, .tuple [.nat count, .tuple [.bool first, .bool second]])
          (by kernel_rfl) (post second)

/-- The state that the run starts from: the count, and the table. -/
def start (count : Nat) (first second : Bool) : Val carrier :=
  .tuple [.nat count, .tuple [.bool first, .bool second]]

/-- What the code run under the provider means, in an environment that binds nothing, at
values in scope. -/
def underCounter (values : List (Val carrier)) : Process counting (Val carrier) :=
  evalBody counting ⟨[], [], []⟩ [] receiveTwice [] values

/-- The code run under the provider complies with every predicate, at values in scope that
hold permitted names only: it makes no handle, and it passes its check at the definition's
place under the provider's operations. -/
theorem underCounter_complies (P : OracleLabel → Nat → Prop) (values : List (Val carrier))
    (known : Provenance.Knows P values) :
    Provenance.Complies P (Provenance.Known P) (underCounter values) :=
  Provenance.checkedBody (whereAt := user.place false) (env := ⟨[], [], []⟩)
    ⟨⟨by decide +kernel, rfl, fun _ _ found => nomatch found⟩, (fun _ member => nomatch member),
      (fun _ member => nomatch member)⟩
    (allow := ⟨[.ofKind flag.key .receive, .ofKind flag.key .query], []⟩) (n := 0) (ctx := [])
    (t := .tuple [flagHandle, flagHandle, .bool]) receiveTwice (by kernel_rfl) (by decide +kernel)
    known

/-- **Code under the provider complies**: from a state whose count is at least `low`, what it
gives and the last state hold names of the kind from `low` on only, and the count is still at
least `low`. -/
theorem underCounter_runs (low count : Nat) (first second : Bool) (atLeast : low ≤ count)
    (handler : PackageHandler counting)
    (installed : packageMeaning counting counterInHand [] [] = .ok handler) :
    Provenance.Complies (permitted low)
      (fun result => Provenance.Known (permitted low) result.1 ∧
        Provenance.Known (permitted low) result.2 ∧ countsFrom low result.2)
      ((simulateQ (underPackage counting handler) (underCounter [])).run
        (start count first second)) :=
  Provenance.Complies.runOwed (counter_owes low [] [] handler installed)
    (underCounter_complies (permitted low) [] trivial) _
    ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩ ⟨count, first, second, rfl, atLeast⟩

-- The run that the law speaks of, from the count 5: the handles 5 and 6, and the answer at a
-- name from 1 on.
example (handler : PackageHandler counting)
    (installed : packageMeaning counting counterInHand [] [] = .ok handler) :
    (simulateQ (underPackage counting handler) (underCounter [])).run (start 5 false true) =
      pure (.tuple [named 5, named 6, .bool true], start 7 false true) := by
  simp only [counterInHand, packageMeaning, evalPackage, Nat.zero_le, ↓reduceIte] at installed
  injection installed with installed
  subst installed
  kernel_rfl

-- The predicate is no trivial one: from the count 5, the handles that the code gives are
-- names of the kind from 5 on, and so not from 7 on.
example : Provenance.Known (permitted 5) (.tuple [named 5, named 6, .bool true]) ∧
    ¬ Provenance.Known (permitted 7) (.tuple [named 5, named 6, .bool true] : Val carrier) :=
  ⟨⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, trivial, trivial⟩,
    fun known => absurd known.1.2 (by decide)⟩

/-- The values in scope where the code of `user` runs under the provider: the state, the
table, its two entries and the count, the latest first. -/
def startValues : List (Val carrier) :=
  [start 0 false true, .tuple [.bool false, .bool true], .bool true, .bool false, .nat 0]

/-- The environment of `user` in hand: the provider is its one package. -/
def userEnvironment : Environment counting :=
  ⟨[], [], packageMeanings counting [] [(counterInHand, [])]⟩

/-- **The code that holds the provider complies**, at the names of the kind from 0 on: its run
starts the provider from the count 0, where the provider's invariant holds, and the provider
owes the predicate there. The law of a handle's origin does not reach this code, since a body
in its reach makes handles. -/
theorem user_complies :
    Provenance.Complies (permitted 0) (Provenance.Known (permitted 0))
      (meaning counting userInHand [] []) := by
  have unfolds : meaning counting userInHand [] [] =
      runMeaning userEnvironment [] [] startValues 0 [] [] 0
          (evalBody counting userEnvironment [] receiveTwice [] startValues) >>= fun value =>
        evalStatements counting userEnvironment [] [] 0 [] (value :: startValues) := by
    kernel_rfl
  -- The body reaches no package: in the environment that binds nothing it is the same process.
  have sameBody : evalBody counting userEnvironment [] receiveTwice [] startValues =
      underCounter startValues := by
    kernel_rfl
  have startKnown : Provenance.Knows (permitted 0) startValues :=
    ⟨⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial, trivial,
      trivial, trivial⟩
  rw [unfolds, sameBody]
  refine (Provenance.runningOwed (invariant := countsFrom 0) ?_ ?_ startKnown
    (underCounter_complies _ startValues startKnown)).bind fun value known => ?_
  · intro install sizes found handler here _ installed
    simp only [userEnvironment, packageMeanings, List.getElem?_cons_zero, Option.some.injEq] at here
    subst here
    exact counter_owes 0 sizes found handler installed
  · intro state found
    cases found
    exact ⟨0, false, true, rfl, Nat.le_refl 0⟩
  · exact Provenance.Complies.orEnd fun _ found => by
      cases found
      exact known

/-! ## The laws of checked code at the code that holds the provider -/

-- The code in hand that holds the provider is checked code: its run at no natural and no value
-- does not fault, and gives a value that reads at its result type.
example : Safe counting (keyed counting userInHand.signature.interface.keys)
    (Reads counting (userInHand.signature.result.eval [] [] []))
    (meaning counting userInHand [] []) :=
  meaning_safe counting false userInHand (by decide +kernel) [] [] rfl rfl

-- Every operation that it performs, at any naturals and values, is one of its interface.
example (sizes : List Nat) (values : List (Val carrier)) :
    Effects.Only userInHand.signature.interface.keys (meaning counting userInHand sizes values) :=
  Effects.of_checked counting false userInHand (by decide +kernel) sizes values

-- The law of a handle's origin asks that no body in its reach makes a handle, which is false
-- here; and its conclusion fails: at the predicate that permits no name, at no value, the code
-- gives the handles named 0 and 1.
example : userInHand.makesNoHandle = false := by decide +kernel
example : ¬ Provenance.Keeps (fun _ _ => False) (meaning counting userInHand) := by
  intro keeps
  have run := keeps [] [] trivial
  rw [show meaning counting userInHand [] [] =
      pure (.tuple [.tuple [named 0, named 1, .bool true],
        .tuple [.nat 2, .tuple [.bool false, .bool true]]]) by kernel_rfl] at run
  exact run.1.1

/-! ## The provider's safety -/

-- The provider is safe at its signature: the law of a checked package takes the package's
-- check, which the provider passes, and the two expressions with it.
example :
    PackageSafe counting [] [] counter.signature (evalPackage counting ⟨[], [], []⟩ counter) :=
  evalPackage_safe counting counter false (by decide +kernel) [] ⟨[], [], []⟩ fun _ counted =>
    ⟨by decide +kernel, counted, rfl, (fun _ _ found => nomatch found),
      (fun _ member => nomatch member), (fun _ member => nomatch member), .nil, .nil⟩

/-! ## The relay -/

-- The relay provides the queries of the kind and makes no handle, and neither does code in hand
-- that holds it, so the law of a handle's origin holds of that code at every predicate.
example (P : OracleLabel → Nat → Prop) : Provenance.Keeps P (meaning counting askerInHand) :=
  Provenance.of_checked counting false askerInHand (by decide +kernel) (by decide +kernel)

-- Installed at values that hold permitted names only, the relay owes every predicate under no
-- invariant of its state: what a package that answers within the predicate owes.
example (P : OracleLabel → Nat → Prop) (sizes : List Nat) (values : List (Val carrier))
    (handler : PackageHandler counting) (known : Provenance.Knows P values)
    (installed : packageMeaning counting relayInHand sizes values = .ok handler) :
    Provenance.Owes P (fun _ => True) handler :=
  (Provenance.handled counting false relayInHand (by decide +kernel) (by decide +kernel) sizes
    values handler known installed).owes

/-! ## Packages and bodies that make no handle -/

-- A checked package of declared operations only makes no handle.
example : ticker.makesNoHandle = true :=
  Provenance.makesNoHandle_of_check (statement := false) (by decide +kernel) (by decide +kernel)

-- A body that passes its check where no kind is provided makes no handle.
example : receiveTwice.makesNoHandle = true :=
  Provenance.checkBody_makesNoHandle (place := user.place false) rfl
    (allow := ⟨[.ofKind flag.key .receive, .ofKind flag.key .query], []⟩) (n := 0) (ctx := [])
    (t := .tuple [flagHandle, flagHandle, .bool]) receiveTwice (by kernel_rfl)

-- Checked code in hand whose reach holds no package with an operation of a kind makes no
-- handle, and the law of a handle's origin holds of it.
example : tickingInHand.makesNoHandle = true :=
  Provenance.makesNoHandle_of_checked (v := vocabulary) (statement := false) tickingInHand
    (by decide +kernel) (by decide +kernel)
example (P : OracleLabel → Nat → Prop) : Provenance.Keeps P (meaning counting tickingInHand) :=
  Provenance.of_checked counting false tickingInHand (by decide +kernel)
    (Provenance.makesNoHandle_of_checked (v := vocabulary) (statement := false) tickingInHand
      (by decide +kernel) (by decide +kernel))

/-! ## The programs of a checked description -/

-- The description whose slot the code under the relay fills is checked, so every program that
-- projection gives from it makes no handle, and so does the program of every role.
example (request : Request) (code : Resolved)
    (selected : (describedWith askerInHand).program? vocabulary request = some code) :
    code.makesNoHandle = true :=
  Provenance.program_makesNoHandle (by decide +kernel) selected
example (request : Request) (code : Resolved)
    (selected : (describedWith askerInHand).roleProgram? vocabulary request = some code) :
    code.makesNoHandle = true :=
  Provenance.roleProgram_makesNoHandle (by decide +kernel) selected

end DemonstrandumTests.Semantics.Checked.Provider
