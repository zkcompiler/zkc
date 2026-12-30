module

import Demonstrandum.Bridge.Program.Restrict
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Signature
import Demonstrandum.Source.Decision.Tree
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import QuodTests.Description.Role

/-!
# The meaning of a restricted program

The programs of the three-move protocol with the response in a slot, and a definition with a
package, restricted: their meanings are computed at an interpretation and are the meanings of
the code before the restriction. Then the law, at the same code. With it the program of a role means
the run of its group (`Quod.Datum.ResolvedDescription.roleProgram_run`), and the decision that a
scheme runs is the fold of the checks (`Demonstrandum.Source.roleDecision_code`). Code that accepts
what the fold refuses is no decision of the description. That the program of one group is not the
run of another is walked in `DemonstrandumTests.Source.Meaning`.

The law needs the check, in both of its parts. Code whose definition declares no slot, with a
filler, calls the filler, and its restriction, which keeps no filler, ends with a fault there.
Code whose definition passes its check, and which binds what fits its header, ends with a fault
where the header declares what the vocabulary of the interpretation does not, and its restriction,
which drops the declaration, runs.
-/

namespace DemonstrandumTests.Bridge.Program.Restrict

open Demonstrandum Quod.Datum
open QuodTests.Description.Thread (vocabulary function field group)
open QuodTests.Description.Role

/-! ## The three-move protocol over the naturals -/

/-- The carriers: the field and the group are the naturals. -/
def carrier : Carriers := fun key =>
  if key = key% "field" then Nat else if key = key% "group" then Nat else Unit

/-- The thread's vocabulary, with addition and multiplication of naturals for both the field
and the group, and two for the generator. -/
def naturals : Interpretation vocabulary where
  checked := rfl
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl
  carrier := carrier
  equal := fun key => by
    unfold carrier
    split
    · infer_instance
    · split <;> infer_instance
  inhabited := fun key => by
    unfold carrier
    split
    · exact ⟨(0 : Nat)⟩
    · split
      · exact ⟨(0 : Nat)⟩
      · exact ⟨()⟩
  functions :=
    ((.total fun _ ((left : Nat), (right : Nat), ()) => left + right :
        FunctionMeaning carrier (function key% "field.add" [field, field] field)),
     (.total fun _ ((left : Nat), (right : Nat), ()) => left * right :
        FunctionMeaning carrier (function key% "field.mul" [field, field] field)),
     (.total fun _ ((base : Nat), (exponent : Nat), ()) => base * exponent :
        FunctionMeaning carrier (function key% "group.exp" [group, field] group)),
     (.total fun _ ((left : Nat), (right : Nat), ()) => left + right :
        FunctionMeaning carrier (function key% "group.mul" [group, group] group)),
     (.total fun _ () => (2 : Nat) :
        FunctionMeaning carrier (function key% "group.generator" [] group)), ())

def ofField (value : Nat) : Val carrier := .primitive key% "field" value
def ofGroup (value : Nat) : Val carrier := .primitive key% "group" value

/-- The meaning of a program at the two naturals of a live program and two values, or at the
claim and the transcript of the decision. -/
def runs (program : Option Resolved) (sizes : List Nat) (values : List (Val carrier)) :
    Option (Process naturals (Val carrier)) :=
  program.map fun code => meaning naturals code sizes values

/-! The restricted programs are computed to have the meanings of the programs. -/

example : runs (source.roleProgram? vocabulary prover) [0, 1] [ofGroup 5, ofField 3] =
    runs (source.program? vocabulary prover) [0, 1] [ofGroup 5, ofField 3] := by
  kernel_rfl
example : runs (source.roleProgram? vocabulary verifier) [0, 1] [ofGroup 5, .tuple []] =
    runs (source.program? vocabulary verifier) [0, 1] [ofGroup 5, .tuple []] := by
  kernel_rfl

/-- A transcript that the check accepts: `2 * 7 = 4 + 5 * 2`, of the claim 5. -/
def accepted : Val carrier := .tuple [ofGroup 4, ofField 2, ofField 7]
/-- A transcript that the check refuses. -/
def refused : Val carrier := .tuple [ofGroup 4, ofField 2, ofField 8]

example : runs (source.roleProgram? vocabulary .decide) [] [ofGroup 5, accepted] =
    runs (source.program? vocabulary .decide) [] [ofGroup 5, accepted] := by
  kernel_rfl
example : runs (source.roleProgram? vocabulary .decide) [] [ofGroup 5, refused] =
    runs (source.program? vocabulary .decide) [] [ofGroup 5, refused] := by
  kernel_rfl

-- The decision accepts the one and rejects the other, before and after the private edit.
example : runs (source.program? vocabulary .decide) [] [ofGroup 5, accepted] =
    some (pure (.tuple [])) := by
  kernel_rfl
example : runs (privateEdit.roleProgram? vocabulary .decide) [] [ofGroup 5, accepted] =
    some (pure (.tuple [])) := by
  kernel_rfl
example : (runs (privateEdit.roleProgram? vocabulary .decide) [] [ofGroup 5, refused]).map
    exitAt = some (some .reject) := by
  kernel_rfl
example : (runs (source.program? vocabulary .decide) [] [ofGroup 5, refused]).map exitAt =
    some (some .reject) := by
  kernel_rfl

/-! The law, at the programs that projection gives. -/

-- The private edit leaves the meaning of the prover's own program as it was.
example : (privateEdit.roleProgram? vocabulary prover).map (meaning naturals) =
    (privateEdit.program? vocabulary prover).map (meaning naturals) := by
  obtain ⟨role, found⟩ : ∃ role, privateEdit.roleProgram? vocabulary prover = some role :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨full, projected, rfl⟩ := ResolvedDescription.roleProgram_spec.mp found
  have same := meaning_restrict naturals (ResolvedDescription.program_spec.mp projected).2
  rw [found, projected]
  exact congrArg some same

/-- The program of the prover after the private edit, as a scheme runs it. -/
def proving : Resolved := (privateEdit.roleProgram? vocabulary prover).get (by decide +kernel)
/-- The decision after the private edit, as a scheme runs it. -/
def deciding : Resolved := (privateEdit.roleProgram? vocabulary .decide).get (by decide +kernel)

theorem proving_found : privateEdit.roleProgram? vocabulary (.live [0]) = some proving :=
  (Option.some_get _).symm
theorem deciding_found : privateEdit.roleProgram? vocabulary .decide = some deciding :=
  (Option.some_get _).symm

-- What a scheme runs means what the description says: the program of the prover is the run of its
-- group, at every naturals and values, and the decision is the fold of the checks, at every claim
-- and transcript.
example (sizes : List Nat) (values : List (Val carrier)) :
    meaning naturals proving sizes values = privateEdit.run naturals [0] sizes values :=
  ResolvedDescription.roleProgram_run (I := naturals) proving_found sizes values
theorem deciding_folds (claim transcript : Val carrier) :
    decidingOf naturals (meaning naturals deciding [] [claim, transcript]) =
      decidingOf naturals (Source.linkedDecision naturals privateEdit [] claim transcript) :=
  Source.roleDecision_code (I := naturals) deciding_found claim transcript
-- The fold accepts the one transcript and refuses the other, and so does the decision.
example : decidingOf naturals (Source.linkedDecision naturals privateEdit [] (ofGroup 5)
    accepted) = pure (.tuple []) := by kernel_rfl
example : decidingOf naturals (Source.linkedDecision naturals privateEdit [] (ofGroup 5)
    refused) = failure := by kernel_rfl
example : decidingOf naturals (meaning naturals deciding [] [ofGroup 5, accepted]) =
    pure (.tuple []) := (deciding_folds _ _).trans (by kernel_rfl)

/-- Code that accepts every claim with every transcript. -/
def acceptsAll : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [group, .tuple [group, field, field]], .tuple [], ⟨[], []⟩⟩
  body := .mk [.compute (.tuple []) (.tuple [])] 0
/-- That code in hand. -/
def accepting : Resolved := .mk acceptsAll 0 [] [] [] []

-- The control: it accepts what the fold refuses, so what the law says of a decision that projection
-- gives is false of it.
theorem accepting_differs :
    decidingOf naturals (meaning naturals accepting [] [ofGroup 5, refused]) ≠
      decidingOf naturals (Source.linkedDecision naturals privateEdit [] (ofGroup 5) refused) := by
  rw [show decidingOf naturals (meaning naturals accepting [] [ofGroup 5, refused]) =
    pure (.tuple []) by kernel_rfl, show decidingOf naturals (Source.linkedDecision naturals
      privateEdit [] (ofGroup 5) refused) = failure by kernel_rfl]
  intro same
  have ends : (pure (some (.tuple [])) : OracleComp (Asks naturals) (Option (Val carrier))) =
    pure none := same
  cases (OracleComp.pure_inj _ _).mp ends
-- So it is not what projection gives.
example : privateEdit.roleProgram? vocabulary .decide ≠ some accepting := fun same =>
  accepting_differs (Source.roleDecision_code (I := naturals) same (ofGroup 5) refused)

/-! ## A body under a package -/

/-- No type, no function; the one operation is answered by the package. -/
def asked : Interpretation asking where
  checked := rfl
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()

/-- The body asks the package, which answers by its slot that is true, and calls the slot that
is true: the pair of the two, and the state as it was. -/
def outcome : Val (fun _ => Unit) := .tuple [.tuple [.bool true, .bool true], .bool false]

example : meaning asked outerInHand [] [] = pure outcome := by kernel_rfl
example : meaning asked outerInHand.restrict [] [] = pure outcome := by kernel_rfl
example : meaning asked outerInHand.restrict = meaning asked outerInHand :=
  meaning_restrict asked (statement := false) (by decide +kernel)
example : packageMeaning asked answeringInHand.restrict = packageMeaning asked answeringInHand :=
  packageMeaning_restrict asked (statement := false) (by decide +kernel)

/-! ## The positions kept and picked -/

-- Of the positions reached, 2, 5 and 0, the ones below 3 are kept, in order.
example : keptPositions 3 [2, 5, 0] = [0, 2] := by decide
example : 2 ∈ keptPositions 3 [2, 5, 0] := mem_keptPositions.mpr ⟨by decide, by decide⟩
-- A position reached at the count or above it is not kept, and nor is one that is not reached.
example : 5 ∉ keptPositions 3 [2, 5, 0] := fun kept =>
  absurd (mem_keptPositions.mp kept).1 (by decide)
example : 1 ∉ keptPositions 3 [2, 5, 0] := fun kept =>
  absurd (mem_keptPositions.mp kept).2 (by decide)

example : (pickPositions [2, 0] ['a', 'b', 'c'])[0]? = [2, 0][0]?.bind (['a', 'b', 'c'][·]?) :=
  getElem?_pickPositions [2, 0] (by decide) 0
example : pickPositions [2, 0] ['a', 'b', 'c'] = ['c', 'a'] := rfl
example : (pickPositions [2, 0] ['a', 'b', 'c']).length = 2 :=
  length_pickPositions [2, 0] (by decide)
-- A position past the items picks nothing: the equations need every position below the length.
example : pickPositions [5, 0] ['a', 'b', 'c'] = ['a'] := rfl
example : (pickPositions [5, 0] ['a', 'b', 'c'])[0]? ≠ [5, 0][0]?.bind (['a', 'b', 'c'][·]?) := by
  decide
example : (pickPositions [5, 0] ['a', 'b', 'c']).length ≠ [5, 0].length := by decide

-- A reached position renamed picks its item, below the count and past it.
example : (pickPositions (keptPositions 3 [2, 5, 0]) ['a', 'b', 'c'])[
    (keptPositions 3 [2, 5, 0]).idxOf 2]? = ['a', 'b', 'c'][2]? :=
  getElem?_pickPositions_idxOf rfl (by decide)
example : (pickPositions (keptPositions 3 [2, 5, 0]) ['a', 'b', 'c'])[
    (keptPositions 3 [2, 5, 0]).idxOf 5]? = ['a', 'b', 'c'][5]? :=
  getElem?_pickPositions_idxOf rfl (by decide)
-- With more items than the count, an item past the count is lost: the count must be the length.
example : (pickPositions (keptPositions 3 [3]) ['a', 'b', 'c', 'd'])[
    (keptPositions 3 [3]).idxOf 3]? ≠ ['a', 'b', 'c', 'd'][3]? := by decide

example : pickPositions [2, 0] ([1, 2, 3].map (· * 10)) = (pickPositions [2, 0] [1, 2, 3]).map
    (· * 10) := pickPositions_map [2, 0] [1, 2, 3] _

/-! ## What code reaches -/

example : 3 ∈ (Reached.append ⟨[1], [4]⟩ ⟨[3], []⟩).slots :=
  Reached.mem_append_slots.mpr (.inr (List.mem_singleton_self 3))
example : 4 ∈ (Reached.append ⟨[1], [4]⟩ ⟨[3], []⟩).packages :=
  Reached.mem_append_packages.mpr (.inl (List.mem_singleton_self 4))
example : 2 ∉ (Reached.append ⟨[1], [4]⟩ ⟨[3], []⟩).slots := by decide

/-- A definition that calls its slot 1 of two. -/
def caller : Def := { constant true with
  slots := [(constant false).signature, (constant true).signature]
  body := .mk [.call .bool 1 [] []] 0 }

example : caller.body.reached = ⟨[1], []⟩ := rfl
example : caller.keptSlots = [1] ∧ caller.keptPackages = [] := by decide +kernel
example : 1 ∈ (Body.reachedAll [Body.mk [] 0, caller.body]).slots :=
  (Body.reached_subset_reachedAll (List.mem_cons_of_mem _ List.mem_cons_self)).1 1 (by decide)
example : (Body.renameCalleesAll (· + 1) id [Body.mk [] 0, caller.body]).length = 2 :=
  Body.length_renameCalleesAll _ _ _

/-! ## Renamed code under the environment of what is kept -/

/-- The meaning of a constant in hand. -/
def constantMeaning (value : Bool) : Meaning asked :=
  meaning asked (.mk (constant value) 0 [] [] [] [])

/-- An environment with the two constants, false at the slot 0 and true at the slot 1. -/
def both : Environment asked := ⟨[], [constantMeaning false, constantMeaning true], []⟩
/-- What the restriction of `caller` keeps of it: the true constant, at the slot 0. -/
def kept : Environment asked := ⟨[], [constantMeaning true], []⟩
/-- The false constant at the slot 0: no renaming of `both` for `caller`. -/
def swapped : Environment asked := ⟨[], [constantMeaning false], []⟩

theorem renamedCaller : Environment.Renamed (caller.keptSlots.idxOf ·)
    (caller.keptPackages.idxOf ·) caller.body.reached both kept :=
  ⟨rfl, fun position mem => by
    obtain rfl : position = 1 := List.mem_singleton.mp mem
    rfl, fun _ mem => absurd mem List.not_mem_nil⟩

/-- The vocabulary of the interpretation holds the header of the definition. -/
theorem callerHeld : asking.holds caller.vocabulary = true := by decide +kernel

example : eval asked kept caller.restrict = eval asked both caller :=
  eval_restrict callerHeld renamedCaller
example : eval asked both caller [] [] = pure (.bool true) := by kernel_rfl
example : eval asked swapped caller.restrict [] [] = pure (.bool false) := by kernel_rfl

/-- The false constant where the true one was is no renaming: the runs differ. -/
example : ¬ Environment.Renamed (caller.keptSlots.idxOf ·) (caller.keptPackages.idxOf ·)
    caller.body.reached both swapped := fun renamed => by
  have runs := congrFun (congrFun (eval_restrict callerHeld renamed) []) []
  rw [show eval asked swapped caller.restrict [] [] = pure (.bool false) by kernel_rfl,
    show eval asked both caller [] [] = pure (.bool true) by kernel_rfl] at runs
  cases (OracleComp.pure_inj _ _).mp runs

-- The parts of the renaming: a statement, a body, statements, an arm, the halves of what
-- is reached, an expression, an operation and more families.
example (indices : List Nat) (values : List (Val (fun _ => Unit))) :
    evalStatement asked kept [] ((Statement.call .bool 1 [] []).renameCallees
      (caller.keptSlots.idxOf ·) (caller.keptPackages.idxOf ·)) indices values =
      evalStatement asked both [] (.call .bool 1 [] []) indices values :=
  renamedCaller.statement [] (.call .bool 1 [] []) indices values
example (indices : List Nat) (values : List (Val (fun _ => Unit))) :
    evalBody asked kept [] (caller.body.renameCallees (caller.keptSlots.idxOf ·)
      (caller.keptPackages.idxOf ·)) indices values =
      evalBody asked both [] caller.body indices values :=
  renamedCaller.body [] caller.body indices values
example (indices : List Nat) (values : List (Val (fun _ => Unit))) :
    evalStatements asked kept [] (Statement.renameCalleesAll (caller.keptSlots.idxOf ·)
      (caller.keptPackages.idxOf ·) [.call .bool 1 [] []]) 0 indices values =
      evalStatements asked both [] [.call .bool 1 [] []] 0 indices values :=
  renamedCaller.statements [] [.call .bool 1 [] []] 0 indices values
example (position : Nat) (indices : List Nat) (values : List (Val (fun _ => Unit))) :
    evalArm asked kept [] (Body.renameCalleesAll (caller.keptSlots.idxOf ·)
      (caller.keptPackages.idxOf ·) [caller.body]) position indices values =
      evalArm asked both [] [caller.body] position indices values :=
  renamedCaller.arm [] [caller.body] position indices values
example : Environment.Renamed (caller.keptSlots.idxOf ·) (caller.keptPackages.idxOf ·)
    ⟨[1], []⟩ both kept :=
  Environment.Renamed.first (two := Reached.none) renamedCaller
example : Environment.Renamed (caller.keptSlots.idxOf ·) (caller.keptPackages.idxOf ·)
    ⟨[], []⟩ both kept :=
  Environment.Renamed.second (one := ⟨[1], []⟩) renamedCaller
example : evalExpression asked kept [] [] [] (.boolean true) =
    evalExpression asked both [] [] [] (.boolean true) :=
  renamedCaller.expression [] [] [] (.boolean true)
example : evalOperation asked kept [] [] [] ask.key ⟨[], []⟩ [] =
    evalOperation asked both [] [] [] ask.key ⟨[], []⟩ [] :=
  renamedCaller.operation [] [] [] ask.key ⟨[], []⟩ []
example : Environment.Renamed (caller.keptSlots.idxOf ·) (caller.keptPackages.idxOf ·)
    caller.body.reached { both with families := [fun _ => .bool] }
      { kept with families := [fun _ => .bool] } :=
  renamedCaller.withFamilies [fun _ => .bool]

/-! ## A package restricted -/

example : answering.keptSlots = [1] := by decide +kernel
example : answering.reached = ⟨[1], []⟩ := rfl
example : answering.restrict.body? ask.key = (answering.body? ask.key).map
    (·.renameCallees (answering.keptSlots.idxOf ·) (answering.keptPackages.idxOf ·)) :=
  Package.body?_restrict answering ask.key
example : (answering.restrict.body? ask.key).isSome = true := by decide +kernel
-- An operation that the package does not provide has no body before or after.
example : answering.restrict.body? (.declared key% "other") = none := by decide +kernel

theorem renamedAnswering : Environment.Renamed (answering.keptSlots.idxOf ·)
    (answering.keptPackages.idxOf ·) answering.reached both kept :=
  ⟨rfl, fun position mem => by
    obtain rfl : position = 1 := List.mem_singleton.mp mem
    rfl, fun _ mem => absurd mem List.not_mem_nil⟩

example : evalPackage asked kept answering.restrict = evalPackage asked both answering :=
  evalPackage_restrict (by decide +kernel) renamedAnswering

/-! ## The meanings of what fills the code -/

/-- The fillers of the slots of `outerInHand`. -/
def outerSlots : List (Resolved × List Size) :=
  [(.mk (constant false) 0 [] [] [] [], []), (.mk (constant true) 0 [] [] [] [], [])]

-- One meaning for each filler, and the meaning at a filler is the filler's meaning.
example : (meanings asked [] outerSlots).length = 2 := by
  rw [meanings_eq_map, List.length_map]
  rfl
example : (meanings asked [] outerSlots)[1]? = some (constantMeaning true) := by
  rw [meanings_eq_map]
  rfl
example : (packageMeanings asked [] [(answeringInHand, [])]).length = 1 := by
  rw [packageMeanings_eq_map, List.length_map]
  rfl
example : meanings asked [] (pickPositions [1] outerSlots) =
    pickPositions [1] (meanings asked [] outerSlots) :=
  meanings_pickPositions [] [1] outerSlots
example : packageMeanings asked [] (pickPositions [0] [(answeringInHand, [])]) =
    pickPositions [0] (packageMeanings asked [] [(answeringInHand, [])]) :=
  packageMeanings_pickPositions [] [0] _

/-! ## The law at what fills the code -/

example : meanings asked [] (restrictAll outerSlots) = meanings asked [] outerSlots :=
  meanings_restrictAll asked (statement := false) outerSlots (by decide +kernel) []
example : packageMeanings asked [] (restrictPackages [(answeringInHand, [])]) =
    packageMeanings asked [] [(answeringInHand, [])] :=
  packageMeanings_restrictPackages asked (statement := false) _ (by decide +kernel) []

/-! ## The check is needed: a header that the vocabulary does not hold -/

/-- A constant whose header declares a type that the vocabulary of the interpretation does not. -/
def foreign : Resolved :=
  .mk { constant true with vocabulary := ⟨[⟨key% "word", true⟩], [], [], []⟩ } 0 [] [] [] []

-- Its definition passes the check and binds nothing, and it is not checked code.
example : (passed foreign.source.check, foreign.source.toHeader.fits asking 0 [] [] [] [],
    foreign.checked asking) = (true, true, false) := by decide +kernel
-- It ends with a fault, and its restriction, which mentions no type, runs.
example : meaning asked foreign [] [] = exit .fault := by kernel_rfl
example : meaning asked foreign.restrict [] [] = pure (.bool true) := by kernel_rfl
example : meaning asked foreign.restrict ≠ meaning asked foreign := by
  intro same
  have values := congrFun (congrFun same []) []
  rw [show meaning asked foreign.restrict [] [] = pure (.bool true) by kernel_rfl,
    show meaning asked foreign [] [] = exit .fault by kernel_rfl] at values
  exact nomatch values

/-! ## The check is needed: as many fillers as slots -/

/-- A definition that declares no slot and calls the slot 0. -/
def undeclared : Def := { constant true with
  body := .mk [.call .bool 0 [] []] 0 }

/-- With a filler for the slot that it does not declare: the check refuses it, since an
instance has as many fillers as its definition has slots. -/
def overfilled : Resolved := .mk undeclared 0 [] [] [(.mk (constant true) 0 [] [] [] [], [])] []

example : overfilled.checked asking = false := by decide +kernel
-- What it binds does not fit: its fillers are not as many as its slots.
example : undeclared.toHeader.fits asking 0 [] [] [(.mk (constant true) 0 [] [] [] [], [])] [] =
    false := by decide +kernel
-- The full code calls the filler; the restriction keeps nothing of what the definition does
-- not declare, and the call is a fault.
example : meaning asked overfilled [] [] = pure (.bool true) := by kernel_rfl
example : meaning asked overfilled.restrict [] [] = exit .fault := eq_exit_of_exitAt rfl
example : meaning asked overfilled.restrict ≠ meaning asked overfilled := by
  intro same
  have values := congrFun (congrFun same []) []
  rw [show meaning asked overfilled [] [] = pure (.bool true) by kernel_rfl,
    show meaning asked overfilled.restrict [] [] = exit .fault from eq_exit_of_exitAt rfl]
    at values
  exact nomatch values

end DemonstrandumTests.Bridge.Program.Restrict
