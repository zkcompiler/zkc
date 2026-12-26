module

public import Quod.Description.Role
public import QuodTests.Description.Thread
public import QuodTests.Description.Calls
import QuodTests.Support.KernelRfl

/-!
# The program of a role, restricted

The three-move protocol of `QuodTests.Description.Thread` with the prover's response
computed by a slot of its own: the prover calls it, the decision calls the check, and the
verifier calls neither. Projection keeps both slots in every program; the restriction keeps
what each program reaches. An edit of the prover's slot leaves the restricted verifier and
decision equal as data; an edit of a step that everyone takes, or of the check, does not. A
function that the prover alone calls is declared in the prover's program alone.

A definition that runs a body under a package, with a slot and a package that it does not
reach and a package that holds a slot that it does not reach, exercises the restriction of
packages and of the fillers under a filler. A program that reaches all that it holds changes in
its headers alone.
-/

namespace QuodTests.Description.Role

open Quod.Datum
open QuodTests.Description.Thread (vocabulary field function group unit noStatics check schnorr)

@[expose] public section

/-! ## The three-move protocol with the response in a slot -/

/-- The response, of the nonce, the coin and the witness: `nonce + coin * witness`. -/
def respond : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [field, field, field], field, ⟨[], []⟩⟩
  body := .mk [
    .compute field (.function key% "field.mul" noStatics [1, 0]),
    .compute field (.function key% "field.add" noStatics [3, 0])] 0

/-- The same response with a statement more, whose value is not used: an edit of the
prover's private code. -/
def respondAgain : Def := { respond with
  body := .mk [
    .compute field (.function key% "field.mul" noStatics [1, 0]),
    .compute field (.function key% "field.add" noStatics [3, 0]),
    .compute field (.function key% "field.mul" noStatics [3, 2])] 1 }

/-- The protocol with the response computed by the slot 1, which only the prover calls; the
check is the slot 0, which only the decision calls. -/
def responding : Description := { schnorr with
  slots := [check.signature, respond.signature]
  body := .mk [
    .perform 0 field Core.sample.key ⟨[], [field]⟩ [],
    .own 0 (.compute group (.function key% "group.generator" noStatics [])),
    .own 0 (.compute group (.function key% "group.exp" noStatics [0, 1])),
    .send 0 group 0,
    .coin 1 field,
    .own 0 (.call field 1 [] [4, 0, 6]),
    .send 0 field 0,
    .tell 0 [] [9, 3, 2, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0] }

/-- A definition in hand with no slot, at no leading natural. -/
def plain (code : Def) : Resolved × List Size := (.mk code 0 [] [] [] [], [])

/-- The protocol in hand, with its check and a response. -/
def linked (response : Def) (checking : Def := check) (d : Description := responding) :
    ResolvedDescription :=
  .mk d 0 [] [] [plain checking, plain response] [] []

def source := linked respond
/-- The prover's private edit. -/
def privateEdit := linked respondAgain

/-- One more step that everyone takes, at the end: a public edit of the description. -/
def sharedEdit : ResolvedDescription :=
  linked respond check { responding with
    body := match responding.body with
      | .mk steps results => .mk (steps ++ [.shared (.compute unit (.tuple []))]) results }

/-- The check with one more statement before its result: a public edit of what the decision
calls. -/
def checkAgain : Def := { check with
  body := match check.body with
    | .mk statements result => .mk (statements ++ [.compute unit (.tuple [])]) (result + 1) }
def checkEdit := linked respond checkAgain

def prover : Request := .live [0]
def verifier : Request := .live [1]

/-- The number of statements of the body of a program. -/
def statementCount : Option Resolved → Option Nat
  | some (.mk code ..) => match code.body with | .mk statements _ => some statements.length
  | none => none

/-- The number of statements of the body of each filler of the slots of a program. -/
def fillerCounts : Option Resolved → Option (List Nat)
  | some (.mk _ _ _ _ slots _) => some (slots.map fun
    | (.mk code .., _) => match code.body with | .mk statements _ => statements.length)
  | none => none

/-! ## What a statement reaches, and the positions kept -/

example : (Statement.compute .bool (.boolean true)).reached = Reached.none := rfl
example : (Statement.call .bool 3 [] []).reached = ⟨[3], []⟩ := rfl
example : (Statement.run .bool (.mk [.call .bool 3 [] []] 0) 2 [] [] 0).reached =
    ⟨[3], [2]⟩ := rfl
example : (Statement.branch .bool .boolean 0
    [.mk [.call .bool 1 [] []] 0, .mk [.call .bool 0 [] []] 0]).reached = ⟨[1, 0], []⟩ := rfl
example : Reached.append ⟨[1], [0]⟩ ⟨[2], []⟩ = ⟨[1, 2], [0]⟩ := rfl
-- Positions past the count and repeated positions are kept once, in order, or not at all.
example : keptPositions 4 [3, 1, 9, 1] = [1, 3] := by decide
example : pickPositions [3, 1] ['a', 'b', 'c', 'd'] = ['d', 'b'] := rfl
example : (Statement.call .bool 3 [] []).renameCallees (· - 1) id = .call .bool 2 [] [] := rfl
example : (Body.mk [.run .bool (.mk [.call .bool 5 [] []] 0) 4 [] [] 0] 0).renameCallees
    (· - 5) (· / 2) = .mk [.run .bool (.mk [.call .bool 0 [] []] 0) 2 [] [] 0] 0 := rfl

/-! ## Before the restriction

Every program holds both slots, whatever it reaches; so the private edit changes the verifier
and the decision. -/

example : passed responding.check = true := by decide +kernel
example : [prover, verifier, .decide].all (fun request =>
    (source.program? vocabulary request).isSome) = true := by decide +kernel
example : fillerCounts (source.program? vocabulary verifier) = some [5, 2] := by decide +kernel
example : fillerCounts (privateEdit.program? vocabulary verifier) = some [5, 3] := by
  decide +kernel
example : fillerCounts (privateEdit.program? vocabulary .decide) = some [5, 3] := by
  decide +kernel

/-! ## What each program reaches -/

example : (source.program? vocabulary verifier).map (·.source.keptSlots) = some [] := by
  decide +kernel
example : (source.program? vocabulary prover).map (·.source.keptSlots) = some [1] := by
  decide +kernel
example : (source.program? vocabulary .decide).map (·.source.keptSlots) = some [0] := by
  decide +kernel
example : fillerCounts (source.roleProgram? vocabulary verifier) = some [] := by decide +kernel
example : fillerCounts (source.roleProgram? vocabulary prover) = some [2] := by decide +kernel
example : fillerCounts (source.roleProgram? vocabulary .decide) = some [5] := by decide +kernel

/-! ## The private edit

The restricted verifier and decision are equal as data; the prover's own program, which
reaches the slot, still differs. -/

example : source.roleProgram? vocabulary verifier = privateEdit.roleProgram? vocabulary verifier :=
  by kernel_rfl
example : source.roleProgram? vocabulary .decide = privateEdit.roleProgram? vocabulary .decide :=
  by kernel_rfl
example : source.roleProgram? vocabulary prover ≠ privateEdit.roleProgram? vocabulary prover :=
  fun same => absurd (congrArg fillerCounts same) (by decide +kernel)
example : source.program? vocabulary verifier ≠ privateEdit.program? vocabulary verifier :=
  fun same => absurd (congrArg fillerCounts same) (by decide +kernel)

/-! ## The public edits

A step that everyone takes changes the restricted verifier; an edit of the check changes the
restricted decision and leaves the verifier, which does not reach the check, equal. -/

example : statementCount (source.roleProgram? vocabulary verifier) = some 7 := by decide +kernel
example : statementCount (sharedEdit.roleProgram? vocabulary verifier) = some 8 := by
  decide +kernel
example : source.roleProgram? vocabulary verifier ≠ sharedEdit.roleProgram? vocabulary verifier :=
  fun same => absurd (congrArg statementCount same) (by decide +kernel)
example : source.roleProgram? vocabulary .decide ≠ checkEdit.roleProgram? vocabulary .decide :=
  fun same => absurd (congrArg fillerCounts same) (by decide +kernel)
example : source.roleProgram? vocabulary verifier = checkEdit.roleProgram? vocabulary verifier :=
  by kernel_rfl

/-! ## A function that the prover alone calls

The description declares it, and so does each program before the restriction. Of the restricted
programs the prover's declares it, and the verifier's and the decision's are those of the protocol
without it. -/

/-- A function of the field that the protocol does not call. -/
def negate : FunctionDecl := function key% "field.negate" [field] field

/-- The vocabulary with that function. -/
def wider : Vocabulary := { vocabulary with
  functions := vocabulary.functions.take 4 ++ negate :: vocabulary.functions.drop 4 }

/-- The protocol whose prover also negates its response, for itself. -/
def negating : ResolvedDescription :=
  linked respond check { responding with
    vocabulary := wider
    body := match responding.body with
      | .mk steps results => .mk (steps.dropLast ++
          [.own 0 (.compute field (.function negate.key noStatics [0])),
            .shared (.compute unit (.tuple []))]) results }

/-- The functions that the header of a program declares. -/
def declares (program : Option Resolved) : Option (List Key) :=
  program.map (·.source.vocabulary.functions.map (·.key))

example : passed negating.source.check = true := by decide +kernel
example : [prover, verifier, .decide].map (fun request =>
      declares (negating.program? wider request)) =
    List.replicate 3 (some (wider.functions.map (·.key))) := by decide +kernel
example : negating.program? wider verifier ≠ source.program? vocabulary verifier := fun same =>
  absurd (congrArg declares same) (by decide +kernel)

example : negating.roleProgram? wider verifier = source.roleProgram? vocabulary verifier := by
  kernel_rfl
example : negating.roleProgram? wider .decide = source.roleProgram? vocabulary .decide := by
  kernel_rfl
example : [prover, verifier, .decide].map (fun request =>
      declares (negating.roleProgram? wider request)) =
    [some [key% "group.exp", negate.key, key% "group.generator"], some [], some []] := by
  decide +kernel

/-! ## The restricted programs are checked code -/

example : [prover, verifier, .decide].all (fun request =>
    (source.roleProgram? vocabulary request).map (·.checked vocabulary) == some true) = true := by
  decide +kernel

/-- The three-move protocol as it is, with its one slot: the decision reaches all that it
holds, and its restriction is itself with the least vocabulary in each header. -/
def whole : ResolvedDescription := .mk schnorr 0 [] [] [plain check] [] []

example : whole.roleProgram? vocabulary .decide =
    (whole.program? vocabulary .decide).map (·.least) := by kernel_rfl
example : declares (whole.program? vocabulary .decide) =
      some (vocabulary.functions.map (·.key)) ∧
    declares (whole.roleProgram? vocabulary .decide) = some [] := by decide +kernel

/-! ## The role's program is the program, restricted -/

example : ∃ full, source.program? vocabulary verifier = some full ∧
    (source.roleProgram? vocabulary verifier).get (by decide +kernel) = full.restrict :=
  ResolvedDescription.roleProgram_spec.mp (Option.some_get _).symm
-- A request with no program has no role's program: the description has no role 2.
example : source.roleProgram? vocabulary (.live [2]) = none := by decide +kernel
example : ¬ ∃ full, source.program? vocabulary (.live [2]) = some full := by
  rintro ⟨_, found⟩
  have none : source.program? vocabulary (.live [2]) = none := by decide +kernel
  rw [none] at found
  cases found

-- The restriction keeps the signature of the program and of a package.
example : ((source.program? vocabulary verifier).get (by decide +kernel)).restrict.signature =
    ((source.program? vocabulary verifier).get (by decide +kernel)).signature :=
  Resolved.signature_restrict _

/-! ## Packages and the fillers under a filler -/

/-- An operation that a package provides: a Boolean, asked of nothing. -/
def ask : OperationDecl := ⟨.declared key% "ask", ⟨0, []⟩, [], .bool⟩

def asking : Vocabulary := ⟨[], [], [ask], []⟩

/-- A definition of a constant Boolean. -/
def constant (value : Bool) : Def where
  vocabulary := asking
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [], .bool, ⟨[], []⟩⟩
  body := .mk [.compute .bool (.boolean value)] 0

/-- A package with a Boolean state that answers `ask` by its slot 1 and keeps its state. Its
slot 0 is reached by nothing. -/
def answering : Package where
  vocabulary := asking
  families := []
  interfaces := []
  slots := [(constant false).signature, (constant true).signature]
  packages := []
  naturals := 0
  parameters := []
  state := .bool
  uses := ⟨[], []⟩
  operations := [(ask.key,
    .mk [.call .bool 1 [] [], .compute (.tuple [.bool, .bool]) (.tuple [1, 0])] 0)]

/-- A definition that asks under its package 1 and calls its slot 1 in that body. Its slot 0
and its package 0 are reached by nothing. -/
def outer : Def where
  vocabulary := asking
  families := []
  interfaces := []
  slots := [(constant false).signature, (constant true).signature]
  packages := [answering.signature, answering.signature]
  signature := ⟨0, [], .tuple [.tuple [.bool, .bool], .bool], ⟨[], []⟩⟩
  body := .mk [
    .compute .bool (.boolean false),
    .run (.tuple [.tuple [.bool, .bool], .bool])
      (.mk [.op .bool ask.key noStatics [], .call .bool 1 [] [],
        .compute (.tuple [.bool, .bool]) (.tuple [1, 0])] 0) 1 [] [] 0] 0

/-- A package in hand: the false constant at slot 0, the true one at slot 1. -/
def answeringInHand : ResolvedPackage :=
  .mk answering 0 [] [] [(.mk (constant false) 0 [] [] [] [], []),
    (.mk (constant true) 0 [] [] [] [], [])] []

def outerInHand : Resolved :=
  .mk outer 0 [] [] [(.mk (constant false) 0 [] [] [] [], []),
    (.mk (constant true) 0 [] [] [] [], [])]
    [(answeringInHand, []), (answeringInHand, [])]

/-- The numbers of slots and packages that code in hand holds, and those of each package that
fills it. -/
def holds : Resolved → Nat × Nat × List Nat
  | .mk _ _ _ _ slots packages =>
    (slots.length, packages.length, packages.map fun
      | (.mk _ _ _ _ inner _, _) => inner.length)

example : outerInHand.checked asking = true := by decide +kernel
example : holds outerInHand = (2, 2, [2, 2]) := by decide +kernel
example : holds outerInHand.restrict = (1, 1, [1]) := by decide +kernel
example : outer.keptSlots = [1] ∧ outer.keptPackages = [1] ∧ answering.keptSlots = [1] := by
  decide +kernel
example : outerInHand.restrict.checked asking = true := by decide +kernel
example : outerInHand.restrict.signature = outer.signature := Resolved.signature_restrict _
example : answeringInHand.restrict.signature = answering.signature :=
  ResolvedPackage.signature_restrict _
-- The restricted package holds one slot fewer, at the same signature.
example : answeringInHand.restrict ≠ answeringInHand := fun same => by
  have := congrArg (fun | ResolvedPackage.mk _ _ _ _ slots _ => slots.length) same
  exact absurd this (by decide +kernel)
-- Restricted twice is restricted once.
example : outerInHand.restrict.restrict = outerInHand.restrict := rfl

/-- The same definition with the call and the package at positions that are none of its own:
the positions are renamed past the last one kept, so they stay none. -/
def outOfRange : Def := { outer with
  body := .mk [
    .compute .bool (.boolean false),
    .run (.tuple [.tuple [.bool, .bool], .bool])
      (.mk [.op .bool ask.key noStatics [], .call .bool 5 [] [],
        .compute (.tuple [.bool, .bool]) (.tuple [1, 0])] 0) 7 [] [] 0] 0 }

example : outOfRange.keptSlots = [] ∧ outOfRange.keptPackages = [] := by decide +kernel
example : outOfRange.restrict.body = outOfRange.body.renameCallees (fun _ => 0) (fun _ => 0) :=
  rfl
-- The check refuses the code before and after.
example : (Resolved.mk outOfRange 0 [] [] [] []).checked asking = false := by decide +kernel
example : (Resolved.mk outOfRange 0 [] [] [] []).restrict.checked asking = false := by
  decide +kernel

end

end QuodTests.Description.Role
