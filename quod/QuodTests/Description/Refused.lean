module

public import QuodTests.Description.Thread
import QuodTests.Support.KernelRfl

/-!
What a description does not give. Code is generated from the layout that typing returns, so a
description that typing refuses has no program for any set of roles and no decision, each for
the refusal of typing. For each way in which a description is refused: the refusal, and beside
it the description that has its programs. No function of `Quod.Description.Project` puts a
value in the place of one that the description does not give.
-/

namespace QuodTests.Description.Refused

open Quod.Datum QuodTests.Description.Thread

@[expose] public section

/-- The three-move protocol's signature over other steps, with nothing on the public
transcript unless one is given. At the start the values in scope are the claim (2), the
prover's witness (1) and the verifier's (0). -/
def over (steps : List Step) (results : List Nat) (transcript : Ty := .tuple []) :
    Description :=
  { schnorr with
    signature := { schnorr.signature with transcript }
    body := .mk steps results }

/-- Steps, and then the empty tuple, computed by every role: the block yields it for the output
claim and for each role. -/
def closed (steps : List Step) (transcript : Ty := .tuple []) : Description :=
  over (steps ++ [.shared (.compute unit (.tuple []))]) [0, 0, 0] transcript

/-- Whether the description has a program for the roles. -/
def hasProgram (description : Description) (roles : List Nat) : Bool :=
  (project description roles).toOption.isSome

/-- Whether what was given is this error. -/
def isError {α : Type} (outcome : Except ProjectError α) (expected : ProjectError) : Bool :=
  match outcome with
  | .error why => decide (why = expected)
  | .ok _ => false

/-- Whether typing refuses the description for this reason, and so no set of roles has a
program and there is no decision, each for that refusal. -/
def nowhere (description : Description) (expected : CheckError) : Bool :=
  decide (description.typed = .error expected) &&
    [[], [0], [1], [0, 1]].all (fun roles =>
      isError (project description roles) (.untyped expected)) &&
    isError (decision description) (.untyped expected)

/-- Whether every set of roles has a program and there is a decision. -/
def everywhere (description : Description) : Bool :=
  [[], [0], [1], [0, 1]].all (hasProgram description) && (decision description).toOption.isSome

/-! ## A role uses only what it holds -/

/-- The verifier computes from the prover's witness. -/
def peeking : Description := closed [.own 1 (.compute (.tuple [field]) (.tuple [1]))]

example : nowhere peeking (.role "a value that the role does not hold") = true := by
  decide +kernel
-- The prover computes from its own witness: every set of roles has its program.
example : everywhere (closed [.own 0 (.compute (.tuple [field]) (.tuple [1]))]) = true := by
  decide +kernel

-- A value that is not in scope.
example : nowhere (closed [.own 0 (.compute (.tuple [field]) (.tuple [9]))])
    (.role "a value that the role does not hold") = true := by decide +kernel

-- A check is told a value that is not public: the decision does not hold it.
def toldPrivate : Description := closed [.tell 0 [] [1]]
example : nowhere toldPrivate (.role "a value that the role does not hold") = true := by
  decide +kernel

/-! ## Every role that a step names is a role of the description -/

example : nowhere (closed [.own 5 (.compute unit (.tuple []))]) (.role "no such role") = true := by
  decide +kernel
example : nowhere (closed [.sendTo 0 2 field 1]) (.role "no such role") = true := by
  decide +kernel
-- A request of a role that the description does not have.
example : project schnorr [7] = .error (.noRole 7) := by kernel_rfl

/-! ## A branch that not everyone takes is of its roles alone

The program of a role that does not take the branch leaves the branch out. A step in it that
concerned that role, or the transcript, would be lost. -/

/-- The prover branches on a value of its own; `inside` is the second arm. -/
def branching (inside : List Step) : Description :=
  closed [
    .own 0 (.compute .bool (.boolean true)),
    .branch (.roles [0]) .boolean 0 [] [.mk [] [], .mk inside []]]

-- Its own steps: every set of roles has a program, and the verifier's has no branch: the empty
-- tuple, and the closing of the program.
example : everywhere (branching [.own 0 (.compute unit (.tuple []))]) = true := by decide +kernel
example : ofProgram (branching [.own 0 (.compute unit (.tuple []))]) [1]
    (fun program => match program.body with | .mk statements _ => statements.length) =
      some 4 := by decide +kernel

-- Something said in public, a coin, a told check, a computation of every role, a private send
-- to a role outside: typing refuses each, so no set of roles has a program and there is no
-- decision.
example : ([[.send 0 field 2], [.coin 1 field], [.tell 0 [] [3]],
    [.shared (.compute unit (.tuple []))], [.sendTo 0 1 field 2]] : List (List Step)).all
      (fun inside => nowhere (branching inside) (.role "outside the branch")) = true := by
  decide +kernel

/-! ## A block yields a value for each place -/

-- The output claim and a result for each role.
example : nowhere (over [] [2]) (.scope "results") = true := by decide +kernel
example : nowhere (over [] []) (.scope "results") = true := by decide +kernel
example : nowhere (over [] [2, 1, 0, 0]) (.scope "results") = true := by decide +kernel
example : everywhere (closed []) = true := by decide +kernel

/-! ## What a description must be does not depend on the set of roles

Who holds what a block yields, and how many values a block yields, are of the description. So
every set of roles and the decision give the same refusal, that of typing. -/

/-- The prover branches on a value of its own, and the branch yields a value. -/
def yielding (holders : Holders) (first second : List Nat) : Description :=
  closed [
    .own 0 (.compute .bool (.boolean true)),
    .branch (.roles [0]) .boolean 0 [⟨holders, .bool⟩] [.mk [] first, .mk [] second]]

-- What the prover's branch yields is the prover's.
example : everywhere (yielding (.roles [0]) [0] [0]) = true := by decide +kernel
-- A value that a branch yields is held by roles that take the branch: the verifier's program
-- leaves the branch out, so it would have no such value.
example : nowhere (yielding (.roles [1]) [0] [0]) (.role "outside the branch") = true := by
  decide +kernel
example : nowhere (yielding (.roles [0, 1]) [0] [0]) (.role "outside the branch") = true := by
  decide +kernel
example : nowhere (yielding .everyone [0] [0]) (.role "outside the branch") = true := by
  decide +kernel
-- Each arm yields a value for each result of its branch.
example : nowhere (yielding (.roles [0]) [] [0, 0]) (.scope "results") = true := by
  decide +kernel

-- A branch is among roles, and a value is held by a role: at least one.
example : nowhere (closed [.branch (.roles []) .boolean 9 [] [.mk [] [], .mk [] []]])
    (.role "no holder") = true := by decide +kernel
example : nowhere (yielding (.roles []) [0] [0]) (.role "no holder") = true := by decide +kernel
example : nowhere (closed [.loop (.literal 2) [⟨.roles [], .bool, 9⟩] [] (.mk [] [0])]
    (.tuple [.sequence (.tuple []) (.literal 2)])) (.role "no holder") = true := by
  decide +kernel
-- The body of a loop yields the next value of each value it carries.
example : nowhere (closed [.loop (.literal 2) [⟨.roles [0], field, 1⟩] [] (.mk [] [])]
    (.tuple [.sequence (.tuple []) (.literal 2)])) (.scope "results") = true := by
  decide +kernel

/-! ## A program has no package

A description installs no package: typing refuses one, so no program of a description runs a
body under a package. Every generated definition has no package (`Request.generate_header`). -/

example : nowhere { schnorr with packages := [⟨0, [], unit, [], ⟨[], []⟩, []⟩] }
    (.scope "package") = true := by decide +kernel

/-! ## A call is of a description that is called, with a player for each of its roles -/

example : nowhere { watched with protocols := [] } (.scope "called description") = true := by
  decide +kernel
example : nowhere { watched with
      body := .mk [.invoke 0 [] [0] 3 [2] unit [unit] transcript] [1, 0, 3, 4] }
    (.scope "called description") = true := by decide +kernel

end

end QuodTests.Description.Refused
