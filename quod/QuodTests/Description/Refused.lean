module

public import QuodTests.Description.Thread

/-!
What a description does not give. For each way in which a description has no program or no
decision: the error, and beside it the set of roles or the description that has one. No
function of `Quod.Description.Project` puts a value in the place of one that the description does
not give.
-/

namespace QuodTests.Description.Refused

open Quod.Datum QuodTests.Description.Thread

@[expose] public section

/-- The three-move protocol's signature over other steps. At the start the values in scope
are the claim (2), the prover's witness (1) and the verifier's (0). -/
def over (steps : List Step) (results : List Nat) : Description :=
  { schnorr with body := .mk steps results }

/-- Whether the description has a program for the roles. -/
def hasProgram (description : Description) (roles : List Nat) : Bool :=
  (project description roles).toOption.isSome

/-- Whether what was given is this error. -/
def isError {α : Type} (outcome : Except ProjectError α) (expected : ProjectError) : Bool :=
  match outcome with
  | .error why => decide (why = expected)
  | .ok _ => false

/-! ## A role uses only what it holds -/

/-- The verifier computes from the prover's witness. -/
def peeking : Description :=
  over [.own 1 (.compute unit (.tuple [1]))] [3, 2, 0]

-- The verifier alone has no program: it does not hold the value.
example : project peeking [1] = .error (.notHeld 1) := rfl
-- The two roles together hold it, and the prover alone does not run the step. So that each
-- role holds what it uses is that the program of each role alone exists.
example : hasProgram peeking [0, 1] = true := rfl
example : hasProgram peeking [0] = true := rfl

-- A value that is not in scope.
example : project (over [.own 0 (.compute unit (.tuple [9]))] [3, 2, 1]) [0] =
    .error (.notHeld 9) := rfl

-- A check is told a value that is not public: the decision does not hold it. A program does
-- not run a told check, so the programs exist.
def toldPrivate : Description := over [.tell 0 [] [1]] [2, 1, 0]
example : decision toldPrivate = .error (.notHeld 1) := rfl
example : hasProgram toldPrivate [0] = true := rfl

/-! ## Every role that a step names is a role of the description -/

example : project (over [.own 5 (.compute unit (.tuple []))] [3, 2, 1]) [0] =
    .error (.noRole 5) := rfl
example : project (over [.sendTo 0 2 field 1] [3, 2, 1]) [0] = .error (.noRole 2) := rfl
example : project schnorr [7] = .error (.noRole 7) := rfl

/-! ## A branch that not everyone takes is of its roles alone

The program of a role that does not take the branch leaves the branch out. A step in it that
concerned that role, or the transcript, would be lost. -/

/-- The prover branches on a value of its own; `inside` is the second arm. -/
def branching (inside : List Step) : Description :=
  over [
    .own 0 (.compute .bool (.boolean true)),
    .branch (.roles [0]) .boolean 0 [] [.mk [] [], .mk inside []]] [3, 2, 1]

-- Its own steps: every set of roles has a program, and the verifier's has no branch.
example : [[], [0], [1], [0, 1]].all (hasProgram (branching [.own 0 (.compute unit (.tuple []))])) =
    true := by decide
example : ofProgram (branching [.own 0 (.compute unit (.tuple []))]) [1]
    (fun program => match program.body with | .mk statements _ => statements.length) =
      some 3 := by decide

-- Something said in public, a coin, a told check, a computation of every role, a private send
-- to a role outside: no set of roles has a program, the roles of the branch among them, and
-- there is no decision.
example : ([[.send 0 field 2], [.coin 1 field], [.tell 0 [] [3]],
    [.shared (.compute unit (.tuple []))], [.sendTo 0 1 field 2]] : List (List Step)).all (fun inside =>
      [[], [0], [1], [0, 1]].all (fun roles =>
        isError (project (branching inside) roles) .outsideBranch) &&
      isError (decision (branching inside)) .outsideBranch) = true := by decide

/-! ## A block yields a value for each place -/

-- The output claim and a result for each role.
example : project (over [] [2]) [0] = .error .results := rfl
example : project (over [] []) [0] = .error .results := rfl
example : decision (over [] []) = .error .results := rfl
example : hasProgram (over [] [2, 1, 0]) [0] = true := rfl

/-! ## What a description must be does not depend on the set of roles

Who holds what a block yields, and how many values a block yields, are of the description. So
every set of roles and the decision give the same error. -/

/-- Whether no set of roles has a program and there is no decision, each for this reason. -/
def nowhere (description : Description) (expected : ProjectError) : Bool :=
  [[], [0], [1], [0, 1]].all (fun roles => isError (project description roles) expected) &&
    isError (decision description) expected

/-- The prover branches on a value of its own, and the branch yields a value. -/
def yielding (holders : Holders) (first second : List Nat) : Description :=
  over [
    .own 0 (.compute .bool (.boolean true)),
    .branch (.roles [0]) .boolean 0 [⟨holders, .bool⟩] [.mk [] first, .mk [] second]] [4, 3, 2]

-- What the prover's branch yields is the prover's.
example : [[], [0], [1], [0, 1]].all (hasProgram (yielding (.roles [0]) [0] [0])) = true := by
  decide
-- A value that a branch yields is held by roles that take the branch: the verifier's program
-- leaves the branch out, so it has no such value.
example : nowhere (yielding (.roles [1]) [0] [0]) .outsideBranch = true := by decide
example : nowhere (yielding (.roles [0, 1]) [0] [0]) .outsideBranch = true := by decide
example : nowhere (yielding .everyone [0] [0]) .outsideBranch = true := by decide
-- Each arm yields a value for each result of its branch.
example : nowhere (yielding (.roles [0]) [] [0, 0]) .results = true := by decide

-- A branch is among roles, and a value is held by a role: at least one.
example : nowhere (over [.branch (.roles []) .boolean 9 [] [.mk [] [], .mk [] []]] [2, 1, 0])
    .noHolder = true := by decide
example : nowhere (yielding (.roles []) [0] [0]) .noHolder = true := by decide
example : nowhere (over [.loop (.literal 2) [⟨.roles [], .bool, 9⟩] [] (.mk [] [0])] [4, 3, 2])
    .noHolder = true := by decide
-- The body of a loop yields the next value of each value it carries.
example : nowhere (over [.loop (.literal 2) [⟨.roles [0], field, 1⟩] [] (.mk [] [])] [4, 3, 2])
    .results = true := by decide

-- The body of a description yields the output claim and a result for each role; the decision
-- reads the first only, and is refused with the programs.
example : nowhere (over [] [2]) .results = true := by decide
example : nowhere (over [] [2, 1, 0, 0]) .results = true := by decide

/-! ## A program has no package

A step holds no statement, so no program of a description runs a body under a package. -/

example :
    ((project { schnorr with packages := [⟨0, [], unit, [], ⟨[], []⟩⟩] } [0]).map (·.packages.length),
      (decision { schnorr with packages := [⟨0, [], unit, [], ⟨[], []⟩⟩] }).map (·.packages.length)) =
      (.ok 0, .ok 0) := rfl

/-! ## A call is of a description that is called, with a player for each of its roles -/

example : project { watched with protocols := [] } [0] = .error (.call 0) := rfl
example : decision { watched with protocols := [] } = .error (.call 0) := rfl
example :
    project { watched with
      body := .mk [.invoke 0 [] [0] 3 [2] unit [unit] transcript] [1, 0, 3, 4] } [0] =
      .error (.call 0) := rfl

end

end QuodTests.Description.Refused
