module

import QuodSchemesTests.SumCheck.Programs
import QuodSchemesTests.Support.PrivateCode

/-! The published verifiers of sum-check, of the tree of products and of a circuit over the line,
and the private code of their provers (`QuodSchemesTests.Unmoved`).

Sum-check is changed below its protocol too. In the round that it calls in a loop, the prover
computes the value in a step, in a branch of its own, or in a definition that the prover alone calls
and that comes before the others in the slots of the round. And the loop carries the value from
round to round for the prover. The verifier is the published one of each. -/

namespace QuodSchemesTests.SumCheck.PrivateCode

open Quod.Datum Demonstrandum QuodSchemesTests.SumCheck.Programs

/-- What the units that a text chooses for a scheme declare together, at blocks of one coin. -/
def declared (choices : DeploymentChoices) : Vocabulary :=
  ((QuodLibrary.catalogue.assembly choices 1).map (·.1)).getD ⟨[], [], [], []⟩

theorem table_unmoved : Unmoved Table.scheme (declared QuodSchemes.SumCheck.Table.choices)
    Table.deployment Table.verifier Table.prover := by
  decide +kernel

theorem tree_unmoved : Unmoved Tree.scheme (declared QuodSchemes.SumCheck.Tree.choices)
    Tree.deployment Tree.verifier Tree.prover := by
  decide +kernel

theorem circuit_unmoved : Unmoved Circuit.scheme (declared QuodSchemes.SumCheck.Circuit.choices)
    Circuit.deployment Circuit.verifier Circuit.prover := by
  decide +kernel

theorem circuit_at_unmoved : Unmoved CircuitAt.scheme
    (declared QuodSchemes.SumCheck.CircuitAt.choices)
    CircuitAt.deployment CircuitAt.verifier CircuitAt.prover := by
  decide +kernel

/-! ## In the round, and in the loop -/

open QuodSchemes.SumCheck (Round.description Round.linked SumCheck.description SumCheck.linked
  Sum.linked)

/-- A protocol with another for the one that it calls. -/
def calling (called : ResolvedDescription) : ResolvedDescription → ResolvedDescription
  | .mk code naturals sizes types slots packages _ =>
    .mk code naturals sizes types slots packages [(called, [])]

/-- The scheme with another sum-check. -/
def withProtocol (protocol : ResolvedDescription) : CheckedScheme :=
  { Table.scheme with stages := [calling protocol Sum.linked] }

/-- The scheme with another round: with definitions before those of its slots, a change of its
steps, and steps after them. -/
def withRound (more : List Step) (fillers : List Resolved := []) (change : Step → Step := id) :
    CheckedScheme :=
  withProtocol <| calling (match Round.linked with
    | .mk code naturals sizes types slots packages protocols =>
      .mk { code with
        vocabulary := noted code.vocabulary
        slots := fillers.map (·.signature) ++ code.slots
        body := match code.body with
          | .mk steps results => .mk (steps.map change ++ more) (results.map (· + more.length)) }
        naturals sizes types (fillers.map (·, []) ++ slots) packages protocols) SumCheck.linked

/-- A step of the round in which the prover computes the value. -/
def inStep : CheckedScheme := withRound [.own 0 newNote]

/-- A branch of the prover in the round, each arm of which computes the value. -/
def inBranch : CheckedScheme :=
  let arm := Protocol.mk [.own 0 newNote] [0]
  withRound [.own 0 (.compute .bool (.boolean true)),
    .branch (.roles [0]) .boolean 0 [⟨.roles [0], .primitive noteType.key⟩] [arm, arm]]

/-- A definition that computes the value. -/
def noting : Resolved :=
  .mk { vocabulary := noted ⟨[], [], [], []⟩
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [], .primitive noteType.key, ⟨[], []⟩⟩
        body := .mk [.compute (.primitive noteType.key) (.function note.key ⟨[], []⟩ [])] 0 }
    0 [] [] [] []

/-- An action where the definition that it calls is one slot later. -/
def later : Action → Action
  | .call type slot naturals arguments => .call type (slot + 1) naturals arguments
  | action => action

/-- The definition in the first slot of the round, before the others: the prover alone calls it. -/
def inSlot : CheckedScheme :=
  withRound [.own 0 (.call (.primitive noteType.key) 0 [] [])] [noting] fun
    | .own role action => .own role (later action)
    | .shared action => .shared (later action)
    | .tell slot naturals arguments => .tell (slot + 1) naturals arguments
    | step => step

/-- The value computed before the loop, which carries it for the prover beside the claim. A round of
the loop reads the witness of the verifier behind it. A body of another form than the text's becomes
an empty one, which is no protocol of this type. -/
def inLoop : CheckedScheme :=
  withProtocol <| match SumCheck.linked with
    | .mk code naturals sizes types slots packages protocols =>
      .mk { code with
        vocabulary := noted code.vocabulary
        body := match code.body with
          | .mk [first, second, .loop bound [claim, table] [] (.mk [halves, .invoke round lengths
              players stated [half, _] output results transcript] [next, rest]), last] yields =>
            .mk [first, second, .own 0 newNote,
              .loop bound [⟨.roles [0], .primitive noteType.key, 0⟩,
                  { claim with initial := claim.initial + 1 },
                  { table with initial := table.initial + 1 }] []
                (.mk [halves, .invoke round lengths players stated [half, 7] output results
                  transcript] [7, next, rest]), last] yields
          | _ => .mk [] [] }
        naturals sizes types slots packages protocols

theorem unmoved_below : ∀ mine ∈ [inStep, inBranch, inSlot, inLoop],
    OfProver mine (noted (declared QuodSchemes.SumCheck.Table.choices)) Table.deployment
      Table.verifier Table.prover := by
  decide +kernel

end QuodSchemesTests.SumCheck.PrivateCode
