module

public import Quod.Description.Check.Nodes
import QuodTests.Description.Calls
import QuodTests.Description.Folding
import QuodTests.Description.Refused
import QuodTests.Description.Sumcheck
import QuodTests.Support.KernelRfl

/-!
# The nodes of a description, read from its steps

The nodes of a description that types are those of its layout, and so are the positions of its
output and results. That is the theorem for one that sends, draws, commits and is told a check,
whose layout is written out in its own test. For descriptions with the other kinds of step the two
sides are computed. The nodes of a branch and of a loop have those of their blocks inside.

That the description types is asked: one whose step says another type than its value has gives a
node and has no layout.
-/

namespace QuodTests.Description.Nodes

open Quod.Datum

/-- Where a description sends, draws, commits and is told a check. -/
example : Folding.layout.body = .mk Folding.folding.nodes
    (Folding.folding.outputAt :: Folding.folding.resultsAt) :=
  Description.body_of_layout (show Folding.folding.layout = .ok Folding.layout by kernel_rfl)

/-- What is read from the steps of a description and from the positions at their end. -/
def read (description : Description) : Except CheckError LayoutBlock :=
  .ok (.mk description.nodes (description.outputAt :: description.resultsAt))

/-- Where a description calls others, twice with two players and once with one player for two
roles; the output and the results are at three positions. -/
example : Calls.parent.layout.map (·.body) = read Calls.parent := by kernel_rfl

/-- Where a role performs an operation of its own. -/
example : Thread.schnorr.layout.map (·.body) = read Thread.schnorr := by kernel_rfl

/-- Where one role sends to two others apart. -/
example : (Thread.delivery true).layout.map (·.body) = read (Thread.delivery true) := by kernel_rfl

/-- Where a branch of everyone yields a value of everyone and a value of one role. -/
example : Thread.outer.layout.map (·.body) = read Thread.outer := by kernel_rfl

/-- Where one role takes a branch alone, which yields a value to it. -/
example : (Refused.yielding (.roles [0]) [0] [0]).layout.map (·.body) =
    read (Refused.yielding (.roles [0]) [0] [0]) := by
  kernel_rfl

/-- Where a loop carries a value of everyone and a value of one role whose type goes with the
round. -/
example : (Sumcheck.sumcheck .queries).layout.map (·.body) = read (Sumcheck.sumcheck .queries) := by
  kernel_rfl

/-- A loop binds the wire of its rounds and the values that it carries, and has its round inside. -/
example (over : List Nat) :
    (Step.loop (.literal 3) [⟨.everyone, .bool, 0⟩] over (.mk [.send 0 .nat 1] [0])).node =
      .node (.loop (.literal 3) [⟨.everyone, .bool, 0⟩] over (.mk [.send 0 .nat 1] [0]))
        [⟨.everyone, .sequence (.tuple [.nat]) (.literal 3)⟩, ⟨.everyone, .bool⟩]
        [.sequence (.tuple [.nat]) (.literal 3)]
        [.mk [.node (.send 0 .nat 1) [⟨.everyone, .nat⟩] [.nat] []] [0]] :=
  rfl

/-- A branch of everyone puts the wire of the arm that is taken on the wire, and has every arm
inside. -/
example : (Step.branch .everyone .boolean 0 [] [.mk [.send 0 .nat 1] [], .mk [] []]).node =
    .node (.branch .everyone .boolean 0 [] [.mk [.send 0 .nat 1] [], .mk [] []]) []
      [.variant [.tuple [.nat], .tuple []]]
      [.mk [.node (.send 0 .nat 1) [⟨.everyone, .nat⟩] [.nat] []] [], .mk [] []] :=
  rfl

/-- A branch of some roles puts nothing there. -/
example : (Step.branch (.roles [1]) .boolean 0 [] [.mk [] [], .mk [] []]).node =
    .node (.branch (.roles [1]) .boolean 0 [] [.mk [] [], .mk [] []]) [] []
      [.mk [] [], .mk [] []] :=
  rfl

/-- A description whose one step says that a Boolean is a natural. -/
def ill : Description :=
  { Calls.parent with body := .mk [.shared (.compute .nat (.boolean true))] [0, 0, 0] }

/-- It has a node and no layout. -/
example : ill.layout.toOption.isNone = true ∧ ill.nodes.length = 1 :=
  ⟨by kernel_rfl, rfl⟩

end QuodTests.Description.Nodes
