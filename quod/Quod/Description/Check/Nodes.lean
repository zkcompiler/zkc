module

public import Quod.Description.Typing
import Quod.Datum.Check.Mentions

/-!
# The nodes of a description, read from its steps

Typing checks the steps of a description and gives each its node. What the node adds to the step is
written in the step: the type of what it binds, who holds that, and what the step puts on the wire.
So the nodes are read from the steps alone (`Description.nodes`), and of a description that types
they are those of its layout (`Description.body_of_layout`). A proof that goes from node to node
evaluates these, one step at a time and with no check.
-/

namespace Quod.Datum

@[expose] public section

/-- The type of the value that an action binds. -/
def Action.type : Action → Ty
  | .compute type _ | .call type _ _ _ => type

mutual

/-- The node of a step. -/
def Step.node : Step → LayoutNode
  | step@(.own role action) => .node step [⟨.roles [role], action.type⟩] [] []
  | step@(.perform role type _ _ _) => .node step [⟨.roles [role], type⟩] [] []
  | step@(.shared action) => .node step [⟨.everyone, action.type⟩] [] []
  | step@(.send _ type _) => .node step [⟨.everyone, type⟩] [type] []
  | step@(.sendTo sender receiver type _) =>
    .node step [⟨.roles [sender, receiver], type⟩] [] []
  | step@(.sendOracle _ kind statics _) =>
    let handle : Ty := .handle kind statics.naturals statics.families
    .node step [⟨.everyone, handle⟩] [handle] []
  | step@(.coin _ type) => .node step [⟨.everyone, type⟩] [type] []
  | step@(.tell _ _ _) => .node step [] [] []
  | step@(.branch roles _ _ results arms) =>
    let blocks := Protocol.blocks arms
    let wire : List Ty := match roles with
      | .everyone => [.variant (blocks.map LayoutBlock.transcript)]
      | .roles _ => []
    .node step results.reverse wire blocks
  | step@(.loop bound carried _ (.mk steps positions)) =>
    let nodes := Step.nodes steps
    let round : Ty := .tuple (LayoutNode.wires nodes)
    .node step (⟨.everyone, .sequence round bound⟩ ::
      (carried.map fun value =>
         (⟨value.holders, value.type.atRound bound (.literal 0)⟩ : Bound)).reverse)
      [.sequence round bound] [.mk nodes positions]
  | step@(.invoke _ _ players _ _ output results transcript) =>
    .node step ((players.zip results).reverse.map (fun (player, result) =>
      (⟨.roles [player], result⟩ : Bound)) ++ [⟨.everyone, output⟩, ⟨.everyone, transcript⟩])
      [transcript] []
termination_by structural step => step

/-- The nodes of steps in order. -/
def Step.nodes : List Step → List LayoutNode
  | [] => []
  | step :: rest => step.node :: Step.nodes rest
termination_by structural steps => steps

/-- The layouts of the arms of a branch. -/
def Protocol.blocks : List Protocol → List LayoutBlock
  | [] => []
  | .mk steps positions :: rest => .mk (Step.nodes steps) positions :: Protocol.blocks rest
termination_by structural arms => arms

end

/-- The nodes of a description. -/
def Description.nodes (description : Description) : List LayoutNode :=
  match description.body with
  | .mk steps _ => Step.nodes steps

/-- The position of the output among the values after the last step of a description. -/
def Description.outputAt (description : Description) : Nat :=
  match description.body with
  | .mk _ positions => positions.headD 0

/-- The positions of the results of the roles there. -/
def Description.resultsAt (description : Description) : List Nat :=
  match description.body with
  | .mk _ positions => positions.tail

/-! ## They are those of typing -/

namespace Joint

variable {d : Description}

theorem holds_of_demand {holds : Bool} {why : CheckError} (passed : demand holds why = .ok ()) :
    holds = true := by
  cases holds with
  | true => rfl
  | false => nomatch passed

/-- An action binds one value, of its type. -/
theorem of_action {indices : Nat} {context after : List Bound} {readers : Holders}
    {effects : Interface} {task : Action}
    (passed : action d indices context readers effects task = .ok after) :
    after.take 1 = [⟨readers, task.type⟩] := by
  cases task with
  | compute type value =>
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | call type slot naturals arguments =>
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl

/-- A call binds the result of each player, the output and the transcript. -/
theorem of_invoke {indices : Nat} {context after : List Bound} {protocol : Nat}
    {naturals : List Size} {players : List Nat} {claim : Nat} {witnesses : List Nat} {output : Ty}
    {results : List Ty} {transcript : Ty}
    (passed : invoke d indices context protocol naturals players claim witnesses output results
      transcript = .ok after) :
    after.take (results.length + 2) =
      (players.zip results).reverse.map (fun (player, result) =>
        (⟨.roles [player], result⟩ : Bound)) ++ [⟨.everyone, output⟩, ⟨.everyone, transcript⟩] := by
  unfold invoke at passed
  split at passed
  next =>
    obtain ⟨_, lengths, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    have many := holds_of_demand lengths
    simp only [Bool.and_eq_true, beq_iff_eq] at many
    have long : ((players.zip results).reverse.map (fun (player, result) =>
        (⟨.roles [player], result⟩ : Bound))).length = results.length := by
      simp [many.2]
    rw [show ∀ (first : List Bound) (one two : Bound) (rest : List Bound),
      first ++ one :: two :: rest = (first ++ [one, two]) ++ rest from by simp]
    exact List.take_left' (by rw [List.length_append, long]; rfl)
  next => nomatch passed

mutual

theorem node_of_checkStep {allowed : Holders} {indices : Nat} : (step : Step) →
    {context : List Bound} → {node : LayoutNode} →
      checkStep d allowed indices step context = .ok node → node = step.node
  | .own _ _, _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, acts, passed⟩ := Check.of_bind passed
    cases passed
    rw [of_action acts, Step.node]
  | .shared _, _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, acts, passed⟩ := Check.of_bind passed
    cases passed
    rw [of_action acts, Step.node]
  | .perform .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .send .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .sendTo .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .sendOracle .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .coin .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .tell .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .branch roles form subject results arms, _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    dsimp only at passed
    split at passed
    next =>
      obtain ⟨_, _, passed⟩ := Check.of_bind passed
      obtain ⟨_, inside, passed⟩ := Check.of_bind passed
      cases passed
      rw [blocks_of_checkArms arms inside]
      cases roles <;> rfl
    next => nomatch passed
  | .loop bound carried over (.mk steps _), _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, inside, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rw [nodes_of_checkSteps steps inside, Step.node]
  | .invoke .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, calls, passed⟩ := Check.of_bind passed
    cases passed
    rw [of_invoke calls, Step.node]
termination_by structural step => step

theorem nodes_of_checkSteps {allowed : Holders} {indices : Nat} : (steps : List Step) →
    {context : List Bound} → {result : List LayoutNode × List Bound} →
      checkSteps d allowed indices steps context = .ok result → result.1 = Step.nodes steps
  | [], _, _, passed => by cases passed; rfl
  | step :: rest, _, _, passed => by
    obtain ⟨_, first, passed⟩ := Check.of_bind passed
    obtain ⟨_, others, passed⟩ := Check.of_bind passed
    cases passed
    rw [Step.nodes, ← node_of_checkStep step first, ← nodes_of_checkSteps rest others]
termination_by structural steps => steps

theorem blocks_of_checkArms {roles : Holders} {indices : Nat} {results : List Bound}
    {context : List Bound} : (arms : List Protocol) → {payloads : List (Option Ty)} →
      {blocks : List LayoutBlock} →
        checkArms d roles indices results context arms payloads = .ok blocks →
          blocks = Protocol.blocks arms
  | [], [], _, passed => by cases passed; rfl
  | [], _ :: _, _, passed => nomatch passed
  | .mk .. :: _, [], _, passed => nomatch passed
  | .mk steps _ :: rest, _ :: _, _, passed => by
    obtain ⟨_, inside, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, others, passed⟩ := Check.of_bind passed
    cases passed
    rw [Protocol.blocks, nodes_of_checkSteps steps inside, blocks_of_checkArms rest others]
termination_by structural arms => arms

end

end Joint

/-- **The layout of a description that types has these nodes**, and yields the output and the
results at these positions. -/
theorem Description.body_of_layout {description : Description} {layout : Layout}
    (typed : description.layout = .ok layout) :
    layout.body = .mk description.nodes (description.outputAt :: description.resultsAt) := by
  unfold Description.layout at typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  dsimp only at typed
  split at typed
  next steps positions body =>
    obtain ⟨_, inside, typed⟩ := Check.of_bind typed
    split at typed
    next => nomatch typed
    next =>
      obtain ⟨_, _, typed⟩ := Check.of_bind typed
      obtain ⟨_, _, typed⟩ := Check.of_bind typed
      obtain ⟨_, _, typed⟩ := Check.of_bind typed
      obtain ⟨_, _, typed⟩ := Check.of_bind typed
      cases typed
      simp only [Description.nodes, Description.outputAt, Description.resultsAt, body,
        Joint.nodes_of_checkSteps steps inside, List.headD_cons, List.tail_cons]

end

end Quod.Datum
