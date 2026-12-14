module

meta import QuodTests.Description.Calls

/-!
Inspect the emitted code and the list of children for the same source at each group.
-/

namespace QuodTests.Description.Projection

open Quod.Datum QuodTests.Description.Calls

meta section

/-- Use a child inside both arms, then inside a loop, then once more outside. Include an
ordinary slot so the first generated slot is 1. The final site uses the original claim. -/
def nested (bound : Size) : Description :=
  let callee := { (child true).signature with claim := .bool, output := .bool }
  let callAt := fun n players witnesses =>
    Step.invoke 0 [n] players 2 witnesses .bool [.bool, .bool] message
  let arm := Ty.tuple [message]
  { parent with
    protocols := [callee]
    slots := [⟨0, [.bool], .bool, quiet⟩]
    signature := ⟨0, [sender, sender], .bool, .bool,
      .tuple [.variant [arm, arm], .sequence arm bound, message], quiet⟩
    body := .mk [
      .tell 0 [] [2],
      .branch .everyone .boolean 2 [] [
        .mk [callAt two [0, 1] [1, 0]] [],
        .mk [callAt three [1, 0] [0, 1]] []],
      .loop bound [] [] (.mk [callAt (.index 0) [0, 0] [1, 1]] []),
      .invoke 0 [bound] [1, 1] 3 [1, 1] .bool [.bool, .bool] message] [2, 6, 0] }

def usable (d : Description) : Bool :=
  passed d.check && requests.all fun request =>
    match request.generate d with
    | .error _ => false
    | .ok result => passed result.code.check

#guard [parent, nested (.literal 0), nested two].all usable
#guard (readAfterCall 2).check = .ok ()
#guard (readAfterCall 3).check = .ok ()
#guard (readAfterCall 0).typed = .error (.role "a value that the role does not hold")

def oneCall (step : Step) : Description :=
  { readAfterCall 2 with body := .mk [step] [1, 0] }

#guard (oneCall (.invoke 0 [] [0] 1 [0] .bool [.bool] message)).check = .ok ()
#guard (oneCall (.invoke 1 [] [0] 1 [0] .bool [.bool] message)).typed =
  .error (.scope "called description")
#guard (oneCall (.invoke 0 [] [1] 1 [0] .bool [.bool] message)).typed =
  .error (.role "no such role")
#guard (oneCall (.invoke 0 [] [0] 1 [] .bool [.bool] message)).typed =
  .error (.scope "called description")
#guard (oneCall (.invoke 0 [] [0] 1 [0] .bool [] message)).typed =
  .error (.scope "called description")
#guard (oneCall (.invoke 0 [] [0] 1 [0] .bool [.bool] Core.unit)).typed =
  .error (.type "result")
#guard decision (oneCall (.invoke 1 [] [0] 1 [0] .bool [.bool] message)) matches
  .error (.untyped (.scope "called description"))

def selected (request : Request) :=
  (request.generate parent).toOption.map fun result => result.children.map (·.request)

#guard selected (.live [0]) = some [.live [0], .live [1], .live [0, 1]]
#guard selected (.live [1]) = some [.live [1], .live [0], .live []]
#guard selected (.live []) = some [.live [], .live [], .live []]
#guard selected .decide = some [.decide, .decide, .decide]
#guard selected (.live [1, 0, 1]) = some [.live [0, 1], .live [0, 1], .live [0, 1]]
#guard match (Request.live [1, 3, 2]).generate parent with
  | .error (.noRole 3) => true
  | _ => false

-- Inspect the generated instructions independently, including all branch and loop bodies.
mutual
def instructionCalls : Statement → List (Nat × List Size)
  | .call _ slot ns _ => [(slot, ns)]
  | .branch _ _ _ arms => armCalls arms
  | .loop _ _ _ _ _ _ body => calls body
  | _ => []
termination_by structural statement => statement

def blockCalls : List Statement → List (Nat × List Size)
  | [] => []
  | step :: rest => instructionCalls step ++ blockCalls rest
termination_by structural steps => steps

def calls : Body → List (Nat × List Size)
  | .mk steps _ => blockCalls steps
termination_by structural body => body

def armCalls : List Body → List (Nat × List Size)
  | [] => []
  | arm :: rest => calls arm ++ armCalls rest
termination_by structural arms => arms
end

def ordered (bound : Size) (request : Request) : Bool := Id.run do
  let .ok result := request.generate (nested bound) | return false
  let sites : List CallSite := [⟨0, [two], [0, 1]⟩, ⟨0, [three], [1, 0]⟩,
    ⟨0, [.index 0], [0, 0]⟩, ⟨0, [bound], [1, 1]⟩]
  let instructions := sites.zipIdx.map fun (site, i) =>
    let extra := match request with
      | .live _ => site.players.map Size.parameter
      | .decide | .hear _ => []
    (1 + i, site.naturals ++ extra)
  let ordinary := if request == .decide then [(0, [])] else []
  return result.children.map (·.site) == sites &&
    calls result.code.body == ordinary ++ instructions && result.code.slots.length == 5

#guard requests.all (ordered (.literal 0))
#guard requests.all (ordered two)

end

end QuodTests.Description.Projection
