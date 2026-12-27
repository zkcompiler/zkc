module

import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.Goal.Route
import DemonstrandumTests.Support.Sources
import Quod.Datum.Equality
import Demonstrandum.Bridge.World.Worlds

/-!
Completeness over a channel. The protocol: the verifier draws a coin and the prover says it
back, and the decision is told that the two are equal. Deployed over a channel
(`Deployment.channel`), the generated verifier takes no proof: it hears, draws and decides, and the
template of completeness runs it against the generated prover by the run of two sides. Where the
proof is the transcript (`Deployment.transcript`), the verifier would draw a coin that no proof can
answer: that deployment makes no verifier of it, so the template gives no game.

The generated programs are written out and decided to be what projection gives. Their meanings
are processes written by hand, and the run of the two sides is stepped: the verifier draws the
coin, the prover gets it and says it, and the verifier accepts. The model's services then draw
the coin and say it on the wire, so the honest run accepts at every tag, no player wins the
game of completeness, and the goal's statement holds at the model, though the model does not
cover the goal. The same steps refute a prover that says the negation of the coin: every run
with it ends with a rejection.
-/

namespace DemonstrandumTests.Statement.Channel

open Demonstrandum Quod.Datum DemonstrandumTests.Sources OracleSpec OracleComp

def library : Library vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := []
  readers := ReadersAligned.empty rfl
  formats := DemonstrandumTests.unwritten _
  supplied := rfl

def install : Assembly vocabulary :=
  ⟨library, ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?])⟩, []⟩

/-- The verifier draws a coin, the prover says it back, and the decision is told that the two
are equal. -/
def echoCoin : Description :=
  described [prover, verifier] unit (.tuple [.bool, .bool])
    [.coin 1 .bool, .send 0 .bool 0, .tell 0 [] [1, 0], .shared (.compute unit (.tuple []))]
    [0, 0, 0] (slots := [equal.signature])

/-- `echoCoin` linked with its check. -/
def echoLinked : ResolvedDescription :=
  .mk echoCoin 0 [] [] [(.mk equal 0 [] [] [] [], [])] [] []

/-- Every claim is related to every witness. -/
def everything : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, [unit, unit], .bool, ⟨[], []⟩⟩,
        body := .mk [.compute .bool (.boolean true)] 0 } 0 [] [] [] []

def completeGoal : Goal Resolved :=
  ⟨Property.completeness, none, [], .ratio (.literal 0) (.literal 1)⟩

/-- The scheme of the protocol. -/
def echoing : CheckedScheme := ⟨[echoLinked], everything, [], [completeGoal]⟩

def first : Fin echoing.goals.length := ⟨0, Nat.zero_lt_one⟩

example : echoing.admitted vocabulary .channel = true := by decide +kernel
-- Over a channel the verifier takes a tag and the claim, and no proof: the convention offline
-- refuses it, and the convention over a channel gives the claim and the witness.
example : (echoing.inputs vocabulary .channel).isNone = true := by decide +kernel
example : (echoing.proverInputs vocabulary .channel).isNone = true := by
  decide +kernel
example : echoing.channelInputs vocabulary .channel = some (.tuple [], .tuple []) := by
  decide +kernel
example : echoing.sides = some ([1], [0]) := by decide +kernel
-- Admission takes a deployment at its word for the coins that the hearer draws: a block of one coin
-- is above a capacity of none, and a coin that is not decoded is not drawn.
example : echoing.needs = some (1, [.bool]) := by decide +kernel
example : echoing.admitted vocabulary { Deployment.channel with capacity := some 1 } = true := by
  decide +kernel
example : echoing.admitted vocabulary { Deployment.channel with capacity := some 0 } = false := by
  decide +kernel
example : echoing.admitted vocabulary { Deployment.channel with decodes := fun _ => false } =
    false := by decide +kernel
-- Coverage asks the verifier to run alone in the model's world, which does not answer what it
-- hears: a goal over a channel is not covered.
example : install.model.covers .channel echoing first = false := by decide +kernel

/-! ## The generated programs, written out

Projection of `echoCoin` gives the programs written out here, each decided to be what
projection gives: the verifier's program draws the coin, hears the echo and gives the two as
the transcript, and the hearer calls it at the claim and gives its transcript; the decision
takes them out of the transcript, tells the check that they are equal and rejects where it
fails; the prover's program gets the public coin and says it. -/

/-- What the program of a group of one role gives: the transcript, the output and the role's
result. -/
abbrev given : Ty := .tuple [.tuple [.bool, .bool], unit, .tuple [unit]]

def listener : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [unit, unit], given, ⟨[Core.coin.key, Core.receive.key], []⟩⟩
  body := .mk [
    .op .bool Core.coin.key ⟨[], [.bool]⟩ [],
    .op .bool Core.receive.key ⟨[], [.bool]⟩ [],
    .compute unit (.tuple []),
    .compute (.tuple [.bool, .bool]) (.tuple [2, 1]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute given (.tuple [1, 2, 0])] 0

def hearer : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [listener.signature]
  packages := []
  signature := ⟨0, [unit], .tuple [.bool, .bool], ⟨[Core.coin.key, Core.receive.key], []⟩⟩
  body := .mk [
    .compute unit (.tuple []),
    .call given 0 [.literal 0, .literal 1] [1, 0],
    .compute (.tuple [.bool, .bool]) (.project 0 0)] 0

def decision : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [equal.signature]
  packages := []
  signature := ⟨0, [unit, .tuple [.bool, .bool]], unit, ⟨[], []⟩⟩
  body := .mk [
    .compute .bool (.project 0 0),
    .compute .bool (.project 1 1),
    .call .bool 0 [] [1, 0],
    .branch unit .boolean 0 [
      .mk [.exit .reject, .branch unit .variant 0 []] 0,
      .mk [.compute unit (.tuple [])] 0],
    .compute unit (.tuple [])] 0

def speaker : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [unit, unit], given, ⟨[Core.send.key, Core.getCoin.key], []⟩⟩
  body := .mk [
    .op .bool Core.getCoin.key ⟨[], [.bool]⟩ [],
    .op unit Core.send.key ⟨[], [.bool]⟩ [0],
    .compute unit (.tuple []),
    .compute (.tuple [.bool, .bool]) (.tuple [2, 2]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute given (.tuple [1, 2, 0])] 0

def linkedEqual : Resolved := .mk equal 0 [] [] [] []
def linkedListener : Resolved := .mk listener 0 [] [] [] []
def linkedHearer : Resolved := .mk hearer 0 [] [] [(linkedListener, [])] []
def linkedDecision : Resolved := .mk decision 0 [] [] [(linkedEqual, [])] []
def linkedSpeaker : Resolved := .mk speaker 0 [] [] [] []

/-- The verifier over the channel: the hearer, then the decision. -/
def verify : Resolved := Deployment.channelVerifier linkedHearer linkedDecision

/-- The prover: of a tag, the claim and the witness, the transcript of the prover's program at
the addresses of the two roles. -/
def proveCode : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [speaker.signature]
  packages := []
  signature := ⟨0, [.bytes, unit, unit], .tuple [.bool, .bool], speaker.signature.interface⟩
  body := .mk [
    .call given 0 [.literal 0, .literal 1] [1, 0],
    .compute (.tuple [.bool, .bool]) (.project 0 0)] 0

def prove : Resolved := .mk proveCode 0 [] [] [(linkedSpeaker, [])] []

theorem listener_generated :
    echoLinked.roleProgram? vocabulary (.live [1]) = some linkedListener := by decide +kernel

theorem hearer_generated : echoLinked.hearer? vocabulary = some linkedHearer := by
  decide +kernel

theorem decision_generated : echoLinked.roleProgram? vocabulary .decide = some linkedDecision := by
  decide +kernel

theorem speaker_generated : echoLinked.roleProgram? vocabulary (.live [0]) = some linkedSpeaker := by
  decide +kernel

theorem verifier_generated : echoing.verifier vocabulary .channel = some verify := by
  decide +kernel

theorem prover_generated : echoing.prover vocabulary .channel = some prove := by
  decide +kernel

/-- The template of completeness reads that the deployment is over a channel, and runs the two
programs against each other. -/
theorem played (budget : Budget) :
    completeness.play .channel install.model echoing none budget =
      some (install.model.completeOverChannel verify prove everything [] [1] [0] (.tuple [])
        (.tuple [])) := by
  simp only [Template.play, completeness, Option.isSome_none, Bool.false_eq_true, ite_false,
    show Deployment.channel.overChannel = true from rfl, ite_true]
  rw [show echoing.channelInputs vocabulary .channel = some (.tuple [], .tuple []) by
      decide +kernel,
    verifier_generated, prover_generated,
    show echoing.sides = some ([1], [0]) by decide +kernel]
  rfl

-- The control: where the proof is the transcript, the verifier would draw a coin that a proof
-- cannot carry, so the deployment makes no verifier and the template no game; the goal is not
-- covered.
example : (echoing.verifier vocabulary .transcript).isNone = true := by decide +kernel
example (budget : Budget) :
    completeness.play .transcript install.model echoing none budget = none :=
  completeness_of_refused install.model _ (by decide +kernel) (by decide +kernel) none budget
example : install.model.covers .transcript echoing first = false := by decide +kernel

/-! ## The honest run over the channel -/

abbrev I : Interpretation vocabulary := install.model.interpretation

def draw : Operation I := ⟨Core.coin, [], [.bool], rfl, ()⟩
def hear : Operation I := ⟨Core.receive, [], [.bool], rfl, ()⟩
def getCoin : Operation I := ⟨Core.getCoin, [], [.bool], rfl, ()⟩
def say (value : Bool) : Operation I := ⟨Core.send, [], [.bool], rfl, (value, ())⟩

/-- The verifier, written by hand: it draws a coin, hears a bit, and accepts where the two are
equal. -/
def verifier : Process I (Val I.carrier) := do
  let coin : Bool ← perform draw
  let echoed : Bool ← perform hear
  if coin == echoed then pure (.tuple []) else exit .reject

/-- The prover, written by hand: it gets the public coin, says it, and gives the transcript. -/
def speaking : Process I (Val I.carrier) := do
  let coin : Bool ← perform getCoin
  let _ : Unit ← perform (say coin)
  pure (.tuple [.bool coin, .bool coin])

theorem meaning_prove (tag : ByteArray) :
    meaning I prove [] [.bytes tag, .tuple [], .tuple []] = speaking := rfl

theorem meaning_verify (tag : ByteArray) :
    meaning I verify [] [.bytes tag, .tuple []] = verifier := by
  show PFunctor.FreeM.liftBind _ _ = PFunctor.FreeM.liftBind _ _
  refine congrArg (PFunctor.FreeM.liftBind _) (funext fun coin => ?_)
  show PFunctor.FreeM.liftBind _ _ = PFunctor.FreeM.liftBind _ _
  refine congrArg (PFunctor.FreeM.liftBind _) (funext fun echoed => ?_)
  cases coin <;> cases echoed
  all_goals first
    | rfl
    | (show PFunctor.FreeM.liftBind _ _ = PFunctor.FreeM.liftBind _ _
       exact congrArg (PFunctor.FreeM.liftBind _) (funext fun impossible => nomatch impossible))

/-- **The run of the two sides**: the verifier draws the coin, the prover gets it as public and
says it, the verifier hears what it says, and the run says it on the wire; the verifier accepts
and the prover gives the transcript. -/
theorem linked :
    link [1] [0] verifier speaking = (do
      let coin : Bool ← perform draw
      let _ : Unit ← perform (say coin)
      pure (.tuple [], .tuple [.bool coin, .bool coin])) := by
  show PFunctor.FreeM.liftBind _ _ = PFunctor.FreeM.liftBind _ _
  refine congrArg (PFunctor.FreeM.liftBind _) (funext fun coin => ?_)
  show PFunctor.FreeM.liftBind _ _ = PFunctor.FreeM.liftBind _ _
  refine congrArg (PFunctor.FreeM.liftBind _) (funext fun said => ?_)
  cases coin <;> rfl

/-- What the services do in the honest run: they draw the coin and say it on the wire, and the
run ends with the verifier's acceptance and the prover's transcript. -/
theorem drawn : within install.model.serviceKeys draw = true := rfl
theorem said (coin : Bool) : within install.model.serviceKeys (say coin) = true := rfl

noncomputable def served :
    StateT install.model.world.State ProbComp (Except Ending (Val I.carrier × Val I.carrier)) := do
  let coin ← (Execution.withTable install.model.services).handler ⟨draw, drawn⟩
  let _ ← (Execution.withTable install.model.services).handler ⟨say coin, said coin⟩
  pure (.ok (.tuple [], .tuple [.bool coin, .bool coin]))

/-- **The honest run over the channel**, at every tag, stepped by the run lemmas. -/
theorem honest_run (tag : ByteArray) :
    Execution.run install.model.services
        (link [1] [0] (meaning I verify [] [.bytes tag, .tuple []])
          (meaning I prove [] [.bytes tag, .tuple [], .tuple []])) = served := by
  rw [meaning_verify, meaning_prove, linked]
  erw [Execution.run_service_bind install.model.services draw rfl drawn]
  refine bind_congr fun coin => ?_
  erw [Execution.run_service_bind install.model.services (say coin) rfl (said coin)]
  rfl

/-- Every run that the services give ends with the verifier's acceptance. -/
theorem served_accepts (state : install.model.world.State) :
    ∀ ended ∈ support (served.run state), accepts ended.1 = true := by
  intro ended mem
  unfold served at mem
  erw [StateT.run_bind, mem_support_bind_iff] at mem
  obtain ⟨⟨coin, drawnState⟩, -, mem⟩ := mem
  erw [StateT.run_bind, mem_support_bind_iff] at mem
  obtain ⟨⟨_, saidState⟩, -, mem⟩ := mem
  erw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at mem
  subst mem
  rfl

/-- **The honest run over the channel accepts**, at every tag, claim and witness. -/
theorem honest (tag : ByteArray) (claim witness : El I.carrier (.tuple [])) :
    install.model.honestOverChannel verify prove [] [1] [0] (encode I.carrier .bytes tag)
        (encode I.carrier (.tuple []) claim) (encode I.carrier (.tuple []) witness) =
      accepts <$> served := by
  show accepts <$> Execution.run install.model.services
    (link [1] [0] (meaning I verify [] [.bytes tag, .tuple []])
      (meaning I prove [] [.bytes tag, .tuple [], .tuple []])) = _
  rw [honest_run]
  rfl

/-- **Completeness over the channel at `echoCoin`**: no player wins the game, whatever tag,
claim and witness it gives. -/
theorem complete (player : (install.model.completeOverChannel verify prove everything [] [1] [0]
    (.tuple []) (.tuple [])).Player) :
    (install.model.completeOverChannel verify prove everything [] [1] [0] (.tuple [])
      (.tuple [])).advantage player = 0 := by
  simp only [Model.completeOverChannel, Model.search, Game.search, play, tsub_zero]
  erw [StateT.run'_eq, StateT.run_bind, StateT.run_pure, pure_bind]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun won mem winning => ?_
  erw [StateT.run_bind, map_bind, mem_support_bind_iff] at mem
  obtain ⟨⟨⟨tag, claim, witness, ⟨⟩⟩, state⟩, -, mem⟩ := mem
  dsimp only at mem
  rw [honest tag claim witness] at mem
  erw [StateT.run_bind, map_bind, mem_support_bind_iff] at mem
  obtain ⟨⟨accepted, after⟩, ran, mem⟩ := mem
  erw [StateT.run_map, support_map] at ran
  obtain ⟨ended, ranServed, same⟩ := ran
  obtain rfl : accepted = true := by
    rw [← served_accepts state ended ranServed]
    exact (congrArg Prod.fst same).symm
  erw [StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at mem
  subst mem
  simp at winning

/-- **The goal of completeness over the channel holds** at the model, with the error zero. The
model does not cover it (coverage runs the verifier alone), so no assembly states it. -/
theorem complete_statement : GoalStatement .channel install.model echoing first :=
  goalStatement_of_route install.model echoing first (template := completeness) rfl
    played (fun _ _ absent => nomatch absent)
    (Route.ofBounded (error := fun _ => 0) fun _ player _ => le_of_eq (complete player))
    (fun _ _ => rfl) (fun _ => .nil)
    fun _ _ _ => ⟨0, by simp [echoing, completeGoal, first, errorAt, ratioTerms, NatExpr.eval?],
      le_rfl⟩

/-! ## The control: a prover that says another bit

The same steps refute a prover that says the negation of the coin: the verifier hears another
bit than it drew, and the run ends with a rejection, whatever the coin. -/

def lying : Process I (Val I.carrier) := do
  let coin : Bool ← perform getCoin
  let _ : Unit ← perform (say !coin)
  pure (.tuple [.bool !coin, .bool coin])

theorem linked_lying :
    link [1] [0] verifier lying = (do
      let coin : Bool ← perform draw
      let _ : Unit ← perform (say !coin)
      exit .reject) := by
  show PFunctor.FreeM.liftBind _ _ = PFunctor.FreeM.liftBind _ _
  refine congrArg (PFunctor.FreeM.liftBind _) (funext fun coin => ?_)
  show PFunctor.FreeM.liftBind _ _ = PFunctor.FreeM.liftBind _ _
  refine congrArg (PFunctor.FreeM.liftBind _) (funext fun said => ?_)
  cases coin <;>
  · show PFunctor.FreeM.liftBind _ _ = PFunctor.FreeM.liftBind _ _
    exact congrArg (PFunctor.FreeM.liftBind _) (funext fun impossible => nomatch impossible)

theorem lying_run :
    Execution.run install.model.services (link [1] [0] verifier lying) = (do
      let coin ← (Execution.withTable install.model.services).handler ⟨draw, drawn⟩
      let _ ← (Execution.withTable install.model.services).handler ⟨say !coin, said !coin⟩
      pure (.error .reject)) := by
  rw [linked_lying]
  erw [Execution.run_service_bind install.model.services draw rfl drawn]
  refine bind_congr fun coin => ?_
  erw [Execution.run_service_bind install.model.services (say !coin) rfl (said !coin)]
  refine bind_congr fun _ => ?_
  exact Execution.run_exit _ _

/-- **The lying prover is never accepted.** -/
theorem lying_rejected (state : install.model.world.State) :
    ∀ ended ∈ support ((Execution.run install.model.services
      (link [1] [0] verifier lying)).run state), accepts ended.1 = false := by
  intro ended mem
  rw [lying_run] at mem
  erw [StateT.run_bind, mem_support_bind_iff] at mem
  obtain ⟨⟨coin, drawnState⟩, -, mem⟩ := mem
  erw [StateT.run_bind, mem_support_bind_iff] at mem
  obtain ⟨⟨_, saidState⟩, -, mem⟩ := mem
  erw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at mem
  subst mem
  rfl

end DemonstrandumTests.Statement.Channel
