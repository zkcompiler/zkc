module

import Demonstrandum.Statement.Registry
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Theory.Route.Carried
import Quod.Datum.Equality
import DemonstrandumTests.Support.Fixed
import DemonstrandumTests.Support.Unwritten

/-!
# The coins of a goal, asked of each model

The verifier of the protocol draws one coin of a primitive type. The vocabulary says that a verifier
may draw one of it, and not how many values the type has: one library gives it three values, and
another 257. The deployment is written by hand and draws a coin of each type that one byte reduces
to, so it draws one of three values and none of 257.

The scheme is admitted at the deployment, with no model in sight. The model of three values covers
the goal, and the model of 257 does not. So a registry whose set holds the two does not state the
goal, though it holds at both (`holds`) and is registered: each model is asked at its own numbers,
and no list of numbers is given beside them. What is asked is that the coin is drawn, and not that
the models rank the type alike: a model of three values and one of sixteen are admitted together.
-/

namespace DemonstrandumTests.Statement.Coins

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-! ## The scheme and its deployment -/

def trit : Key := key% "trit"

/-- One primitive type, of which a verifier may draw a coin. -/
def vocabulary : Vocabulary := ⟨[⟨trit, true⟩], [], [], []⟩

/-- Code of the vocabulary with no slot. -/
def code (parameters : List Ty) (result : Ty) (body : Body) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, parameters, result, ⟨[], []⟩⟩, body } 0 [] [] [] []

/-- The protocol of the public verifier alone: it draws a coin of the type. -/
def drawing : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := ⟨0, [⟨true, .tuple [], .tuple [], ⟨[], []⟩, [Core.coin.key], []⟩], .tuple [],
    .tuple [], .tuple [.primitive trit], ⟨[], []⟩⟩
  body := .mk [.coin 0 (.primitive trit), .shared (.compute (.tuple []) (.tuple []))] [0, 0]

/-- The scheme of the protocol, whose relation holds of every claim and witness, with a goal of
soundness of the bound one. -/
def scheme : CheckedScheme :=
  ⟨[.mk drawing 0 [] [] [] [] []],
    code [.tuple [], .tuple []] .bool (.mk [.compute .bool (.boolean true)] 0), [],
    [⟨Property.soundness, none, [], .ratio (.literal 1) (.literal 1)⟩]⟩

def position : Fin scheme.goals.length := ⟨0, Nat.zero_lt_one⟩

/-- A verifier that accepts every proof. -/
def verify : Resolved :=
  code [.bytes, .tuple [], .bytes] (.tuple []) (.mk [.compute (.tuple []) (.tuple [])] 0)

/-- The deployment: that verifier and a prover, written by hand, blocks of one coin, and a coin of
each type that one byte reduces to. -/
def deployment : Deployment :=
  { fixedDeployment verify (code [.bytes, .tuple [], .tuple []] .bytes (.mk [] 2)) with
    capacity := some 1
    decodes := (coinReduces · 1) }

example : scheme.needs = some (1, [.primitive trit]) := by decide +kernel
example : scheme.admitted vocabulary deployment = true := by decide +kernel

/-! ## Two models of the vocabulary -/

/-- A library where the type has as many values as given, each ranked at itself. -/
def library (values : Nat) [NeZero values] : Library vocabulary where
  checked := rfl
  carrier := fun _ => Fin values
  inhabited := fun _ => ⟨0⟩
  units := []
  readers := ReadersAligned.empty rfl
  formats := DemonstrandumTests.unwritten _
  ranks := fun _ => some (.bounded values)
  supplied := rfl

/-- The model of that library, with no service. -/
def model (values : Nat) [NeZero values] : Model vocabulary :=
  Assembly.model
    ⟨library values, ⟨fun _ _ => (inferInstance : SampleableType (Fin values))⟩, []⟩

example : [(model 3).interpretation.ranks.sizes, (model 257).interpretation.ranks.sizes].map
    (scheme.coinsDrawn deployment) = [true, false] := by decide +kernel
theorem covered : (model 3).covers deployment scheme position = true := by decide +kernel
theorem uncovered : (model 257).covers deployment scheme position = false := by decide +kernel
-- For what it draws at some numbers a deployment is taken at its word: at one that says that it
-- draws every type, both models cover the goal.
example : [(model 3).covers, (model 257).covers].map
    (· { deployment with decodes := fun _ _ => true } scheme position) = [true, true] := by
  decide +kernel

open Classical in
/-- The goal holds at each of the models: it claims the bound one. -/
theorem holds (values : Nat) [NeZero values] :
    GoalStatement deployment (model values) scheme position := by
  refine ⟨soundness, rfl, fun budget => ⟨_,
    soundness_of_generated (model values) scheme (verify := verify) (by decide +kernel) rfl
      (inputs := ⟨.tuple [], .bytes, .tuple []⟩) (by decide +kernel) budget,
    (fun _ absent => nomatch absent), fun player _ => ⟨[], rfl, .nil, 1, ?_, ?_⟩⟩⟩
  · simp [scheme, position, errorAt, ratioTerms, NatExpr.eval?]
  · exact (Game.search_advantage _ _ _ _ _ player).trans_le (prEvent_le_one _)

/-! ## A set of two models -/

/-- The request of no name. -/
def request : ArgumentRequest := ⟨[], [], []⟩

/-- The registry that denotes a set of models at that request. -/
def registry (models : Set (Model vocabulary)) : Registry vocabulary :=
  ⟨fun _ => none, fun _ => some models⟩

example : Stated (registry {model 3, model 16}) deployment request scheme position :=
  ⟨by decide +kernel, _, rfl, ⟨_, Or.inl rfl⟩, fun _ member => by
    rcases member with same | same <;> rw [same]
    exacts [⟨covered, holds 3⟩, ⟨by decide +kernel, holds 16⟩]⟩

example : ¬ Stated (registry {model 3, model 257}) deployment request scheme position :=
  not_stated_of_uncovered rfl (Or.inr rfl) uncovered
-- It is the coverage alone that refuses: the scheme is admitted, and the goal holds at both models.
example : Registered (registry {model 3, model 257}) deployment request scheme position :=
  ⟨_, rfl, ⟨_, Or.inl rfl⟩, fun _ member => by
    rcases member with same | same <;> rw [same]
    exacts [holds 3, holds 257]⟩

end DemonstrandumTests.Statement.Coins
