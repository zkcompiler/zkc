module

import Demonstrandum.Statement.Registry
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
the goal, and the model of 257 does not. So a registry whose set holds the two states no goal of the
scheme: each model is asked at its own numbers, and no list of numbers is given beside them.
-/

namespace DemonstrandumTests.Statement.Coins

open Demonstrandum Quod.Datum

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

/-- The scheme of the protocol, whose relation holds of every claim and witness. -/
def scheme : CheckedScheme :=
  ⟨[.mk drawing 0 [] [] [] [] []],
    code [.tuple [], .tuple []] .bool (.mk [.compute .bool (.boolean true)] 0), [],
    [⟨Property.soundness, none, [], .ratio (.literal 0) (.literal 1)⟩]⟩

def position : Fin scheme.goals.length := ⟨0, Nat.zero_lt_one⟩

/-- The deployment: a verifier that accepts every proof and a prover, written by hand, blocks of one
coin, and a coin of each type that one byte reduces to. -/
def deployment : Deployment :=
  { fixedDeployment (code [.bytes, .tuple [], .bytes] (.tuple []) (.mk [.compute (.tuple [])
        (.tuple [])] 0)) (code [.bytes, .tuple [], .tuple []] .bytes (.mk [] 2)) with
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

/-! ## A set of the two -/

/-- The request of no name. -/
def request : ArgumentRequest := ⟨[], [], []⟩

/-- The registry that denotes a set of models at that request. -/
def registry (models : Set (Model vocabulary)) : Registry vocabulary :=
  ⟨fun _ => none, fun _ => some models⟩

example : Admits (registry {model 3}) deployment request scheme position :=
  ⟨by decide +kernel, _, rfl, ⟨_, rfl⟩, fun _ member => by rw [member]; exact covered⟩

example : ¬ Admits (registry {model 3, model 257}) deployment request scheme position := by
  rintro ⟨-, models, found, -, all⟩
  obtain rfl := Option.some.inj found
  exact absurd ((all _ (Or.inr rfl)).symm.trans uncovered) (by decide)

example : ¬ Stated (registry {model 3, model 257}) deployment request scheme position :=
  not_stated_of_uncovered rfl (Or.inr rfl) uncovered

end DemonstrandumTests.Statement.Coins
