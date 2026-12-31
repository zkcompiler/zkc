module

import Demonstrandum.Semantics.Spends
import Demonstrandum.Semantics.Types.Size

/-!
The law of the cost on code in hand with a package and a loop in it: five coins heard under a
package that answers a coin heard with a sample, in the rounds of a loop over a sequence of
five items, and then a coin drawn outside it. Its meaning
performs, at every interpretation and on every path, at most five samples and one coin drawn,
and no coin heard: the package answers each.
-/

namespace DemonstrandumTests.Semantics.Spends

open Demonstrandum Quod.Datum

abbrev vocabulary : Vocabulary := ⟨[], [], [], []⟩

def unit : Ty := .tuple []

/-- An operation of one coin type, here the Booleans, with no argument. -/
def draws (operation : OperationDecl) : Statement :=
  .op .bool operation.key ⟨[], [.bool]⟩ []

/-- A package with one natural that answers a coin heard with a sample: the state is kept,
and the sample is the reply. -/
def sampling : ResolvedPackage :=
  .mk { vocabulary := vocabulary, families := [], interfaces := [], slots := [], packages := [],
        naturals := 1, parameters := [], state := unit, uses := ⟨[], []⟩,
        operations := [(Core.getCoin.key,
          .mk [draws Core.sample, .compute (.tuple [unit, .bool]) (.tuple [1, 0])] 0)] }
    0 [] [] [] []

/-- Five rounds under the package, over a sequence of five items that the body under the
package builds, each hearing a coin, and then a coin drawn. -/
def heard : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [], .bool, ⟨[], []⟩⟩
  body := .mk [.compute unit (.tuple []),
    .run unit (.mk [.compute (.sequence unit (.literal 5)) (.sequence [0, 0, 0, 0, 0]),
      .loop unit (.literal 5) unit 1 [0] .bool
        (.mk [draws Core.getCoin, .compute (.tuple [unit, .bool]) (.tuple [1, 0])] 0)] 0)
      0 [.literal 0] [] 0,
    draws Core.coin] 0

/-- The code in hand: the package is the one it runs under. -/
def hand : Resolved := .mk heard 0 [] [] [] [(sampling, [])]

/-- At most five samples and one coin drawn, and nothing else. -/
def budget : Cost := fun counted =>
  if counted = .operation Core.sample.key then 5
  else if counted = .operation Core.coin.key then 1
  else 0

/-- The key of the operation at which a process stands, where its first node is one. -/
def firstKey {I : Interpretation vocabulary} {α : Type} (process : Process I α) :
    Option OperationKey :=
  OracleComp.construct (C := fun _ => Option OperationKey) (fun _ => none)
    (fun node _ _ =>
      match node with
      | .inl operation => some operation.declaration.key
      | .inr _ => none) process

/-- A process that stands at an operation is within no budget that counts nothing. -/
theorem not_within_nothing {I : Interpretation vocabulary} {α : Type} {process : Process I α}
    {first : OperationKey} (stands : firstKey process = some first) :
    ¬ Within I (fun key _ => .one (.operation key)) process (fun _ => 0) := by
  cases process using OracleComp.inductionOn with
  | pure value => cases stands
  | query_bind node rest _ =>
    rcases node with operation | which
    · intro within
      obtain ⟨left, costs, -⟩ := (within_operation_bind _ operation rest _).mp within
      have performed := costs (.operation operation.declaration.key)
      simp [Cost.one] at performed
    · cases stands

-- The meaning performs: its first node is a sample, so it is within no budget that counts
-- nothing.
example (I : Interpretation vocabulary) :
    firstKey (meaning I hand [] []) = some Core.sample.key := by rfl
example (I : Interpretation vocabulary) :
    ¬ Within I (fun key _ => .one (.operation key)) (meaning I hand [] []) (fun _ => 0) :=
  not_within_nothing (first := Core.sample.key) (by rfl)

-- The cost counts five samples, one coin drawn and no coin heard.
example : (cost hand [] (.operation Core.sample.key), cost hand [] (.operation Core.coin.key),
    cost hand [] (.operation Core.getCoin.key)) = (5, 1, 0) := by decide

/-- The cost is within the budget, thing by thing. -/
theorem cost_le_budget (counted : Counted) : cost hand [] counted ≤ budget counted := by
  by_cases sample : counted = .operation Core.sample.key
  · subst sample
    decide
  · by_cases coin : counted = .operation Core.coin.key
    · subst coin
      decide
    · have inScope : (Size.literal 0).wellScoped 0 0 = true := rfl
      simp [budget, cost, costIn, hand, heard, sampling, packageCostsOf, packageCostIn, costBody,
        costStatements, costStatement, sizesAt, draws, Cost.one, Package.body?, sample, coin,
        inScope, Size.eval_literal]
      intro
      rfl

/-- So the meaning performs within the budget, at every interpretation and every value. -/
example (I : Interpretation vocabulary) (values : List (Val I.carrier)) :
    Within I (fun key _ => .one (.operation key)) (meaning I hand [] values) budget :=
  within_mono (meaning_within_cost I hand [] values) cost_le_budget

end DemonstrandumTests.Semantics.Spends
