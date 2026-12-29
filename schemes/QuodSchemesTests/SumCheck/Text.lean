module

public import QuodTests.Support.PrintedText
meta import QuodSchemes.SumCheck.Datum
meta import QuodSchemesTests.Support.Units
import QuodSchemes.SumCheck.Datum
import QuodSchemesTests.Support.Units

/-!
# Sum-check and the tree of products as a text

`sum_check.quod` says the protocols, the definitions that they call, the two relations, and the two
schemes with their deployments and their goals of completeness, and `just data` writes
`QuodSchemes.SumCheck.Datum` from it. The kernel finds that the text gives the values of that
module, each under its name.

A text in which one passage is changed gives another value of what the passage stands in, and the
other values as they are: a protocol names what it calls, and holds no copy of it.
-/

namespace QuodSchemesTests.SumCheck.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.SumCheck

set_option maxRecDepth 100000

file_gives_data "../../QuodSchemes/SumCheck/sum_check.quod" textUnits textRecords
  QuodSchemes.SumCheck

/-- What a text gives, read beside the units and the records of the texts, seen through a
function. -/
def seen {α : Type} (read : Module → α) (text : List Nat) : Option α :=
  valueOf read (elaborateWith textUnits text textRecords)

/-- The naturals at which each of the two schemes is stated. -/
example : seen (·.schemes.map (·.naturals))
      (file_characters% "../../QuodSchemes/SumCheck/sum_check.quod") =
    some [[key% "d", key% "n"], [key% "n"]] := by
  kernel_rfl

/-! ## Texts of other schemes -/

/-- The names of what a text gives and the module has otherwise: of a definition and of a protocol
where the code is another, and of a scheme where its relation is, or what is chosen of its
deployment. -/
def others : List Nat → Option (List Key) :=
  seen fun made =>
    let definitions := [repeated.code, fixed.code, times.code, summed.code, value.code, ends.code,
      product.code, total.code, above.code, stacked.code, same.code, layers.code, scaled.code,
      weights.code, weight.code, evaluate.code, columns.code, layered.code, multiplied.code]
    let protocols := [Round.description, SumCheck.description, Sum.description, Join.description,
      Layer.description, Product.description]
    let schemes := [(Table.relation, Table.choices), (Tree.relation, Tree.choices)]
    (made.definitions.zip definitions).filterMap (fun (one, code) =>
        if one.code == some code then none else some one.name) ++
      (made.protocols.zip protocols).filterMap (fun (one, code) =>
        if one.code == code then none else some one.name) ++
      (made.schemes.zip schemes).filterMap fun (one, relation, choices) =>
        if one.relation == relation && one.choices == choices then none else some one.name

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/SumCheck/sum_check.quod" $old $new)

example : others (changed% "module sum_check" "module another") = some [] := by kernel_rfl

/-- With a round whose polynomial is not compared with the claim. -/
example : others (changed% "guard @V ends<d>(message) == claim.1" "guard @V claim.1 == claim.1") =
    some [key% "Round"] := by kernel_rfl

/-- With a round that keeps the claimed value, and with the value of the polynomial at one for that
at the coin. -/
example : others (changed% "[r]), value<d>(message, r))" "[r]), claim.1)") =
    some [key% "Round"] := by kernel_rfl

example : others (changed% "sum := sum + p[i] * power" "sum := sum + p[i]") =
    some [key% "value"] := by kernel_rfl

/-- With the value at one alone for the sum of those at zero and at one. -/
example : others (changed% "mut sum = p[0]" "mut sum = field::of(0)") =
    some [key% "ends"] := by kernel_rfl

/-- With a table whose variable is fixed at one minus the coin. -/
example : others (changed% "x = low[k] + r * (high[k] - low[k])"
    "x = high[k] + r * (low[k] - high[k])") = some [key% "fixed"] := by kernel_rfl

/-- With a verifier that takes the last value as it is said. -/
example : others (changed% "guard @V product<d, n>(table, last.0) == last.1"
    "guard @V last.1 == last.1") = some [key% "Sum"] := by kernel_rfl

/-- With the two values of the next layer joined without a coin's weight on the first. -/
example : others (changed% "low + u * (high - low))" "low + u * high)") =
    some [key% "Join"] := by kernel_rfl

/-- With a verifier that does not ask that the last value is the product of the two. -/
example : others (changed% "* low * high == last" "* low == last") =
    some [key% "layered"] := by kernel_rfl

/-- With a tree whose last claim is not asked of the inputs. -/
example : others (changed% "guard @V evaluate<n>(inputs, claim.0) == claim.1"
    "guard @V claim.1 == claim.1") = some [key% "Product"] := by kernel_rfl

/-- With layers that are sums. -/
example : others (changed% "item = low[j] * high[j]" "item = low[j] + high[j]") =
    some [key% "above"] := by kernel_rfl

/-- With another relation. -/
example : others (changed% "multiplied<2 ^ n>(inputs) == output" "output == output") =
    some [key% "Tree"] := by kernel_rfl

/-- With another purpose of the first scheme. -/
example : others (changed% "purpose = \"\\x06\"" "purpose = \"\\x08\"") =
    some [key% "Table"] := by kernel_rfl

end QuodSchemesTests.SumCheck.Text
