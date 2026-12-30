module

public import Quod.Frontend.File
public import QuodSchemes.SumCheck.Datum
public import QuodSchemesTests.Support.Units
public import QuodTests.Support.PrintedText
meta import QuodSchemes.SumCheck.Datum
meta import QuodSchemesTests.Support.Units
meta import QuodTests.Support.SourceText

/-!
# Sum-check, a tree of products and a circuit as a text

`sum_check.quod` says the protocols, the definitions that they call, the relations, and the schemes
with their deployments and their goals, and `just data` writes `QuodSchemes.SumCheck.Datum` from it.
The kernel finds that the text gives the values of that module, each under its name.

A text in which one passage is changed gives another value of what the passage stands in, and the
other values as they are: a protocol names what it calls, and holds no copy of it. These texts are
evaluated by compiled code. A reading of this text in the kernel takes 6 GB, so what the kernel is
to find of its schemes elsewhere rests on the one here (`schemes_text`).
-/

namespace QuodSchemesTests.SumCheck.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.SumCheck

set_option maxRecDepth 100000

file_gives_data "../../QuodSchemes/SumCheck/sum_check.quod" textUnits textRecords
  QuodSchemes.SumCheck

/-- The schemes of the data, each with its names in the text. -/
@[expose] public def schemes : List SchemeDefinition := [
  { Table.scheme with
    name := key% "Table", exported := false, protocol := key% "Sum", related := key% "Adds"
    naturals := [key% "d", key% "n"] },
  { Tree.scheme with
    name := key% "Tree", exported := false, protocol := key% "Product"
    related := key% "Multiplies", naturals := [key% "n"] },
  { CircuitAt.scheme with
    name := key% "CircuitAt", exported := false, protocol := key% "OutputAt"
    related := key% "ComputesAt", naturals := [key% "w", key% "n"] },
  { Circuit.scheme with
    name := key% "Circuit", exported := false, protocol := key% "Output"
    related := key% "Computes", naturals := [key% "w", key% "n"] }]

/-- **These are the schemes that the text says.** -/
public theorem schemes_text :
    (elaborateWith textUnits (file_characters% "../../QuodSchemes/SumCheck/sum_check.quod")
      textRecords).map (·.schemes) = .ok schemes :=
  QuodTests.Printer.schemes_of_named text_gives

/-- What a text gives, read beside the units and the records of the texts, seen through a
function. -/
meta def seen {α : Type} (read : Module → α) (text : List Nat) : Option α :=
  valueOf read (elaborateWith textUnits text textRecords)

/-! ## Texts of other schemes -/

/-- The names of what a text gives and the module has otherwise: of a definition and of a protocol
where the code is another, and of a scheme where its relation is, or what is chosen of its
deployment, or its goals. -/
meta def others : List Nat → Option (List Key) :=
  seen fun made =>
    let definitions := [repeated.code, fixed.code, times.code, summed.code, value.code, ends.code,
      product.code, total.code, above.code, stacked.code, same.code, layers.code, scaled.code,
      weights.code, weight.code, evaluate.code, columns.code, layered.code, multiplied.code,
      weighed.code, plus.code, computed.code, flat.code, place.code, wired.code, wires.code,
      kept.code, initial.code, inputs_at.code, closed.code, carried.code, below.code, through.code,
      agree.code]
    let protocols := [Round.description, SumCheck.description, Sum.description, Join.description,
      Layer.description, Product.description, Below.description, Gates.description,
      OutputAt.description, Pick.description, Output.description]
    let schemes := [Table.scheme, Tree.scheme, CircuitAt.scheme, Circuit.scheme]
    (made.definitions.zip definitions).filterMap (fun (one, code) =>
        if one.code == some code then none else some one.name) ++
      (made.protocols.zip protocols).filterMap (fun (one, code) =>
        if one.code == code then none else some one.name) ++
      (made.schemes.zip schemes).filterMap fun (one, scheme) =>
        if one.relation == scheme.relation && one.choices == scheme.choices &&
          one.goals == scheme.goals then none else some one.name

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/SumCheck/sum_check.quod" $old $new)

#guard others (changed% "module sum_check" "module another") = some []

-- With a round whose polynomial is not compared with the claim.
#guard others (changed% "guard @V ends<d>(message) == claim.1" "guard @V claim.1 == claim.1") =
    some [key% "Round"]

-- With a round that keeps the claimed value, and with the value of the polynomial at one for
-- that at the coin.
#guard others (changed% "[r]), value<d>(message, r))" "[r]), claim.1)") =
    some [key% "Round"]

#guard others (changed% "sum := sum + p[i] * power" "sum := sum + p[i]") =
    some [key% "value"]

-- With the value at one alone for the sum of those at zero and at one.
#guard others (changed% "mut sum = p[0]" "mut sum = field::of(0)") =
    some [key% "ends"]

-- With a table whose variable is fixed at one minus the coin.
#guard others (changed% "x = low[k] + r * (high[k] - low[k])"
    "x = high[k] + r * (low[k] - high[k])") = some [key% "fixed"]

-- With a verifier that takes the last value as it is said.
#guard others (changed% "guard @V product<d, n>(table, last.0) == last.1"
    "guard @V last.1 == last.1") = some [key% "Sum"]

-- With the two values of the next layer joined without a coin's weight on the first.
#guard others (changed% "low + u * (high - low))" "low + u * high)") =
    some [key% "Join"]

-- With a verifier that does not ask that the last value is the product of the two.
#guard others (changed% "* low * high == last" "* low == last") =
    some [key% "layered"]

-- With a tree whose last claim is not asked of the inputs.
#guard others (changed% "guard @V evaluate<n>(inputs, claim.0) == claim.1"
    "guard @V claim.1 == claim.1") = some [key% "Product"]

-- With layers that are sums.
#guard others (changed% "item = low[j] * high[j]" "item = low[j] + high[j]") =
    some [key% "above"]

-- With another relation.
#guard others (changed% "multiplied<2 ^ n>(inputs) == output" "output == output") =
    some [key% "Tree"]

-- With another purpose of the first scheme.
#guard others (changed% "purpose = \"\\x06\"" "purpose = \"\\x0a\"") =
    some [key% "Table"]

-- With a bound of the first scheme that counts the queries alone, and no coin of the verifier.
#guard others (changed% "(line::queries + n) * (" "line::queries * (") = some [key% "Table"]

/-! ## Of a circuit -/

-- With gates that all add. The relations of both schemes are other ones too, since they say what
-- the gates compute.
#guard others (changed% "+ kind * left * right" "+ kind * (left + right)") =
    some [key% "computed", key% "CircuitAt", key% "Circuit"]

-- With a verifier that does not compare the two values that the prover says.
#guard others (changed% "guard @V closed<w>(gates, shares, last.0, said) == last.1"
    "guard @V last.1 == last.1") = some [key% "Below"]

-- With the two values made one claim without a coin's weight on the second.
#guard others (changed% "said[0] + e * said[1]" "said[0] + said[1]") = some [key% "Below"]

-- With layers whose last claim is not asked of the inputs.
#guard others (changed% "guard @V weighed<2 ^ w>(claim.0, inputs) == claim.1"
    "guard @V claim.1 == claim.1") = some [key% "OutputAt"]

-- With a place that is not drawn.
#guard others (changed% "field>(spot, [r])" "field>(spot, [field::of(0)])") = some [key% "Pick"]

-- With a relation that does not ask what the circuit computes.
#guard others (changed% "agree<2 ^ w>(through<w, n>(circuit, inputs), outputs)"
    "agree<2 ^ w>(outputs, outputs)") = some [key% "Circuit"]

-- With an error that counts three elements for the coins of the place, whatever their number is.
#guard others (changed% "((w + 3) / 5" "(3 / 5") = some [key% "Circuit"]

end QuodSchemesTests.SumCheck.Text
