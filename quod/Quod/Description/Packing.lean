module

public import Quod.Datum.Resolved
public import Quod.Description.Project

/-!
# Witness tuples for the two sides of an interaction

The live programs take one argument per selected role, in formal order. A caller
parameterized by the whole witness type instead takes a single tuple, including
the empty tuple and one-field tuples. The adapter preserves the original interface,
ordinary naturals and role addresses.
-/

namespace Quod.Datum

@[expose] public section

/-- Request the complement of the public verifiers, the verifiers together and the
decision from the same source. Pass this function to `Store.programsFor`. -/
def Description.sides (d : Description) : List Request :=
  let verifiers := d.signature.verifiers
  let others := (List.range d.signature.roles.length).filter fun i => !verifiers.contains i
  [.live others, .live verifiers, .decide]

/-- Construct ordinary code for a claim and a tuple of witnesses. The first projection
reads the nearest argument. Each projection pushes one more field in front of it.
As with other generated code the caller checks the result in its vocabulary. -/
def Resolved.packWitnesses (v : Vocabulary) (live : Resolved) : Option Resolved := do
  let sig := live.signature
  let claim :: witnesses := sig.parameters | none
  let unpack := witnesses.zipIdx.map fun (ty, i) => Statement.compute ty (.project i i)
  let args := (witnesses.length + 1) :: (List.range witnesses.length).reverse
  let adapter : Def := {
    vocabulary := v, families := [], interfaces := [], packages := []
    slots := [sig], signature := { sig with parameters := [claim, .tuple witnesses] }
    body := .mk (unpack ++
      [.call sig.result 0 ((List.range sig.naturals).map Size.parameter) args]) 0 }
  return .mk adapter 0 [] [] [(live, [])] []

end

end Quod.Datum
