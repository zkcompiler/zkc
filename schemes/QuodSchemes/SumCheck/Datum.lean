module

public import Quod.Description.Scheme

/-!
# The data of the text `sum_check`

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand. A test says that the text gives these values.
-/

namespace QuodSchemes.SumCheck

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `sum_check.quod`. -/
def fileDigest : Nat := 0x69f2308272cb9a4a121dbaaebae21ddfde018acc85b1b4aff8b20517b5b8238c

/-- What the units in use declare. -/
def sum_check.vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [
    ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
    ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "field.inv", ⟨0, []⟩, [.primitive key% "field"], .primitive key% "field", false, false⟩,
    ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "field.sub", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩]
  operations := []
  kinds := []

/-- The definition `repeated<n>(x)`. -/
def repeated.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.primitive key% "field"], .sequence (.primitive key% "field") (.parameter 0),
    ⟨[], []⟩⟩
  body := .mk [
    .compute (.tuple []) (.tuple []),
    .loop (.tuple [.tuple [], .sequence (.primitive key% "field") (.parameter 0)]) (.parameter 0)
      (.tuple []) 0 [] (.primitive key% "field") (.mk [
        .compute (.tuple [.tuple [], .primitive key% "field"]) (.tuple [0, 2])] 0),
    .compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 0 1)] 0

/-- `repeated` with everything that it calls. -/
def repeated.linked : Resolved := .mk repeated.code 0 [] [] [] []

/-- The definition `fixed<d, m>(pairs, r)`. -/
def fixed.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.sub", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [.sequence
    (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)) (.parameter 1),
    .primitive key% "field"],
    .sequence (.sequence (.primitive key% "field") (.parameter 0)) (.parameter 1), ⟨[], []⟩⟩
  body := .mk [
    .compute (.tuple []) (.tuple []),
    .loop (.tuple
      [.tuple [], .sequence (.sequence (.primitive key% "field") (.parameter 0)) (.parameter 1)])
      (.parameter 1) (.tuple []) 0 [2] (.sequence (.primitive key% "field") (.parameter 0)) (.mk [
        .compute (.sequence (.primitive key% "field") (.parameter 0)) (.function key% "sequence.get"
          ⟨[.literal 0, .literal 1], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [1]),
        .compute (.sequence (.primitive key% "field") (.parameter 0)) (.function key% "sequence.get"
          ⟨[.literal 1, .literal 0], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [2]),
        .compute (.tuple []) (.tuple []),
        .loop (.tuple [.tuple [], .sequence (.primitive key% "field") (.parameter 0)])
          (.parameter 0) (.tuple []) 0 [2, 1] (.primitive key% "field") (.mk [
            .compute (.primitive key% "field") (.function key% "field.sub" ⟨[], []⟩ [1, 2]),
            .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [10, 0]),
            .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [4, 0]),
            .compute (.tuple [.tuple [], .primitive key% "field"]) (.tuple [3, 0])] 0),
        .compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 0 1),
        .compute (.tuple [.tuple [], .sequence (.primitive key% "field") (.parameter 0)])
          (.tuple [5, 0])] 0),
    .compute (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.parameter 1))
      (.project 0 1)] 0

/-- `fixed` with everything that it calls. -/
def fixed.linked : Resolved := .mk fixed.code 0 [] [] [] []

/-- The definition `times<k>(p, low, slope)`. -/
def times.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)),
    .primitive key% "field", .primitive key% "field"],
    .sequence (.primitive key% "field") (.add (.parameter 0) (.literal 2)), ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 0)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .compute (.sequence (.primitive key% "field") (.literal 1)) (.sequence [0]),
    .compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 2))) (.function
      key% "sequence.append"
      ⟨[.add (.parameter 0) (.literal 1), .literal 1], [.primitive key% "field"]⟩ [5, 0]),
    .compute (.sequence (.primitive key% "field") (.literal 1)) (.sequence [2]),
    .compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 2))) (.function
      key% "sequence.append"
      ⟨[.literal 1, .add (.parameter 0) (.literal 1)], [.primitive key% "field"]⟩ [0, 7]),
    .compute (.tuple []) (.tuple []),
    .loop
      (.tuple [.tuple [], .sequence (.primitive key% "field") (.add (.parameter 0) (.literal 2))])
      (.add (.parameter 0) (.literal 2)) (.tuple []) 0 [3, 1] (.primitive key% "field") (.mk [
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [2, 11]),
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [2, 11]),
        .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [1, 0]),
        .compute (.tuple [.tuple [], .primitive key% "field"]) (.tuple [3, 0])] 0),
    .compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 2)))
      (.project 0 1)] 0

/-- `times` with everything that it calls. -/
def times.linked : Resolved := .mk times.code 0 [] [] [] []

/-- The definition `summed<d, m>(pairs)`. -/
def summed.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.sub", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [repeated.code.signature, times.code.signature]
  packages := []
  signature := ⟨2, [.sequence
    (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)) (.parameter 1)],
    .sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)), ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 0)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .call (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))) 0
      [.add (.parameter 0) (.literal 1)] [0],
    .loop (.tuple [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)),
      .sequence (.tuple []) (.parameter 1)]) (.parameter 1)
      (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))) 0 [3] (.tuple [])
      (.mk [
        .compute (.sequence (.primitive key% "field") (.parameter 0)) (.function key% "sequence.get"
          ⟨[.literal 0, .literal 1], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [1]),
        .compute (.sequence (.primitive key% "field") (.parameter 0)) (.function key% "sequence.get"
          ⟨[.literal 1, .literal 0], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [2]),
        .compute .nat (.natural (.literal 1)),
        .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
        .compute (.sequence (.primitive key% "field") (.literal 1)) (.sequence [0]),
        .loop (.tuple [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)),
          .sequence (.tuple []) (.parameter 0)]) (.parameter 0)
          (.sequence (.primitive key% "field") (.add (.index 0) (.literal 1))) 0 [4, 3] (.tuple [])
          (.mk [
            .compute (.primitive key% "field") (.function key% "field.sub" ⟨[], []⟩ [1, 2]),
            .call (.sequence (.primitive key% "field") (.add (.index 0) (.literal 2))) 1 [.index 0]
              [1, 3, 0],
            .compute (.tuple []) (.tuple []),
            .compute (.tuple
              [.sequence (.primitive key% "field") (.add (.index 0) (.literal 2)), .tuple []])
              (.tuple [1, 0])] 0),
        .compute (.tuple []) (.tuple []),
        .compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
          (.project 1 0),
        .loop (.tuple
          [.tuple [], .sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))])
          (.add (.parameter 0) (.literal 1)) (.tuple []) 1 [8, 0] (.primitive key% "field") (.mk [
            .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [2, 1]),
            .compute (.tuple [.tuple [], .primitive key% "field"]) (.tuple [1, 0])] 0),
        .compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
          (.project 0 1),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple
          [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)), .tuple []])
          (.tuple [1, 0])] 0),
    .compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
      (.project 0 0)] 0

/-- `summed` with everything that it calls. -/
def summed.linked : Resolved :=
  .mk summed.code 0 [] [] [(repeated.linked, []), (times.linked, [])] []

/-- The definition `value<d>(p, r)`. -/
def value.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)),
    .primitive key% "field"], .primitive key% "field", ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 0)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .compute .nat (.natural (.literal 1)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .compute (.tuple [.primitive key% "field", .primitive key% "field"]) (.tuple [2, 0]),
    .loop (.tuple [.tuple [.primitive key% "field", .primitive key% "field"],
      .sequence (.tuple []) (.add (.parameter 0) (.literal 1))]) (.add (.parameter 0) (.literal 1))
      (.tuple [.primitive key% "field", .primitive key% "field"]) 0 [6] (.tuple []) (.mk [
        .compute (.primitive key% "field") (.project 0 0),
        .compute (.primitive key% "field") (.project 1 1),
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [3, 0]),
        .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [2, 0]),
        .compute (.primitive key% "field") (.project 4 1),
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 12]),
        .compute (.tuple [.primitive key% "field", .primitive key% "field"]) (.tuple [2, 0]),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.tuple [.primitive key% "field", .primitive key% "field"], .tuple []])
          (.tuple [1, 0])] 0),
    .compute (.tuple [.primitive key% "field", .primitive key% "field"]) (.project 0 0),
    .compute (.primitive key% "field") (.project 0 0)] 0

/-- `value` with everything that it calls. -/
def value.linked : Resolved := .mk value.code 0 [] [] [] []

/-- The definition `ends<d>(p)`. -/
def ends.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))],
    .primitive key% "field", ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "field")
      (.function key% "sequence.get" ⟨[.literal 0, .parameter 0], [.primitive key% "field"]⟩ [0]),
    .loop
      (.tuple [.primitive key% "field", .sequence (.tuple []) (.add (.parameter 0) (.literal 1))])
      (.add (.parameter 0) (.literal 1)) (.primitive key% "field") 0 [1] (.tuple []) (.mk [
        .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [0, 1]),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.primitive key% "field", .tuple []]) (.tuple [1, 0])] 0),
    .compute (.primitive key% "field") (.project 0 0)] 0

/-- `ends` with everything that it calls. -/
def ends.linked : Resolved := .mk ends.code 0 [] [] [] []

/-- The definition `product<d, n>(table, point)`. -/
def product.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [fixed.code.signature]
  packages := []
  signature := ⟨2, [.sequence (.sequence (.primitive key% "field") (.parameter 0))
    (.two (.parameter 1)), .sequence (.primitive key% "field") (.parameter 1)],
    .primitive key% "field", ⟨[], []⟩⟩
  body := .mk [
    .loop (.tuple [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 1),
      .sequence (.tuple []) (.parameter 1)]) (.parameter 1)
      (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.two (.index 1))) 1 [0]
      (.tuple []) (.mk [
        .compute (.sequence
          (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2))
          (.two (.index 1))) (.function key% "sequence.chunks"
            ⟨[.two (.index 1), .literal 2], [.sequence (.primitive key% "field") (.parameter 0)]⟩
            [0]),
        .call (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.two (.index 1))) 0
          [.parameter 0, .two (.index 1)] [0, 2],
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.sequence (.sequence (.primitive key% "field") (.parameter 0))
          (.two (.index 1)), .tuple []]) (.tuple [1, 0])] 0),
    .compute (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 1))
      (.project 0 0),
    .compute (.sequence (.primitive key% "field") (.parameter 0)) (.function key% "sequence.get"
      ⟨[.literal 0, .literal 0], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [0]),
    .compute .nat (.natural (.literal 1)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .loop (.tuple [.primitive key% "field", .sequence (.tuple []) (.parameter 0)]) (.parameter 0)
      (.primitive key% "field") 0 [2] (.tuple []) (.mk [
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 1]),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.primitive key% "field", .tuple []]) (.tuple [1, 0])] 0),
    .compute (.primitive key% "field") (.project 0 0)] 0

/-- `product` with everything that it calls. -/
def product.linked : Resolved := .mk product.code 0 [] [] [(fixed.linked, [])] []

/-- The definition `total<d, m>(table)`. -/
def total.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.parameter 1)],
    .primitive key% "field", ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 0)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .loop (.tuple [.primitive key% "field", .sequence (.tuple []) (.parameter 1)]) (.parameter 1)
      (.primitive key% "field") 0 [2] (.tuple []) (.mk [
        .compute .nat (.natural (.literal 1)),
        .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
        .loop (.tuple [.primitive key% "field", .sequence (.tuple []) (.parameter 0)])
          (.parameter 0) (.primitive key% "field") 0 [3] (.tuple []) (.mk [
            .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 1]),
            .compute (.tuple []) (.tuple []),
            .compute (.tuple [.primitive key% "field", .tuple []]) (.tuple [1, 0])] 0),
        .compute (.primitive key% "field") (.project 0 0),
        .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [4, 0]),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.primitive key% "field", .tuple []]) (.tuple [1, 0])] 0),
    .compute (.primitive key% "field") (.project 0 0)] 0

/-- `total` with everything that it calls. -/
def total.linked : Resolved := .mk total.code 0 [] [] [] []

/-- The definition `above<m>(halves)`. -/
def above.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)],
    .sequence (.primitive key% "field") (.parameter 0), ⟨[], []⟩⟩
  body := .mk [
    .compute (.sequence (.primitive key% "field") (.parameter 0)) (.function key% "sequence.get"
      ⟨[.literal 0, .literal 1], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [0]),
    .compute (.sequence (.primitive key% "field") (.parameter 0)) (.function key% "sequence.get"
      ⟨[.literal 1, .literal 0], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [1]),
    .compute (.tuple []) (.tuple []),
    .loop (.tuple [.tuple [], .sequence (.primitive key% "field") (.parameter 0)]) (.parameter 0)
      (.tuple []) 0 [2, 1] (.primitive key% "field") (.mk [
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [2, 1]),
        .compute (.tuple [.tuple [], .primitive key% "field"]) (.tuple [1, 0])] 0),
    .compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 0 1)] 0

/-- `above` with everything that it calls. -/
def above.linked : Resolved := .mk above.code 0 [] [] [] []

/-- The definition `stacked<n>(inputs)`. -/
def stacked.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [above.code.signature]
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.two (.parameter 0))], .sequence
    (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1)))) (.parameter 0),
    ⟨[], []⟩⟩
  body := .mk [
    .loop (.tuple [.sequence (.primitive key% "field") (.literal 1), .sequence
      (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1)))) (.parameter 0)])
      (.parameter 0) (.sequence (.primitive key% "field") (.two (.index 1))) 0 []
      (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1)))) (.mk [
        .compute (.sequence (.sequence (.primitive key% "field") (.two (.index 3))) (.literal 2))
          (.function key% "sequence.chunks"
            ⟨[.literal 2, .two (.index 1)], [.primitive key% "field"]⟩ [0]),
        .call (.sequence (.primitive key% "field") (.two (.index 1))) 0 [.two (.index 1)] [0],
        .compute (.tuple [.sequence (.primitive key% "field") (.two (.index 1)),
          .sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1)))])
          (.tuple [0, 2])] 0),
    .compute (.sequence (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1))))
      (.parameter 0)) (.project 0 1)] 0

/-- `stacked` with everything that it calls. -/
def stacked.linked : Resolved := .mk stacked.code 0 [] [] [(above.linked, [])] []

/-- The definition `same<m, k>(stack)`. -/
def same.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [.sequence
    (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1))))
    (.add (.parameter 0) (.parameter 1))], .sequence
      (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1))))
      (.add (.parameter 0) (.parameter 1)), ⟨[], []⟩⟩
  body := .mk [] 0

/-- `same` with everything that it calls. -/
def same.linked : Resolved := .mk same.code 0 [] [] [] []

/-- The definition `layers<n>(inputs)`. -/
def layers.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [stacked.code.signature, same.code.signature]
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.two (.parameter 0))], .sequence
    (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 0)))) (.parameter 0),
    ⟨[], []⟩⟩
  body := .mk [
    .call (.sequence (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1))))
      (.parameter 0)) 0 [.parameter 0] [0],
    .loop (.tuple [.sequence
      (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1)))) (.parameter 0),
      .sequence (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 0))))
        (.parameter 0)]) (.parameter 0) (.sequence
          (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1))))
          (.add (.index 0) (.index 1))) 0 []
      (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 0)))) (.mk [
        .compute (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 0))))
          (.function key% "sequence.get" ⟨[.index 1, .index 0],
            [.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1)))]⟩ [0]),
        .call (.sequence (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1))))
          (.add (.add (.index 0) (.index 1)) (.literal 1))) 1
          [.index 0, .add (.index 1) (.literal 1)] [1],
        .compute (.tuple [.sequence
          (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 1))))
          (.add (.add (.index 0) (.index 1)) (.literal 1)),
          .sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 0)))])
          (.tuple [0, 1])] 0),
    .compute (.sequence (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 0))))
      (.parameter 0)) (.project 0 1)] 0

/-- `layers` with everything that it calls. -/
def layers.linked : Resolved := .mk layers.code 0 [] [] [(stacked.linked, []), (same.linked, [])] []

/-- The definition `scaled<m>(xs, x)`. -/
def scaled.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"],
    .sequence (.primitive key% "field") (.parameter 0), ⟨[], []⟩⟩
  body := .mk [
    .compute (.tuple []) (.tuple []),
    .loop (.tuple [.tuple [], .sequence (.primitive key% "field") (.parameter 0)]) (.parameter 0)
      (.tuple []) 0 [2] (.primitive key% "field") (.mk [
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 3]),
        .compute (.tuple [.tuple [], .primitive key% "field"]) (.tuple [1, 0])] 0),
    .compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 0 1)] 0

/-- `scaled` with everything that it calls. -/
def scaled.linked : Resolved := .mk scaled.code 0 [] [] [] []

/-- The definition `weights<m>(place)`. -/
def weights.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.sub", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [scaled.code.signature]
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.parameter 0)],
    .sequence (.primitive key% "field") (.two (.parameter 0)), ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 1)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .compute (.sequence (.primitive key% "field") (.literal 1)) (.sequence [0]),
    .loop (.tuple [.sequence (.primitive key% "field") (.two (.parameter 0)),
      .sequence (.tuple []) (.parameter 0)]) (.parameter 0)
      (.sequence (.primitive key% "field") (.two (.index 0))) 0 [3] (.tuple []) (.mk [
        .compute .nat (.natural (.literal 1)),
        .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
        .compute (.primitive key% "field") (.function key% "field.sub" ⟨[], []⟩ [0, 3]),
        .call (.sequence (.primitive key% "field") (.two (.index 0))) 0 [.two (.index 0)] [3, 0],
        .call (.sequence (.primitive key% "field") (.two (.index 0))) 0 [.two (.index 0)] [4, 5],
        .compute (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 0))))
          (.function key% "sequence.append"
            ⟨[.two (.index 0), .two (.index 0)], [.primitive key% "field"]⟩ [1, 0]),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple
          [.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 0))), .tuple []])
          (.tuple [1, 0])] 0),
    .compute (.sequence (.primitive key% "field") (.two (.parameter 0))) (.project 0 0)] 0

/-- `weights` with everything that it calls. -/
def weights.linked : Resolved := .mk weights.code 0 [] [] [(scaled.linked, [])] []

/-- The definition `weight<m>(place, point)`. -/
def weight.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.sub", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.parameter 0),
    .sequence (.primitive key% "field") (.parameter 0)], .primitive key% "field", ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 1)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .compute .nat (.natural (.literal 1)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .loop (.tuple [.primitive key% "field", .sequence (.tuple []) (.parameter 0)]) (.parameter 0)
      (.primitive key% "field") 0 [5, 4] (.tuple []) (.mk [
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [2, 1]),
        .compute (.primitive key% "field") (.function key% "field.sub" ⟨[], []⟩ [6, 3]),
        .compute (.primitive key% "field") (.function key% "field.sub" ⟨[], []⟩ [7, 3]),
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 0]),
        .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [3, 0]),
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [5, 0]),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.primitive key% "field", .tuple []]) (.tuple [1, 0])] 0),
    .compute (.primitive key% "field") (.project 0 0)] 0

/-- `weight` with everything that it calls. -/
def weight.linked : Resolved := .mk weight.code 0 [] [] [] []

/-- The definition `evaluate<n>(column, point)`. -/
def evaluate.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [weights.code.signature]
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.two (.parameter 0)),
    .sequence (.primitive key% "field") (.parameter 0)], .primitive key% "field", ⟨[], []⟩⟩
  body := .mk [
    .call (.sequence (.primitive key% "field") (.two (.parameter 0))) 0 [.parameter 0] [0],
    .compute .nat (.natural (.literal 0)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .loop (.tuple [.primitive key% "field", .sequence (.tuple []) (.two (.parameter 0))])
      (.two (.parameter 0)) (.primitive key% "field") 0 [2, 4] (.tuple []) (.mk [
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [2, 1]),
        .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [1, 0]),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.primitive key% "field", .tuple []]) (.tuple [1, 0])] 0),
    .compute (.primitive key% "field") (.project 0 0)] 0

/-- `evaluate` with everything that it calls. -/
def evaluate.linked : Resolved := .mk evaluate.code 0 [] [] [(weights.linked, [])] []

/-- The definition `columns<m>(xs, halves)`. -/
def columns.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.parameter 0),
    .sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)],
    .sequence (.sequence (.primitive key% "field") (.literal 3)) (.parameter 0), ⟨[], []⟩⟩
  body := .mk [
    .compute (.sequence (.primitive key% "field") (.parameter 0)) (.function key% "sequence.get"
      ⟨[.literal 0, .literal 1], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [0]),
    .compute (.sequence (.primitive key% "field") (.parameter 0)) (.function key% "sequence.get"
      ⟨[.literal 1, .literal 0], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [1]),
    .compute (.tuple []) (.tuple []),
    .loop (.tuple
      [.tuple [], .sequence (.sequence (.primitive key% "field") (.literal 3)) (.parameter 0)])
      (.parameter 0) (.tuple []) 0 [4, 2, 1] (.sequence (.primitive key% "field") (.literal 3)) (.mk
        [
          .compute (.sequence (.primitive key% "field") (.literal 3)) (.sequence [3, 2, 1]),
          .compute (.tuple [.tuple [], .sequence (.primitive key% "field") (.literal 3)])
            (.tuple [1, 0])] 0),
    .compute (.sequence (.sequence (.primitive key% "field") (.literal 3)) (.parameter 0))
      (.project 0 1)] 0

/-- `columns` with everything that it calls. -/
def columns.linked : Resolved := .mk columns.code 0 [] [] [] []

/-- The definition `layered<m>(place, point, low, high, last)`. -/
def layered.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [weight.code.signature]
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.parameter 0),
    .sequence (.primitive key% "field") (.parameter 0), .primitive key% "field",
    .primitive key% "field", .primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [
    .call (.primitive key% "field") 0 [.parameter 0] [4, 3],
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 3]),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 3]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [0, 3])] 0

/-- `layered` with everything that it calls. -/
def layered.linked : Resolved := .mk layered.code 0 [] [] [(weight.linked, [])] []

/-- The definition `multiplied<m>(xs)`. -/
def multiplied.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.parameter 0)], .primitive key% "field",
    ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 1)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .loop (.tuple [.primitive key% "field", .sequence (.tuple []) (.parameter 0)]) (.parameter 0)
      (.primitive key% "field") 0 [2] (.tuple []) (.mk [
        .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 1]),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.primitive key% "field", .tuple []]) (.tuple [1, 0])] 0),
    .compute (.primitive key% "field") (.project 0 0)] 0

/-- `multiplied` with everything that it calls. -/
def multiplied.linked : Resolved := .mk multiplied.code 0 [] [] [] []

/-- The protocol `Round<d, i, m>(claim, pairs)` of the roles `P`, `V`. -/
def Round.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [
    summed.code.signature,
    ⟨3, [.tuple [.sequence (.primitive key% "field") (.parameter 1), .primitive key% "field"],
      .sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))], .bool, ⟨[], []⟩⟩,
    value.code.signature,
    fixed.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 3,
    roles := [
      ⟨false, .sequence
        (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2))
        (.parameter 2),
        .sequence (.sequence (.primitive key% "field") (.parameter 0)) (.parameter 2), ⟨[], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.sequence (.primitive key% "field") (.parameter 1), .primitive key% "field"],
    output := .tuple [.sequence (.primitive key% "field") (.add (.parameter 1) (.literal 1)),
      .primitive key% "field"],
    transcript := .tuple [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)),
      .primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .own 0 (.call (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))) 0
      [.parameter 0, .parameter 2] [1]),
    .send 0 (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))) 0,
    .tell 1 [.parameter 0, .parameter 1, .parameter 2] [4, 0],
    .coin 1 (.primitive key% "field"),
    .shared (.compute (.sequence (.primitive key% "field") (.parameter 1)) (.project 5 0)),
    .shared (.compute (.sequence (.primitive key% "field") (.literal 1)) (.sequence [1])),
    .shared (.compute (.sequence (.primitive key% "field") (.add (.parameter 1) (.literal 1)))
      (.function key% "sequence.append" ⟨[.parameter 1, .literal 1], [.primitive key% "field"]⟩
        [1, 0])),
    .shared (.call (.primitive key% "field") 2 [.parameter 0] [4, 3]),
    .shared (.compute (.tuple [.sequence (.primitive key% "field")
      (.add (.parameter 1) (.literal 1)), .primitive key% "field"]) (.tuple [1, 0])),
    .own 0 (.call (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.parameter 2)) 3
      [.parameter 0, .parameter 2] [9, 5]),
    .shared (.compute (.tuple []) (.tuple []))] [2, 1, 0]

/-- `Round` with everything that it calls. -/
def Round.linked : ResolvedDescription := .mk Round.description 0 [] [] [(summed.linked, []), (.mk {
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] },
  families := [],
  interfaces := [],
  slots := [ends.code.signature],
  packages := [],
  signature := ⟨3, [.tuple
    [.sequence (.primitive key% "field") (.parameter 1), .primitive key% "field"],
    .sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))], .bool, ⟨[], []⟩⟩,
  body := .mk [
    .call (.primitive key% "field") 0 [.parameter 0] [0],
    .compute (.primitive key% "field") (.project 2 1),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [1, 0])] 0 } 0 [] [] [
  (ends.linked, [])] [], []), (value.linked, []), (fixed.linked, [])] [] []

/-- The protocol `SumCheck<d, n>(sum, table)` of the roles `P`, `V`. -/
def SumCheck.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [repeated.code.signature]
  packages := []
  protocols := [Round.description.signature]
  signature := {
    naturals := 2,
    roles := [
      ⟨false, .sequence (.sequence (.primitive key% "field") (.parameter 0)) (.two (.parameter 1)),
        .sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 1), ⟨[], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .primitive key% "field",
    output := .tuple [.sequence (.primitive key% "field") (.parameter 1), .primitive key% "field"],
    transcript := .tuple [.sequence (.tuple [.tuple [.sequence (.primitive key% "field")
      (.add (.parameter 0) (.literal 1)), .primitive key% "field"]]) (.parameter 1)],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .shared (.call (.sequence (.primitive key% "field") (.literal 0)) 0 [.literal 0] [2]),
    .shared (.compute
      (.tuple [.sequence (.primitive key% "field") (.literal 0), .primitive key% "field"])
      (.tuple [0, 3])),
    .loop (.parameter 1) [⟨.everyone,
      .tuple [.sequence (.primitive key% "field") (.index 0), .primitive key% "field"], 0⟩, ⟨.roles
        [0], .sequence (.sequence (.primitive key% "field") (.parameter 0)) (.two (.index 1)), 3⟩]
      [] (.mk [
        .own 0 (.compute (.sequence
          (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2))
          (.two (.index 1))) (.function key% "sequence.chunks"
            ⟨[.two (.index 1), .literal 2], [.sequence (.primitive key% "field") (.parameter 0)]⟩
            [0])),
        .invoke 0 [.parameter 0, .index 0, .two (.index 1)] [0, 1] 2 [0, 5] (.tuple [.sequence
          (.primitive key% "field") (.add (.index 0) (.literal 1)), .primitive key% "field"])
          [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.two (.index 1)),
            .tuple []] (.tuple [.sequence (.primitive key% "field")
              (.add (.parameter 0) (.literal 1)), .primitive key% "field"])] [2, 1]),
    .shared (.compute (.tuple []) (.tuple []))] [3, 2, 0]

/-- `SumCheck` with everything that it calls. -/
def SumCheck.linked : ResolvedDescription :=
  .mk SumCheck.description 0 [] [] [(repeated.linked, [])] [] [(Round.linked, [])]

/-- The protocol `Sum<d, n>(table, sum)` of the roles `P`, `V`. -/
def Sum.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [
    ⟨2, [.tuple [.sequence (.sequence (.primitive key% "field") (.parameter 0))
      (.two (.parameter 1)), .primitive key% "field"],
      .tuple [.sequence (.primitive key% "field") (.parameter 1), .primitive key% "field"]], .bool,
      ⟨[], []⟩⟩]
  packages := []
  protocols := [SumCheck.description.signature]
  signature := {
    naturals := 2,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.sequence (.sequence (.primitive key% "field") (.parameter 0))
      (.two (.parameter 1)), .primitive key% "field"],
    output := .tuple [],
    transcript := .tuple [.tuple [.sequence (.tuple [.tuple [.sequence (.primitive key% "field")
      (.add (.parameter 0) (.literal 1)), .primitive key% "field"]]) (.parameter 1)]],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .shared (.compute (.primitive key% "field") (.project 2 1)),
    .own 0 (.compute
      (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.two (.parameter 1)))
      (.project 3 0)),
    .invoke 0 [.parameter 0, .parameter 1] [0, 1] 1 [0, 2]
      (.tuple [.sequence (.primitive key% "field") (.parameter 1), .primitive key% "field"])
      [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 1), .tuple []]
      (.tuple [.sequence (.tuple [.tuple [.sequence (.primitive key% "field")
        (.add (.parameter 0) (.literal 1)), .primitive key% "field"]]) (.parameter 1)]),
    .tell 0 [.parameter 0, .parameter 1] [8, 2],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Sum` with everything that it calls. -/
def Sum.linked : ResolvedDescription := .mk Sum.description 0 [] [] [(.mk {
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] },
  families := [],
  interfaces := [],
  slots := [product.code.signature],
  packages := [],
  signature := ⟨2, [.tuple [.sequence (.sequence (.primitive key% "field") (.parameter 0))
    (.two (.parameter 1)), .primitive key% "field"],
    .tuple [.sequence (.primitive key% "field") (.parameter 1), .primitive key% "field"]], .bool,
    ⟨[], []⟩⟩,
  body := .mk [
    .compute (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.two (.parameter 1)))
      (.project 1 0),
    .compute (.sequence (.primitive key% "field") (.parameter 1)) (.project 1 0),
    .call (.primitive key% "field") 0 [.parameter 0, .parameter 1] [1, 0],
    .compute (.primitive key% "field") (.project 3 1),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [1, 0])] 0 } 0 [] [] [
  (product.linked, [])] [], [])] [] [(SumCheck.linked, [])]

/-- The protocol `Join<i>(place, last, left)` of the roles `P`, `V`. -/
def Join.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.sub", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [layered.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .sequence (.sequence (.primitive key% "field") (.literal 3)) (.literal 1), .tuple [],
        ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.sequence (.primitive key% "field") (.parameter 0),
      .tuple [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"]],
    output := .tuple [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)),
      .primitive key% "field"],
    transcript := .tuple
      [.primitive key% "field", .primitive key% "field", .primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .own 0 (.compute (.sequence (.primitive key% "field") (.literal 3)) (.function
      key% "sequence.get"
      ⟨[.literal 0, .literal 0], [.sequence (.primitive key% "field") (.literal 3)]⟩ [1])),
    .own 0 (.compute (.primitive key% "field")
      (.function key% "sequence.get" ⟨[.literal 1, .literal 1], [.primitive key% "field"]⟩ [0])),
    .send 0 (.primitive key% "field") 0,
    .own 0 (.compute (.primitive key% "field")
      (.function key% "sequence.get" ⟨[.literal 2, .literal 0], [.primitive key% "field"]⟩ [2])),
    .send 0 (.primitive key% "field") 0,
    .shared (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 7 0)),
    .shared (.compute
      (.tuple [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"])
      (.project 8 1)),
    .shared (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 0 0)),
    .shared (.compute
      (.tuple [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"])
      (.project 10 1)),
    .shared (.compute (.primitive key% "field") (.project 0 1)),
    .tell 0 [.parameter 0] [4, 2, 7, 5, 0],
    .coin 1 (.primitive key% "field"),
    .shared (.compute
      (.tuple [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"])
      (.project 13 1)),
    .shared (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 0 0)),
    .shared (.compute (.sequence (.primitive key% "field") (.literal 1)) (.sequence [2])),
    .shared (.compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
      (.function key% "sequence.append" ⟨[.parameter 0, .literal 1], [.primitive key% "field"]⟩
        [1, 0])),
    .shared (.compute (.primitive key% "field") (.function key% "field.sub" ⟨[], []⟩ [10, 12])),
    .shared (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [5, 0])),
    .shared (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [14, 0])),
    .shared (.compute (.tuple [.sequence (.primitive key% "field")
      (.add (.parameter 0) (.literal 1)), .primitive key% "field"]) (.tuple [3, 0])),
    .shared (.compute (.tuple []) (.tuple []))] [1, 0, 0]

/-- `Join` with everything that it calls. -/
def Join.linked : ResolvedDescription := .mk Join.description 0 [] [] [(layered.linked, [])] [] []

/-- The protocol `Layer<i>(claim, values)` of the roles `P`, `V`. -/
def Layer.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [weights.code.signature, columns.code.signature]
  packages := []
  protocols := [SumCheck.description.signature, Join.description.signature]
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .sequence (.primitive key% "field") (.mul (.literal 2) (.two (.parameter 0))),
        .tuple [], ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"],
    output := .tuple [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)),
      .primitive key% "field"],
    transcript := .tuple [.tuple [.sequence
      (.tuple [.tuple [.sequence (.primitive key% "field") (.literal 4), .primitive key% "field"]])
      (.parameter 0)],
      .tuple [.primitive key% "field", .primitive key% "field", .primitive key% "field"]],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .own 0 (.compute
      (.sequence (.sequence (.primitive key% "field") (.two (.parameter 0))) (.literal 2))
      (.function key% "sequence.chunks"
        ⟨[.literal 2, .two (.parameter 0)], [.primitive key% "field"]⟩ [1])),
    .shared (.compute (.primitive key% "field") (.project 3 1)),
    .own 0 (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 4 0)),
    .own 0 (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 0 [.parameter 0] [0]),
    .own 0 (.call
      (.sequence (.sequence (.primitive key% "field") (.literal 3)) (.two (.parameter 0))) 1
      [.two (.parameter 0)] [0, 3]),
    .invoke 0 [.literal 3, .parameter 0] [0, 1] 3 [0, 5]
      (.tuple [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"])
      [.sequence (.sequence (.primitive key% "field") (.literal 3)) (.literal 1), .tuple []] (.tuple
        [.sequence (.tuple
          [.tuple [.sequence (.primitive key% "field") (.literal 4), .primitive key% "field"]])
          (.parameter 0)]),
    .shared (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 11 0)),
    .shared (.compute (.tuple [.sequence (.primitive key% "field") (.parameter 0),
      .tuple [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"]])
      (.tuple [0, 3])),
    .invoke 1 [.parameter 0] [0, 1] 0 [3, 11] (.tuple [.sequence (.primitive key% "field")
      (.add (.parameter 0) (.literal 1)), .primitive key% "field"]) [.tuple [], .tuple []]
      (.tuple [.primitive key% "field", .primitive key% "field", .primitive key% "field"]),
    .shared (.compute (.tuple []) (.tuple []))] [3, 0, 0]

/-- `Layer` with everything that it calls. -/
def Layer.linked : ResolvedDescription := .mk Layer.description 0 [] []
  [(weights.linked, []), (columns.linked, [])] [] [(SumCheck.linked, []), (Join.linked, [])]

/-- The protocol `Product<n>(inputs, output)` of the roles `P`, `V`. -/
def Product.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [
    repeated.code.signature,
    layers.code.signature,
    ⟨1, [.tuple
      [.sequence (.primitive key% "field") (.two (.parameter 0)), .primitive key% "field"],
      .tuple [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"]], .bool,
      ⟨[], []⟩⟩]
  packages := []
  protocols := [Layer.description.signature]
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple
      [.sequence (.primitive key% "field") (.two (.parameter 0)), .primitive key% "field"],
    output := .tuple [],
    transcript := .tuple [.sequence (.tuple [.tuple [.tuple [.sequence
      (.tuple [.tuple [.sequence (.primitive key% "field") (.literal 4), .primitive key% "field"]])
      (.index 0)],
      .tuple [.primitive key% "field", .primitive key% "field", .primitive key% "field"]]])
      (.parameter 0)],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .shared (.compute (.primitive key% "field") (.project 2 1)),
    .shared (.call (.sequence (.primitive key% "field") (.literal 0)) 0 [.literal 0] [0]),
    .shared (.compute (.primitive key% "field") (.project 4 1)),
    .shared (.compute
      (.tuple [.sequence (.primitive key% "field") (.literal 0), .primitive key% "field"])
      (.tuple [1, 0])),
    .own 0 (.compute (.sequence (.primitive key% "field") (.two (.parameter 0))) (.project 6 0)),
    .own 0 (.call (.sequence
      (.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.index 0)))) (.parameter 0)) 1
      [.parameter 0] [0]),
    .loop (.parameter 0) [⟨.everyone,
      .tuple [.sequence (.primitive key% "field") (.index 0), .primitive key% "field"], 2⟩] [0] (.mk
        [
          .invoke 0 [.index 0] [0, 1] 0 [1, 8] (.tuple [.sequence (.primitive key% "field")
            (.add (.index 0) (.literal 1)), .primitive key% "field"]) [.tuple [], .tuple []] (.tuple
              [.tuple [.sequence (.tuple [.tuple
                [.sequence (.primitive key% "field") (.literal 4), .primitive key% "field"]])
                (.index 0)], .tuple
                  [.primitive key% "field", .primitive key% "field", .primitive key% "field"]])]
        [2]),
    .tell 2 [.parameter 0] [10, 1],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Product` with everything that it calls. -/
def Product.linked : ResolvedDescription := .mk Product.description 0 [] [] [(repeated.linked, []),
  (layers.linked, []), (.mk {
    vocabulary := {
      types := [⟨key% "field", true⟩],
      functions := [],
      operations := [],
      kinds := [] },
    families := [],
    interfaces := [],
    slots := [evaluate.code.signature],
    packages := [],
    signature := ⟨1, [.tuple
      [.sequence (.primitive key% "field") (.two (.parameter 0)), .primitive key% "field"],
      .tuple [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"]], .bool,
      ⟨[], []⟩⟩,
    body := .mk [
      .compute (.sequence (.primitive key% "field") (.two (.parameter 0))) (.project 1 0),
      .compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 1 0),
      .call (.primitive key% "field") 0 [.parameter 0] [1, 0],
      .compute (.primitive key% "field") (.project 3 1),
      .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [1, 0])] 0 } 0 [] []
    [(evaluate.linked, [])] [], [])] [] [(Layer.linked, [])]

/-- The relation `Adds` of `Sum`. -/
def Adds.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [total.code.signature]
  packages := []
  signature := ⟨2, [.tuple [.sequence (.sequence (.primitive key% "field") (.parameter 0))
    (.two (.parameter 1)), .primitive key% "field"], .tuple []], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.two (.parameter 1)))
      (.project 1 0),
    .call (.primitive key% "field") 0 [.parameter 0, .two (.parameter 1)] [0],
    .compute (.primitive key% "field") (.project 3 1),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [1, 0])] 0

/-- `Adds` with everything that it calls. -/
def Adds.linked : Resolved := .mk Adds.code 0 [] [] [(total.linked, [])] []

/-- The relation `Multiplies` of `Product`. -/
def Multiplies.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [multiplied.code.signature]
  packages := []
  signature := ⟨1, [.tuple
    [.sequence (.primitive key% "field") (.two (.parameter 0)), .primitive key% "field"],
    .tuple []], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (.sequence (.primitive key% "field") (.two (.parameter 0))) (.project 1 0),
    .call (.primitive key% "field") 0 [.two (.parameter 0)] [0],
    .compute (.primitive key% "field") (.project 3 1),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [1, 0])] 0

/-- `Multiplies` with everything that it calls. -/
def Multiplies.linked : Resolved := .mk Multiplies.code 0 [] [] [(multiplied.linked, [])] []

/-- The stages of the scheme `Table<d, n>`, the last of `Sum`. -/
def Table.stages : List ResolvedDescription := [Sum.linked]

/-- The relation of the scheme `Table<d, n>`, `Adds`. -/
def Table.relation : Resolved := Adds.linked

/-- What is chosen of the deployment of the scheme `Table<d, n>`. -/
def Table.choices : DeploymentChoices where
  format := 0
  carrier := .line [6] ⟨key% "line", ⟨key% "transport", 1⟩, [64], [.named key% "sha2-256.mgf1"]⟩
  commitments := []
  uses := [⟨key% "arithmetic", ⟨key% "arithmetic", 1⟩,
    [57896044618658097711785492504343953926634992332820282019728792003956564819949, 32], []⟩]

/-- The goals of the scheme `Table<d, n>`. -/
def Table.goals : List (Goal Resolved) := [
  {
    property := key% "soundness",
    construction := .none,
    reductions := [],
    error := .mul (.add (.count key% "line.queries") (.ratio (.parameter 1) (.literal 1))) (.mul
      (.ratio (.add (.pow (.literal 2) (.literal 256)) (.literal 1))
        (.pow (.literal 2) (.literal 256))) (.ratio (.parameter 0) (.literal
          57896044618658097711785492504343953926634992332820282019728792003956564819949))) },
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

/-- The scheme `Table<d, n>`. -/
def Table.scheme : Scheme where
  stages := Table.stages
  relation := Table.relation
  choices := Table.choices
  numbers := []
  goals := Table.goals

/-- The stages of the scheme `Tree<n>`, the last of `Product`. -/
def Tree.stages : List ResolvedDescription := [Product.linked]

/-- The relation of the scheme `Tree<n>`, `Multiplies`. -/
def Tree.relation : Resolved := Multiplies.linked

/-- What is chosen of the deployment of the scheme `Tree<n>`. -/
def Tree.choices : DeploymentChoices where
  format := 0
  carrier := .line [7] ⟨key% "line", ⟨key% "transport", 1⟩, [64], [.named key% "sha2-256.mgf1"]⟩
  commitments := []
  uses := [⟨key% "arithmetic", ⟨key% "arithmetic", 1⟩,
    [57896044618658097711785492504343953926634992332820282019728792003956564819949, 32], []⟩]

/-- The goals of the scheme `Tree<n>`. -/
def Tree.goals : List (Goal Resolved) := [
  {
    property := key% "soundness",
    construction := .none,
    reductions := [],
    error := .mul (.add (.count key% "line.queries")
      (.ratio (.mul (.parameter 0) (.add (.parameter 0) (.literal 1))) (.literal 2))) (.mul (.ratio
        (.add (.pow (.literal 2) (.literal 256)) (.literal 1)) (.pow (.literal 2) (.literal 256)))
        (.ratio (.literal 3) (.literal
          57896044618658097711785492504343953926634992332820282019728792003956564819949))) },
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

/-- The scheme `Tree<n>`. -/
def Tree.scheme : Scheme where
  stages := Tree.stages
  relation := Tree.relation
  choices := Tree.choices
  numbers := []
  goals := Tree.goals

end

end QuodSchemes.SumCheck
