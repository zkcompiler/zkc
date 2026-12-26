module

public import Quod.Description.Linked
public import Quod.Description.Check
public import Quod.Description.Hearer
public import QuodLibrary.Transport.Datum
public import QuodLibrary.HashTree.Datum
public import QuodLibrary.Flat.Datum

/-! A description of the folding shape with two kinds of oracle message, at three naturals: the
count of rounds, the count of rows of a matrix and the count of samples.

The prover says a matrix of `2 ^ rounds` columns as an oracle message of the kind `matrix`. The
verifier draws a weight, and the prover mixes each column into one number (`mixAll`): a vector of
`2 ^ rounds` numbers. In each round the prover says its vector in pairs as an oracle message of the
kind `layer`, hears a weight, and folds each pair into one number (`halveAll`), so the vector
halves. It sends the one number that is left in the clear. The verifier draws `samples` places.

The decision (`accepts`) asks, at each sampled place, the column of the matrix there, mixes it
itself, and climbs the layers: at each one it asks the pair above its place, finds its value on the
side that the place names, and folds the pair to the value that the next layer must hold. It accepts
where every value met is the one held and the top is the number sent.

Nothing here says how a kind is committed to: `Deployed`, beside this module, chooses a hash tree
for the matrix and a flat hash for a layer.

No bound of this protocol is stated: that a prover whose first vector is far from every mix of a
matrix is refused is its proximity statement, which no module proves. -/

namespace QuodLibraryTests.Transport.Opening.Folding

open Quod.Datum Quod.Datum.Binders

@[expose] public section

/-! ## The kinds -/

/-- Two numbers: what a layer holds at a place. -/
def pair : Ty := .sequence .nat (.literal 2)

/-- The kind of a layer: at an exponent, `2 ^ exponent` pairs, read one pair at a place. -/
def layer : KindDecl where
  key := key% "layer"
  statics := ⟨1, []⟩
  payload := .sequence pair (.two (.parameter 0))
  index := .bounded (.two (.parameter 0))
  answer := pair
  read := Core.sequenceItem.key
  readArgs := ⟨[.two (.parameter 0)], [pair]⟩

/-- The kind of the matrix: at an exponent and a count of rows, `2 ^ exponent` columns of that many
numbers, read one column at a place. -/
def matrix : KindDecl where
  key := key% "matrix"
  statics := ⟨2, []⟩
  payload := .sequence (.sequence .nat (.parameter 1)) (.two (.parameter 0))
  index := .bounded (.two (.parameter 0))
  answer := .sequence .nat (.parameter 1)
  read := Core.sequenceItem.key
  readArgs := ⟨[.two (.parameter 0)], [.sequence .nat (.parameter 1)]⟩

/-- The vocabulary of the description: the two kinds. -/
def header : Vocabulary := ⟨[], [], [], [layer, matrix]⟩

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit
/-- What the verifier draws to mix and to fold: a number below 16. -/
def weight : Ty := .bounded (.literal 16)
/-- A place among `2 ^ exponent`. -/
def place (exponent : Size) : Ty := .bounded (.two exponent)
/-- `2 ^ exponent` numbers. -/
def vector (exponent : Size) : Ty := .sequence .nat (.two exponent)
/-- `2 ^ exponent` pairs. -/
def pairs (exponent : Size) : Ty := .sequence pair (.two exponent)
/-- A column of a count of rows. -/
def column (rows : Size) : Ty := .sequence .nat rows

/-! ## The two folds -/

/-- The number of a weight. -/
def natural {V : Type} (value : V) (rest : V → Code V) : Code V :=
  .compute .nat (.function Core.boundedNatural.key ⟨[.literal 16], []⟩ [value]) rest

/-- `entry + scale * value`. -/
def scaled {V : Type} (scale entry value : V) (rest : V → Code V) : Code V :=
  .compute .nat (.function Core.natMul.key ⟨[], []⟩ [scale, value]) fun product =>
  .compute .nat (.function Core.natAdd.key ⟨[], []⟩ [entry, product]) rest

/-- The mix of a column at a weight: from zero, each entry is added to the weight times the sum
so far. -/
def mixCode {V : Type} (values drawn : V) : Code V :=
  natural drawn fun scale =>
  .compute .nat (.natural (.literal 0)) fun zero =>
  .loop (.tuple [.nat, .sequence unit (.parameter 0)]) (.parameter 0) .nat zero [values] unit
    (fun current => .item fun entry => .code (
      scaled scale entry current fun next =>
      .compute unit (.tuple []) fun nothing =>
      .compute (.tuple [.nat, unit]) (.tuple [next, nothing]) .ret)) fun mixed =>
  .compute .nat (.project mixed 0) .ret

/-- The mix of a column, at the count of rows. -/
def mix : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [column (.parameter 0), weight], .nat, ⟨[], []⟩⟩
  body := (mixCode (V := Nat) 0 1).body 2

/-- The fold of a pair at a weight: the first number and the weight times the second. -/
def halvesCode {V : Type} (held drawn : V) : Code V :=
  natural drawn fun scale =>
  .compute .nat (.function Core.sequenceGet.key ⟨[.literal 0, .literal 1], [.nat]⟩ [held])
    fun low =>
  .compute .nat (.function Core.sequenceGet.key ⟨[.literal 1, .literal 0], [.nat]⟩ [held])
    fun high =>
  scaled scale low high .ret

/-- The fold of a pair. -/
def halves : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [pair, weight], .nat, ⟨[], []⟩⟩
  body := (halvesCode (V := Nat) 0 1).body 2

/-- The call of a slot at each item of a sequence. -/
def eachCode {V : Type} (exponent : Size) (static : List Size) (items drawn : V) : Code V :=
  .compute unit (.tuple []) fun nothing =>
  .loop (.tuple [unit, vector exponent]) (.two exponent) unit nothing [items] .nat
    (fun carried => .item fun item => .code (
      .call .nat 0 static [item, drawn] fun value =>
      .compute (.tuple [unit, .nat]) (.tuple [carried, value]) .ret)) fun folded =>
  .compute (vector exponent) (.project folded 1) .ret

/-- The mix of every column of a matrix. -/
def mixAll : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := [mix.signature]
  packages := []
  signature := ⟨2, [.sequence (column (.parameter 1)) (.two (.parameter 0)), weight],
    vector (.parameter 0), ⟨[], []⟩⟩
  body := (eachCode (V := Nat) (.parameter 0) [.parameter 1] 0 1).body 2

/-- The fold of every pair of a layer. -/
def halveAll : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := [halves.signature]
  packages := []
  signature := ⟨1, [pairs (.parameter 0), weight], vector (.parameter 0), ⟨[], []⟩⟩
  body := (eachCode (V := Nat) (.parameter 0) [] 0 1).body 2

/-! ## The check -/

/-- The first natural: the count of rounds. -/
abbrev rounds : Size := .parameter 0
/-- The second natural: the count of rows. -/
abbrev rows : Size := .parameter 1
/-- The third natural: the count of samples. -/
abbrev samples : Size := .parameter 2

/-- The handle of the matrix. -/
def matrixHandle : Ty := .handle matrix.key [rounds, rows] []
/-- The handle of the layer of a round, at the exponent that the round counts. -/
def layerHandle : Ty := .handle layer.key [.index 1] []
/-- What a round leaves in the transcript: the handle of its layer and its weight. -/
def round : Ty := .tuple [layerHandle, weight]
/-- What the rounds leave. -/
def walked : Ty := .sequence round rounds
/-- What the samples leave: a place among the columns each. -/
def sampled : Ty := .sequence (.tuple [place rounds]) samples

/-- What the walk up the layers holds: whether the values met so far were those held, the value,
and its place at an exponent. -/
def held (exponent : Size) : Ty := .tuple [.bool, .nat, place exponent]

/-- One step up the layers: the pair above the place is asked, its side at the place is compared
with the value held, and the pair is folded at the round's weight. -/
def climbCode {V : Type} (carried item : V) : Code V :=
  let half := Size.index 1
  let whole := (Size.index 1).add (.literal 1)
  .compute .bool (.project carried 0) fun met =>
  .compute .nat (.project carried 1) fun current =>
  .compute (place whole) (.project carried 2) fun at_ =>
  .compute layerHandle (.project item 0) fun name =>
  .compute weight (.project item 1) fun drawn =>
  .compute (.tuple [place half, .bounded (.literal 2)])
    (.function Core.boundedSplit.key ⟨[.two half, .literal 2], []⟩ [at_]) fun parts =>
  .compute (place half) (.project parts 0) fun above =>
  .compute (.bounded (.literal 2)) (.project parts 1) fun side =>
  .op pair (.ofKind layer.key .query) ⟨[half], []⟩ [name, above] fun both =>
  .compute .nat (.function Core.sequenceItem.key ⟨[.literal 2], [.nat]⟩ [both, side]) fun found =>
  .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [found, current]) fun same =>
  .compute .bool (.function Core.boolAnd.key ⟨[], []⟩ [met, same]) fun kept =>
  .call .nat 1 [] [both, drawn] fun next =>
  .compute (held half) (.tuple [kept, next, above]) fun after =>
  .compute unit (.tuple []) fun nothing =>
  .compute (.tuple [held half, unit]) (.tuple [after, nothing]) .ret

/-- The check at one sampled place: the column there is asked and mixed, the layers are climbed, and
the top is compared with the number sent. -/
def sampleCode {V : Type} (name mixed layers last passed item : V) : Code V :=
  .compute (place rounds) (.project item 0) fun at_ =>
  .op (column rows) (.ofKind matrix.key .query) ⟨[rounds, rows], []⟩ [name, at_] fun values =>
  .call .nat 0 [rows] [values, mixed] fun first =>
  .compute (held rounds) (.tuple [passed, first, at_]) fun start =>
  .loop (.tuple [held (.literal 0), .sequence unit rounds]) rounds (held (.index 1)) start [layers]
    unit (fun carried => .item fun item => .code (climbCode carried item)) fun climbed =>
  .compute (held (.literal 0)) (.project climbed 0) fun top =>
  .compute .bool (.project top 0) fun met =>
  .compute .nat (.project top 1) fun value =>
  .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [value, last]) fun same =>
  .compute .bool (.function Core.boolAnd.key ⟨[], []⟩ [met, same]) fun kept =>
  .compute unit (.tuple []) fun nothing =>
  .compute (.tuple [.bool, unit]) (.tuple [kept, nothing]) .ret

/-- The check at every sampled place. -/
def acceptsCode {V : Type} (name mixed layers last places : V) : Code V :=
  .compute .bool (.boolean true) fun yes =>
  .loop (.tuple [.bool, .sequence unit samples]) samples .bool yes [places] unit
    (fun passed => .item fun item => .code (sampleCode name mixed layers last passed item))
    fun done =>
  .compute .bool (.project done 0) .ret

/-- What the decision asks: the two kinds. -/
def queries : Interface :=
  ⟨[.ofKind layer.key .query, .ofKind matrix.key .query], []⟩

/-- The decision, at the three naturals, with the mix and the fold as its slots. -/
def accepts : Def where
  vocabulary := header
  families := []
  interfaces := []
  slots := [mix.signature, halves.signature]
  packages := []
  signature := ⟨3, [matrixHandle, weight, walked, .nat, sampled], .bool, queries⟩
  body := (acceptsCode (V := Nat) 0 1 2 3 4).body 5

/-! ## The description -/

/-- The prover's matrix. -/
def witness : Ty := .sequence (column rows) (.two rounds)

/-- The prover: it says oracle messages of both kinds and sends. -/
def prover : Role :=
  ⟨false, witness, unit, ⟨[], []⟩,
    [.fixed (.ofKind layer.key .send), .fixed (.ofKind matrix.key .send), .fixed Core.send.key],
    []⟩

/-- The verifier: it draws. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- The transcript: the handle of the matrix, the weight of the mix, the rounds, the number sent
and the samples. -/
def transcript : Ty := .tuple [matrixHandle, weight, walked, .nat, sampled]

/-- **The description.** -/
def folding : Description where
  vocabulary := header
  families := []
  interfaces := []
  slots := [accepts.signature, mixAll.signature, halveAll.signature]
  packages := []
  protocols := []
  signature := { naturals := 3, roles := [prover, verifier], claim := unit, output := unit,
                 transcript := transcript, decisionInterface := queries }
  body := .mk [
    .sendOracle 0 matrix.key ⟨[rounds, rows], []⟩ 1,
    .coin 1 weight,
    .own 0 (.call (vector rounds) 1 [rounds, rows] [3, 0]),
    .loop rounds [⟨.roles [0], vector (.index 1), 0⟩] []
      (.mk [
        .own 0 (.compute (pairs (.index 1))
          (.function Core.sequenceChunks.key ⟨[.two (.index 1), .literal 2], [.nat]⟩ [0])),
        .sendOracle 0 layer.key ⟨[.index 1], []⟩ 0,
        .coin 1 weight,
        .own 0 (.call (vector (.index 1)) 2 [.index 1] [2, 0])] [0]),
    .own 0 (.compute .nat (.function Core.sequenceGet.key ⟨[.literal 0, .literal 0], [.nat]⟩ [1])),
    .send 0 .nat 0,
    .loop samples [] [] (.mk [.coin 1 (place rounds)] []),
    .tell 0 [rounds, rows, samples] [7, 6, 3, 1, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The mix, linked. -/
def mixLinked : Resolved := .mk mix 0 [] [] [] []
/-- The fold, linked. -/
def halvesLinked : Resolved := .mk halves 0 [] [] [] []

/-- The decision, linked with the mix and the fold. -/
def acceptsLinked : Resolved := .mk accepts 0 [] [] [(mixLinked, []), (halvesLinked, [])] []
/-- The mix of every column, linked. -/
def mixAllLinked : Resolved := .mk mixAll 0 [] [] [(mixLinked, [])] []
/-- The fold of every pair, linked. -/
def halveAllLinked : Resolved := .mk halveAll 0 [] [] [(halvesLinked, [])] []

/-- The description, linked with its decision and the prover's two computations. -/
def foldingLinked : ResolvedDescription :=
  .mk folding 0 [] [] [(acceptsLinked, []), (mixAllLinked, []), (halveAllLinked, [])] [] []

end

end QuodLibraryTests.Transport.Opening.Folding








