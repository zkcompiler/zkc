module

public import Demonstrandum.Source.Compose

/-!
Descriptions whose decision asks oracle messages: heard at each round of a loop and asked after
it (`layered`), named by the claim of a call (`caller`), heard beside a plain value (`valued`),
and named by the claim that a loop of calls carries (`folds`).
-/

namespace DemonstrandumTests.Layers

open Demonstrandum Demonstrandum.Source Quod.Datum

@[expose] public section

/-- The length of a layer. -/
def length : Nat := 4

/-- A layer: a fixed vector of four naturals, asked at a position and answered by the natural
there. -/
def layer : KindDecl where
  key := key% "layer"
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal length)
  index := .bounded (.literal length)
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal length], [.nat]⟩

def vocabulary : Vocabulary := ⟨[], [], [], [layer]⟩

abbrev unit : Ty := Core.unit
def handle : Ty := .handle layer.key [] []
def position : Ty := .bounded (.literal length)
def vector : Ty := .sequence .nat (.literal length)
def doubled : Ty := .bounded (.literal (length + length))
def query : OperationKey := .ofKind layer.key .query

/-- The prover, whose witness is a vector and which commits to it. -/
def prover : Role :=
  ⟨false, vector, unit, ⟨[], []⟩, [.fixed (.ofKind layer.key .send)], []⟩

/-- A prover that says nothing. -/
def silent : Role := ⟨false, unit, unit, ⟨[], []⟩, [], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-! ## A loop of committed rounds, and a decision after it that asks each -/

/-- What a round puts on the wire: the handle of its layer and its coin. -/
def round : Ty := .tuple [handle, position]

/-- The check after the loop: at each round, the layer of the round at the sum of the round's
coin and the coin drawn last is zero. -/
def zeros : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence round (.parameter 0), position], .bool, ⟨[query], []⟩⟩
  body := .mk [
    .compute .bool (.boolean true),
    .loop (.tuple [.bool, .sequence unit (.parameter 0)]) (.parameter 0) .bool 0 [2] unit
      (.mk [
        .compute handle (.project 1 0),
        .compute position (.project 2 1),
        .compute doubled
          (.function Core.boundedAdd.key ⟨[.literal length, .literal length], []⟩ [0, 5]),
        .compute (.tuple [.bounded (.literal 2), position])
          (.function Core.boundedSplit.key ⟨[.literal 2, .literal length], []⟩ [0]),
        .compute position (.project 0 1),
        .op .nat query ⟨[], []⟩ [4, 0],
        .compute .nat (.natural (.literal 0)),
        .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [1, 0]),
        .branch .bool .boolean 8 [.mk [] 8, .mk [] 0],
        .compute unit (.tuple []),
        .compute (.tuple [.bool, unit]) (.tuple [1, 0])] 0),
    .compute .bool (.project 0 0)] 0

/-- **A loop of committed rounds**: at a number of rounds that is the description's natural, the
prover commits to a layer and the verifier draws a position; then the verifier draws one more
position, and the decision asks every layer at the sum of its round's position and the last. -/
def layered : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [zeros.signature]
  packages := []
  protocols := []
  signature := { naturals := 1, roles := [prover, verifier], claim := unit, output := unit,
                 transcript := .tuple [.sequence round (.parameter 0), position],
                 decisionInterface := ⟨[query], []⟩ }
  body := .mk [
    .loop (.parameter 0) [] [] (.mk [.sendOracle 0 layer.key ⟨[], []⟩ 1, .coin 1 position] []),
    .coin 1 position,
    .tell 0 [.parameter 0] [1, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

def layeredLinked : ResolvedDescription :=
  .mk layered 0 [] [] [(.mk zeros 0 [] [] [] [], [])] [] []

/-! ## A call whose claim is a handle -/

/-- The check of the callee: the message of the claim at the position drawn is zero. -/
def zeroAt : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [handle, position], .bool, ⟨[query], []⟩⟩
  body := .mk [
    .op .nat query ⟨[], []⟩ [1, 0],
    .compute .nat (.natural (.literal 0)),
    .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [1, 0])] 0

/-- The callee: its claim is the handle of a message that its caller heard; the verifier draws a
position, and the decision asks that message there. -/
def probe : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [zeroAt.signature]
  packages := []
  protocols := []
  signature := { naturals := 0, roles := [silent, verifier], claim := handle, output := unit,
                 transcript := .tuple [position], decisionInterface := ⟨[query], []⟩ }
  body := .mk [
    .coin 1 position,
    .tell 0 [] [3, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

def probeLinked : ResolvedDescription :=
  .mk probe 0 [] [] [(.mk zeroAt 0 [] [] [] [], [])] [] []

/-- The caller: the prover commits to a layer, and the callee is called at its handle. -/
def caller : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := [probe.signature]
  signature := { naturals := 0, roles := [prover, verifier], claim := unit, output := unit,
                 transcript := .tuple [handle, .tuple [position]],
                 decisionInterface := ⟨[query], []⟩ }
  body := .mk [
    .sendOracle 0 layer.key ⟨[], []⟩ 1,
    .own 0 (.compute unit (.tuple [])),
    .invoke 0 [] [0, 1] 1 [0, 2] unit [unit, unit] (.tuple [position])] [2, 1, 0]

def callerLinked : ResolvedDescription :=
  .mk caller 0 [] [] [] [] [(probeLinked, [])]

/-! ## A plain value beside a handle -/

/-- The check of a claimed value: the message of the handle at the position is the value. -/
def equals : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [handle, .nat, position], .bool, ⟨[query], []⟩⟩
  body := .mk [
    .op .nat query ⟨[], []⟩ [2, 0],
    .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [0, 2])] 0

/-- A prover that commits to a layer and also says a natural in plain. -/
def sayer : Role :=
  ⟨false, vector, unit, ⟨[], []⟩,
    [.fixed (.ofKind layer.key .send), .fixed Core.send.key], []⟩

/-- **A handle and a plain value in one block**: the prover commits to a layer and says a natural,
the verifier draws a position, and the decision asks whether the layer is that natural there. -/
def valued : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [equals.signature]
  packages := []
  protocols := []
  signature := { naturals := 0, roles := [sayer, verifier], claim := unit, output := unit,
                 transcript := .tuple [handle, .nat, position],
                 decisionInterface := ⟨[query], []⟩ }
  body := .mk [
    .sendOracle 0 layer.key ⟨[], []⟩ 1,
    .own 0 (.compute .nat (.natural (.literal 0))),
    .send 0 .nat 0,
    .coin 1 position,
    .tell 0 [] [3, 1, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

def valuedLinked : ResolvedDescription :=
  .mk valued 0 [] [] [(.mk equals 0 [] [] [] [], [])] [] []

/-! ## A loop of calls that carries a handle: the shape of folding -/

/-- The check of a fold: the message of the claim and the message sent agree at the position. -/
def agree : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [handle, handle, position], .bool, ⟨[query], []⟩⟩
  body := .mk [
    .op .nat query ⟨[], []⟩ [2, 0],
    .op .nat query ⟨[], []⟩ [2, 1],
    .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [1, 0])] 0

/-- A fold: its claim is a handle, the prover commits to the next layer, the verifier draws a
position, the decision asks the two there, and the output claim is the handle of the next. -/
def fold : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [agree.signature]
  packages := []
  protocols := []
  signature := { naturals := 0, roles := [prover, verifier], claim := handle, output := handle,
                 transcript := .tuple [handle, position], decisionInterface := ⟨[query], []⟩ }
  body := .mk [
    .sendOracle 0 layer.key ⟨[], []⟩ 1,
    .coin 1 position,
    .tell 0 [] [4, 1, 0],
    .shared (.compute unit (.tuple []))] [2, 0, 0]

def foldLinked : ResolvedDescription :=
  .mk fold 0 [] [] [(.mk agree 0 [] [] [] [], [])] [] []

/-- A loop of folds from a first layer: each round is called at the handle that the one before
gave, and after the loop the callee `probe` is called at the last. -/
def folds : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := [fold.signature, probe.signature]
  signature := { naturals := 1, roles := [prover, verifier], claim := unit, output := unit,
                 transcript := .tuple [handle,
                   .sequence (.tuple [.tuple [handle, position]]) (.parameter 0),
                   .tuple [position]],
                 decisionInterface := ⟨[query], []⟩ }
  body := .mk [
    .sendOracle 0 layer.key ⟨[], []⟩ 1,
    .loop (.parameter 0) [⟨.everyone, handle, 0⟩] []
      (.mk [.invoke 0 [] [0, 1] 0 [3, 2] handle [unit, unit] (.tuple [handle, position])] [2]),
    .own 0 (.compute unit (.tuple [])),
    .invoke 1 [] [0, 1] 2 [0, 4] unit [unit, unit] (.tuple [position])] [2, 1, 0]

def foldsLinked : ResolvedDescription :=
  .mk folds 0 [] [] [] [] [(foldLinked, []), (probeLinked, [])]

/-! ## In the class -/

/-- The loop of committed rounds, as exported. -/
def layeredExport : Exported vocabulary := ⟨layeredLinked, by decide +kernel⟩

/-- The description with a plain value, as exported. -/
def valuedExport : Exported vocabulary := ⟨valuedLinked, by decide +kernel⟩

/-- The callee, as exported. -/
def probeExport : Exported vocabulary := ⟨probeLinked, by decide +kernel⟩

/-- The caller, as exported. -/
def callerExport : Exported vocabulary := ⟨callerLinked, by decide +kernel⟩

/-- The fold, as exported. -/
def foldExport : Exported vocabulary := ⟨foldLinked, by decide +kernel⟩

/-- The loop of folds, as exported. -/
def foldsExport : Exported vocabulary := ⟨foldsLinked, by decide +kernel⟩

end

end DemonstrandumTests.Layers
