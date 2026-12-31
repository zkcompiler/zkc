module

import Demonstrandum.Source.Round.Sent
import Demonstrandum.Source.Round.Spoken
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Taken
import DemonstrandumTests.Support.Trits
import Mathlib.Tactic.FinCases
import Quod.Datum.Binders
import Quod.Description.Linked
import Quod.Description.Check

/-!
# The wire of a committed matrix

A description with the wire of a committed matrix with a linear check (`matrix`), at four naturals:
the number of mixes, the number of rows, the number of columns less one, and the number of
positions. The prover commits to a matrix by its columns. The verifier draws a weight for each row
in each mix, as one row of challenges. The prover says the mixed rows in the clear. The verifier
draws the positions, as a second row of challenges. The told check asks the commitment for the
column at each position, and compares its mix at the weights of each mix with what the prover
said there.

Its types are those that the line admits today: a weight is a natural below sixteen and an entry
is a natural, for the line has no element of a field as a challenge. So the description has the
wire and the decision of the committed matrix and not its mathematics, which is over a field and a
code; no bound is proved of it here. What is tested is the form.

- **In the class, by the kernel**, at symbolic sizes, and not plain.
- **Read off**: the wire is the commitment, the row of the weights, the mixed rows said and the
  row of the positions. The first row has as many rounds as the mixes times the rows, and the wire
  has two blocks.
- **The author's part, stated with two errors**: the conditions by their places
  (`matrixPoints`), one error for the weights and one for the positions (`matrixErrors`), and what
  the author owes of them (`Demonstrandum.Source.Round.Points.Sound`), which the kernel spells out
  (`matrix_owes_iff`): a message keeps a condition that held before it, and each row carries one
  bound, over the whole row.
- **It reaches the library** (`matrixRoute`): from what the author owes, the route from the
  ideal game, whose error charges the two blocks at the larger of the two errors. The code of
  the description, with its committed message and its two rows of challenges, is its round by the
  theorem for the class (`Demonstrandum.Source.Round.Code.of_round`), so the author's part is the
  one premise.
- **The prover of the round** (`matrix_prover`), at symbolic sizes, by the theorem for its class
  (`Demonstrandum.Source.Round.Prover.of_round`). It commits, is given a row, computes with it, says
  what it computed and is given a second row. Its wire asks two things of a deployment over a
  commitment (`matrix_writes`): that a commitment serves the label of the matrix, and that the
  formats read back the mixed rows. That the round completes is shown at one mix, one row, one
  column and one position, at every matrix and every weight (`matrix_completes`), and so its run
  passes the round there, at names over chunks (`matrix_passes`).
- **A prover that is refused** (`shiftedLinked`): the same description, linked with a computation of
  the prover's that says every entry of the mixed rows one too high. What everyone sees is the same,
  and both classes hold it (`shifted_classes`). At the same sizes its author's part cannot be given,
  at every matrix (`shifted_incomplete`).
- **Both provers at one place.** No deployment is built here, so what the wire asks of one is met
  at a stand-in, which serves every label and at which nothing is committed or opened
  (`DemonstrandumTests.standIn`). The run of the first prover passes there (`matrix_passing`), and
  that of the second does not (`shifted_fails`).
-/

namespace DemonstrandumTests.Source.Round.Matrix

open Demonstrandum Demonstrandum.Opening Demonstrandum.Source Quod.Datum Quod.Datum.Binders
open OracleSpec OracleComp

/-! ## The description -/

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- The first natural: the number of mixes. -/
abbrev mixes : Size := .parameter 0

/-- The second natural: the number of rows of the matrix. -/
abbrev rows : Size := .parameter 1

/-- The number of columns: the third natural and one. A position among the columns is a
challenge, and the check admits a coin type at a bound that is positive as it is written. -/
abbrev width : Size := (Size.parameter 2).add (.literal 1)

/-- The fourth natural: the number of positions. -/
abbrev samples : Size := .parameter 3

/-- The naturals of the description, as it gives them to its slots. -/
abbrev static : List Size := [mixes, rows, .parameter 2, samples]

/-- A column of a matrix of a number of rows. -/
def column (count : Size) : Ty := .sequence .nat count

/-- **The kind of the matrix**: at a number of rows and a number of columns, the columns, read one
column at a position. -/
def columns : KindDecl where
  key := key% "columns"
  statics := ⟨2, []⟩
  payload := .sequence (column (.parameter 0)) (.parameter 1)
  index := .bounded (.parameter 1)
  answer := column (.parameter 0)
  read := Core.sequenceItem.key
  readArgs := ⟨[.parameter 1], [column (.parameter 0)]⟩

/-- The vocabulary: the kind. -/
def vocabulary : Vocabulary := ⟨[], [], [], [columns]⟩

/-- A weight. -/
def weight : Ty := .bounded (.literal 16)

/-- A position among the columns. -/
def position : Ty := .bounded width

/-- The handle of the matrix. -/
def handle : Ty := .handle columns.key [rows, width] []

/-- What the first row leaves in the transcript: a weight for each row in each mix. -/
def weights : Ty := .sequence (.tuple [weight]) (mixes.mul rows)

/-- The weights of the mixes, mix by mix. -/
def chunked : Ty := .sequence (.sequence (.tuple [weight]) rows) mixes

/-- A mixed row: an entry for each column. -/
def mixedRow : Ty := .sequence .nat width

/-- The mixed rows, one for each mix. -/
def mixed : Ty := .sequence mixedRow mixes

/-- What the second row leaves in the transcript: the positions. -/
def sampled : Ty := .sequence (.tuple [position]) samples

/-- The prover's matrix, by its columns. -/
def witness : Ty := .sequence (column rows) width

/-- The mix of a column at the weights of one mix: from a start, the sum of each weight times the
entry of its row. The mix of the matrix is the one from zero. -/
def mixCode {V : Type} (start : Nat) (values drawn : V) (rest : V → Code V) : Code V :=
  .compute .nat (.natural (.literal start)) fun first =>
  .loop (.tuple [.nat, .sequence unit rows]) rows .nat first [values, drawn] unit
    (fun current => .item fun entry => .item fun scale => .code (
      .compute weight (.project scale 0) fun factor =>
      .compute .nat (.function Core.boundedNatural.key ⟨[.literal 16], []⟩ [factor]) fun number =>
      .compute .nat (.function Core.natMul.key ⟨[], []⟩ [number, entry]) fun product =>
      .compute .nat (.function Core.natAdd.key ⟨[], []⟩ [current, product]) fun next =>
      .compute unit (.tuple []) fun nothing =>
      .compute (.tuple [.nat, unit]) (.tuple [next, nothing]) .ret)) fun summed =>
  .compute .nat (.project summed 0) rest

/-- The weights, mix by mix. -/
def chunksCode {V : Type} (drawn : V) (rest : V → Code V) : Code V :=
  .compute chunked (.function Core.sequenceChunks.key ⟨[mixes, rows], [.tuple [weight]]⟩ [drawn])
    rest

/-- The prover's computation: the mixed rows of its matrix at the weights, the mix of every column
at the weights of each mix, from a start. -/
def mixAllCode {V : Type} (start : Nat) (held drawn : V) : Code V :=
  chunksCode drawn fun chunks =>
  .compute unit (.tuple []) fun nothing =>
  .loop (.tuple [unit, mixed]) mixes unit nothing [chunks] mixedRow
    (fun carried => .item fun chunk => .code (
      .loop (.tuple [unit, mixedRow]) width unit carried [held] .nat
        (fun inner => .item fun values => .code (
          mixCode start values chunk fun sum =>
          .compute (.tuple [unit, .nat]) (.tuple [inner, sum]) .ret)) fun row =>
      .compute mixedRow (.project row 1) fun entries =>
      .compute (.tuple [unit, mixedRow]) (.tuple [carried, entries]) .ret)) fun all =>
  .compute mixed (.project all 1) .ret

/-- The prover's computation from a start, at the four naturals. -/
def mixAll (start : Nat) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨4, [witness, weights], mixed, ⟨[], []⟩⟩
  body := (mixAllCode (V := Nat) start 0 1).body 2

/-- **The told check**: at each position, the column of the matrix there is asked, and its mix at
the weights of each mix is compared with the entry of the mixed row that the prover said. Its
parameters are the handle, the weights, the mixed rows and the positions. -/
def acceptsCode {V : Type} (name drawn said places : V) : Code V :=
  chunksCode drawn fun chunks =>
  .compute .bool (.boolean true) fun yes =>
  .loop (.tuple [.bool, .sequence unit samples]) samples .bool yes [places] unit
    (fun passed => .item fun item => .code (
      .compute position (.project item 0) fun place =>
      .op (column rows) (.ofKind columns.key .query) ⟨[rows, width], []⟩ [name, place]
        fun values =>
      .loop (.tuple [.bool, .sequence unit mixes]) mixes .bool passed [chunks, said] unit
        (fun met => .item fun chunk => .item fun row => .code (
          mixCode 0 values chunk fun sum =>
          .compute .nat (.function Core.sequenceItem.key ⟨[width], [.nat]⟩ [row, place])
            fun told =>
          .compute .bool (.function Core.dataEq.key ⟨[], [.nat]⟩ [sum, told]) fun same =>
          .compute .bool (.function Core.boolAnd.key ⟨[], []⟩ [met, same]) fun kept =>
          .compute unit (.tuple []) fun nothing =>
          .compute (.tuple [.bool, unit]) (.tuple [kept, nothing]) .ret)) fun compared =>
      .compute .bool (.project compared 0) fun kept =>
      .compute unit (.tuple []) fun nothing =>
      .compute (.tuple [.bool, unit]) (.tuple [kept, nothing]) .ret)) fun done =>
  .compute .bool (.project done 0) .ret

/-- The told check, at the four naturals. It asks the kind. -/
def accepts : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨4, [handle, weights, mixed, sampled], .bool, ⟨[.ofKind columns.key .query], []⟩⟩
  body := (acceptsCode (V := Nat) 0 1 2 3).body 4

/-- The prover, whose witness is the matrix: it commits to it and says the mixed rows. -/
def prover : Role :=
  ⟨false, witness, unit, ⟨[], []⟩, [.fixed (.ofKind columns.key .send), .fixed Core.send.key], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- **The description**: the prover commits to the matrix, the verifier draws the weights in one
row, the prover computes the mixed rows and says them, the verifier draws the positions in a
second row, and the check is told. -/
def matrix : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [accepts.signature, (mixAll 0).signature]
  packages := []
  protocols := []
  signature := { naturals := 4, roles := [prover, verifier], claim := unit, output := unit,
                 transcript := .tuple [handle, weights, mixed, sampled],
                 decisionInterface := ⟨[.ofKind columns.key .query], []⟩ }
  body := .mk [
    .sendOracle 0 columns.key ⟨[rows, width], []⟩ 1,
    .loop (mixes.mul rows) [] [] (.mk [.coin 1 weight] []),
    .own 0 (.call mixed 1 static [3, 0]),
    .send 0 mixed 0,
    .loop samples [] [] (.mk [.coin 1 position] []),
    .tell 0 static [4, 3, 1, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The description linked with its check and with the prover's computation. -/
def matrixLinked : ResolvedDescription :=
  .mk matrix 0 [] [] [(.mk accepts 0 [] [] [] [], []), (.mk (mixAll 0) 0 [] [] [] [], [])] [] []

/-- It is typed, and its public verifier only hears and draws. -/
def matrixExport : Exported vocabulary := ⟨matrixLinked, by decide +kernel⟩

/-- **The same description, linked with a prover's computation that mixes from one**: the prover
says every entry of the mixed rows one too high. -/
def shiftedLinked : ResolvedDescription :=
  .mk matrix 0 [] [] [(.mk accepts 0 [] [] [] [], []), (.mk (mixAll 1) 0 [] [] [] [], [])] [] []

/-- It is typed too, and its public verifier only hears and draws. -/
def shiftedExport : Exported vocabulary := ⟨shiftedLinked, by decide +kernel⟩

/-! ## In the class, and what is read off -/

theorem matrix_isRound : Round.isRound matrixLinked = true := by decide +kernel

/-- It is no plain round, for it commits to a message. -/
example : Round.isPlain matrixLinked = false := by decide +kernel

/-- What everyone sees: the commitment, the row of the weights, the mixed rows said, the row of
the positions, the told check and the computation of the output. The prover's own computation is
not among them. -/
example : (Round.publicView matrixLinked).body.steps =
    [.hearHandle columns.key ⟨[rows, width], []⟩,
      .loop (mixes.mul rows) [] [] (.mk [.given weight] []), .hear mixed,
      .loop samples [] [] (.mk [.given position] []), .check 0 static [3, 2, 1, 0],
      .shared (.compute unit (.tuple []))] := rfl

section Sizes

variable (count height last positions : Nat)

/-- The scale of a run, at the four naturals. -/
abbrev scale : Round.Scale := Round.scaleOf matrixLinked [count, height, last, positions]

/-- The label of the commitment, at the sizes of the run. -/
abbrev label : OracleLabel :=
  (scale count height last positions).label columns.key ⟨[rows, width], []⟩

/-- **The wire**: the commitment, the row of the weights, the mixed rows said and the row of the
positions, each at the sizes of the run. -/
theorem matrix_wire : Round.wire matrixLinked [count, height, last, positions] =
    [.committed (label count height last positions),
      .row ((scale count height last positions).size (mixes.mul rows))
        (Round.rowTypes (scale count height last positions) (mixes.mul rows) [.given weight]),
      .said ((scale count height last positions).type [] mixed),
      .row ((scale count height last positions).size samples)
        (Round.rowTypes (scale count height last positions) samples [.given position])] := by rfl

/-- The first row has a weight for each row in each mix, -/
example : (scale count height last positions).size (mixes.mul rows) = count * height :=
  (Size.value_eq [count, height, last, positions] (mixes.mul rows)).symm

/-- and the second a position for each sample. -/
example : (scale count height last positions).size samples = positions :=
  (Size.value_eq [count, height, last, positions] samples).symm

/-- The matrix that is committed has the rows and the columns of the run. -/
example : label count height last positions =
    ⟨columns.key, [(scale count height last positions).size rows,
      (scale count height last positions).size width], []⟩ := rfl

/-- **The wire has two blocks of challenges**: the weights and the positions. -/
example : Round.blocks false (Round.wire matrixLinked [count, height, last, positions]) = 2 := rfl

end Sizes

/-! ## The author's part, stated with two errors -/

variable {I : Interpretation vocabulary} {At : OracleLabel → Type}

section Author

variable (count height last positions : Nat)

/-- The weights of a run: a weight for each round of the first row. -/
abbrev Weights (I : Interpretation vocabulary) : Type :=
  (round : Fin ((scale count height last positions).size (mixes.mul rows))) →
    ElAll I.carrier (Round.rowTypes (scale count height last positions) (mixes.mul rows)
      [.given weight] round)

/-- The mixed rows that a run says. -/
abbrev Mixed (I : Interpretation vocabulary) : Type :=
  El I.carrier ((scale count height last positions).type [] mixed)

/-- The positions of a run: a position for each round of the second row. -/
abbrev Positions (I : Interpretation vocabulary) : Type :=
  (round : Fin ((scale count height last positions).size samples)) →
    ElAll I.carrier (Round.rowTypes (scale count height last positions) samples
      [.given position] round)

/-- **The conditions of the committed matrix, by their places**: before the commitment; after it,
of what is committed; after the weights; after the mixed rows said; and after the positions. -/
def matrixPoints (start : Prop) (committed : At (label count height last positions) → Prop)
    (weighed : At (label count height last positions) → Weights count height last positions I →
      Prop)
    (said : At (label count height last positions) → Weights count height last positions I →
      Mixed count height last positions I → Prop)
    (sampled : At (label count height last positions) → Weights count height last positions I →
      Mixed count height last positions I → Positions count height last positions I → Prop) :
    Round.Points I At false (Round.wire matrixLinked [count, height, last, positions]) :=
  (start, fun payload => (committed payload, fun drawn => (weighed payload drawn, fun told =>
    (said payload drawn told, fun places => sampled payload drawn told places))))

/-- **The two errors**: one for the weights and one for the positions. -/
def matrixErrors (weightsError positionsError : ENNReal) :
    Round.Errors false (Round.wire matrixLinked [count, height, last, positions]) :=
  (weightsError, positionsError, ())

/-- The first block stands after the commitment, and the second after the mixed rows said. -/
example (weightsError positionsError : ENNReal) :
    [1, 2].map (matrixErrors count height last positions weightsError positionsError).at =
      [weightsError, positionsError] := rfl

variable [∀ type, SampleableType (CoinOf I type)]

/-- **What the conditions and the two errors owe**, spelled out: the commitment and the mixed rows
said keep a condition that held before them; each row draws a challenge; where the condition
before the weights does not hold, the one after uniform weights holds with at most the first
error; and where the condition before the positions does not hold, the one after uniform positions
holds with at most the second. -/
theorem matrix_owes_iff (start : Prop) (committed : At (label count height last positions) → Prop)
    (weighed : At (label count height last positions) → Weights count height last positions I →
      Prop)
    (said : At (label count height last positions) → Weights count height last positions I →
      Mixed count height last positions I → Prop)
    (sampled : At (label count height last positions) → Weights count height last positions I →
      Mixed count height last positions I → Positions count height last positions I → Prop)
    (weightsError positionsError : ENNReal) :
    (matrixPoints count height last positions start committed weighed said sampled).Sound
        (matrixErrors count height last positions weightsError positionsError) ↔
      ∀ payload, (committed payload → start) ∧
        (∃ round, Round.rowTypes (scale count height last positions) (mixes.mul rows)
          [.given weight] round ≠ []) ∧
        (∀ coins : Round.Drawable vocabulary
            (Round.wire matrixLinked [count, height, last, positions]).tail,
          ¬ committed payload →
          Pr{let drawn ← Round.drawRow I _ _ coins.1}[weighed payload drawn] ≤ weightsError) ∧
        ∀ drawn told, (said payload drawn told → weighed payload drawn) ∧
          (∃ round, Round.rowTypes (scale count height last positions) samples
            [.given position] round ≠ []) ∧
          (∀ coins : Round.Drawable vocabulary
              (Round.wire matrixLinked [count, height, last, positions]).tail.tail.tail,
            ¬ said payload drawn told →
            Pr{let places ← Round.drawRow I _ _ coins.1}[sampled payload drawn told places]
              ≤ positionsError) ∧
          ∀ _ : Positions count height last positions I, True := by
  refine forall_congr' fun payload => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (forall_congr' fun coins => imp_congr_right fun _ => ?_) (forall_congr' fun drawn =>
      forall_congr' fun told => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (forall_congr' fun coins => imp_congr_right fun _ => ?_) Iff.rfl)))))
  · exact Iff.of_eq (congrArg (· ≤ weightsError)
      (Round.prEvent_after_last (Round.drawRow I _ _ coins.1) (weighed payload)))
  · exact Iff.of_eq (congrArg (· ≤ positionsError)
      (Round.prEvent_after_last (Round.drawRow I _ _ coins.1) (sampled payload drawn told)))

end Author

/-! ## From the author's part to the library's route -/

section Route

variable {Payload : OracleLabel → Type}
  [∀ type, SampleableType (CoinOf I type)] [DecidableEq (Val I.carrier)]
  {ι : Type} {prim : OracleSpec.{0, 0} ι} {Com Evidence : OracleLabel → Type}
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  (provider : Opening.Rules prim Com Payload (QueryPosition I) (AnswerOf I) Evidence)
  (drawing : Drawing (CoinTypeOf vocabulary) (CoinOf I))
  {sizes : List Nat} {valid : El I.carrier (Round.claimType matrixLinked sizes) → Prop}

/-- **The route of the committed matrix, from its author's part**: no player of the ideal game
wins at a claim that is not valid but with the errors of the two blocks. The code of the
description is its round by the theorem for the class. -/
noncomputable def matrixRoute (sized : sizes.length = 4)
    (argument : Round.Argument (Round.Behind.payloads provider.read) matrixLinked sizes valid
      fun _ => True) (profile : Nat) {largest : ENNReal}
    (within : argument.errors.Within largest) :
    Route ((matrixExport.names I (heardChunk I profile) sizes).idealGame Com provider.read drawing
      (fun claim => ∃ witness, Round.reads I _ valid claim witness)) [] :=
  argument.route provider drawing (.of_round matrixExport sized matrix_isRound) sized
    (Round.hearsHandles_heardChunk I profile) (Round.hearsPlain_heardChunk I profile)
    (fun _ => trivial) within

/-- **Its error charges the two blocks**, at the larger of the two errors. -/
example (count height last positions : Nat)
    (argument : Round.Argument (Round.Behind.payloads provider.read) matrixLinked
      [count, height, last, positions] valid fun _ => True) (profile : Nat) {largest : ENNReal}
    (within : argument.errors.Within largest) (budget : Budget) :
    (matrixRoute provider drawing rfl argument profile within).error budget [] =
      ((budget cells + 2 : Nat) : ENNReal) * (drawing.ratio * largest) := rfl

/-- The two errors are within the larger of them. -/
example (count height last positions : Nat) (weightsError positionsError : ENNReal) :
    (matrixErrors count height last positions weightsError positionsError).Within
      (max weightsError positionsError) :=
  ⟨le_max_left _ _, le_max_right _ _, trivial⟩

end Route

/-! ## The prover of the round -/

/-- **What the prover does**: it commits to its matrix, is given the row of the weights, computes
the mixed rows and says them, is given the row of the positions, passes the check and computes the
output. -/
def proverView : View := ⟨[witness, unit], .mk [
  .sayHandle columns.key ⟨[rows, width], []⟩ 0,
  .loop (mixes.mul rows) [] [] (.mk [.given weight] []),
  .own (.call mixed 1 static [2, 0]),
  .say mixed 0,
  .loop samples [] [] (.mk [.given position] []),
  .check 0 static [4, 3, 1, 0],
  .shared (.compute unit (.tuple []))] [0, 0]⟩

theorem matrix_view : Round.speakingView matrixLinked = proverView := by rfl

/-- It is of the class of the prover of a round, -/
theorem matrix_isSpoken : Round.isSpoken matrixLinked = true := by decide +kernel

/-- **so it is the prover of its round**, at every four naturals. -/
theorem matrix_prover [∀ type, SampleableType (CoinOf I type)]
    (count height last positions : Nat) :
    Round.Prover I matrixExport [count, height, last, positions] :=
  .of_round matrixExport rfl matrix_isRound matrix_isSpoken

/-- **What its wire asks of a deployment over a commitment**: that a commitment serves the label of
the matrix, and that the formats read back the mixed rows. -/
theorem matrix_writes {count height last positions : Nat} {g : Grounds} {profile : Nat}
    (served : g.serves (label count height last positions) = true)
    (back : ∀ value : Mixed count height last positions I,
      ReadsBack (I := I) profile (encode I.carrier _ value)) :
    ∀ entry ∈ Round.wire matrixLinked [count, height, last, positions],
      (Round.Writing.sent I g profile).Writes entry := by
  rw [matrix_wire]
  refine Round.Writing.sent_writes (fun _ member => ?_) fun _ member => ?_
  · obtain rfl := by simpa using member
    exact served
  · obtain rfl := by simpa using member
    exact back

/-! ### At one mix, one row, one column and one position -/

/-- The matrix of one row and one column, with an entry. -/
def single (entry : Nat) : El I.carrier ((scale 1 1 0 1).type [] witness) := fun _ _ => entry

/-- The row of one weight. -/
def weighing (value : Fin 16) : Weights 1 1 0 1 I := fun _ => (value, ())

/-- The row of one position, the only one. -/
def placing : Positions 1 1 0 1 I := fun round => (⟨0, by revert round; decide +kernel⟩, ())

/-- Every row of weights is that of one weight, -/
theorem weighing_all (weights : Weights 1 1 0 1 I) : ∃ value, weights = weighing value :=
  ⟨(weights ⟨0, by decide +kernel⟩).1, funext fun round => by
    have same : Subsingleton (Fin ((scale 1 1 0 1).size (mixes.mul rows))) := by
      rw [show (scale 1 1 0 1).size (mixes.mul rows) = 1 by decide +kernel]
      infer_instance
    obtain rfl := Subsingleton.elim round ⟨0, by decide +kernel⟩
    rfl⟩

/-- and every row of positions is the one position. -/
theorem placing_all (places : Positions 1 1 0 1 I) : places = placing :=
  have one : ∀ round : Fin ((scale 1 1 0 1).size samples), Size.eval (scale 1 1 0 1).naturals
      [round.val, (scale 1 1 0 1).size samples - round.val - 1] width = 1 := by decide +kernel
  funext fun round => Prod.ext
    (Fin.ext (Nat.lt_one_iff.mp ((places round).1.isLt.trans_eq (one round)))) rfl

/-- **What the prover computes**: the product of the weight and the entry, over the start. -/
theorem mixAll_single (start entry : Nat) (value : Fin 16) :
    meaning I (.mk (mixAll start) 0 [] [] [] []) [1, 1, 0, 1]
      [encode I.carrier ((scale 1 1 0 1).type [] witness) (single entry),
        encode I.carrier (Round.rowType _ (Round.rowTypes (scale 1 1 0 1) (mixes.mul rows)
          [.given weight])) (weighing value)] =
      pure (.sequence #[.sequence #[.nat (start + value.val * entry)]]) := by
  fin_cases value <;> kernel_rfl

/-- **What the check means behind its handle**: whether that product, of the entry that is
committed, is what was said. -/
theorem accepts_single (entry told : Nat) (value : Fin 16) :
    judgedBy I ((Round.Behind.payloads I.read).answers
        [⟨label 1 1 0 1, (single entry : El I.carrier ((scale 1 1 0 1).type [] witness))⟩])
      (meaning I (.mk accepts 0 [] [] [] []) [1, 1, 0, 1]
        [Round.handleAt (label 1 1 0 1) 0,
          encode I.carrier (Round.rowType _ (Round.rowTypes (scale 1 1 0 1) (mixes.mul rows)
            [.given weight])) (weighing value),
          .sequence #[.sequence #[.nat told]],
          encode I.carrier (Round.rowType _ (Round.rowTypes (scale 1 1 0 1) samples
            [.given position])) (placing (I := I))]) =
      pure (.bool (true && (true && decide (0 + value.val * entry = told)))) := by
  fin_cases value <;> kernel_rfl

/-- **The author's part of the prover**: the round completes at every matrix, whatever the weight
and the position. -/
theorem matrix_completes (entry : Nat) :
    Round.Completes I matrixExport [1, 1, 0, 1] () (single entry, ()) fun _ _ => True := by
  refine .of_steps matrix_view (Exists.intro (single entry) (And.intro rfl ?_))
  intro weights
  obtain ⟨value, rfl⟩ := weighing_all weights
  refine Exists.intro _ (And.intro (Round.valueOf_of_pure (mixAll_single 0 entry value)) ?_)
  intro places
  obtain rfl := placing_all places
  exact And.intro (Round.valueOf_eq_some.mpr ((accepts_single entry _ value).trans (by simp)))
    (Exists.intro () (Exists.intro ((), ()) ⟨rfl, rfl, trivial⟩))

/-- **So the run of the prover passes the round**, at names over chunks, at every matrix, every
tape, the addresses of a caller and whatever answers an operation of its own. -/
theorem matrix_passes [∀ type, SampleableType (CoinOf I type)] {g : Grounds} {profile : Nat}
    (served : g.serves (label 1 1 0 1) = true)
    (back : ∀ value : Mixed 1 1 0 1 I, ReadsBack (I := I) profile (encode I.carrier _ value))
    (entry : Nat) (addresses : List Nat) (counted : addresses.length = 2)
    (answer : QueryImpl (signature I) (OptionT ProbComp)) (tape : Tape I) :
    Round.Passes (.sent I g profile) matrixExport [1, 1, 0, 1] addresses answer tape ()
      (single entry, ()) fun _ _ => True :=
  (matrix_prover 1 1 0 1).passes (matrix_completes entry) _ (matrix_writes served back) addresses
    counted answer tape

/-! ### A prover that is refused -/

/-- What everyone sees of the shifted round is what everyone sees of the matrix, -/
example : Round.publicView shiftedLinked = Round.publicView matrixLinked := rfl

/-- and it is in both classes too, so its speaking role is the prover of its round. -/
theorem shifted_classes : Round.isRound shiftedLinked = true ∧
    Round.isSpoken shiftedLinked = true := by decide +kernel

/-- **The author's part of the shifted prover cannot be given**, at every matrix of one entry and
whatever is asked of the output claim: it says one more than the product, and the check of the one
position compares that with the product. -/
theorem shifted_incomplete (entry : Nat)
    (holds : El I.carrier (Round.outputType shiftedLinked [1, 1, 0, 1]) →
      ElAll I.carrier (Round.resultTypes shiftedLinked [1, 1, 0, 1]) → Prop) :
    ¬ Round.Completes I shiftedExport [1, 1, 0, 1] () (single entry, ()) holds := by
  intro completes
  obtain ⟨payload, same, owed⟩ := completes.owed
  obtain rfl : single entry = payload := Option.some.inj ((decode_encode I.carrier _ _).symm.trans
    ((congrArg (decode I.carrier _) (Option.some.inj same)).trans (decode_encode I.carrier _ _)))
  obtain ⟨said, saidIs, owed⟩ := owed (weighing 0)
  obtain rfl := Option.some.inj
    ((Round.valueOf_of_pure (mixAll_single 1 entry 0)).symm.trans saidIs)
  have judged := (accepts_single entry (1 + (0 : Fin 16).val * entry) 0).symm.trans
    (Round.valueOf_eq_some.mp (owed placing).1)
  have equal := Val.bool.inj (Option.some.inj (Option.some.inj (congrArg OptionT.run judged)))
  simp at equal

/-! ### Both at a stand-in that meets both conditions -/

/-- The integers below three at every key, each written as a byte. No type of the description is
primitive, so it has no value of them. -/
def plainly : Interpretation vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Fin 3
  inhabited := fun _ => ⟨0⟩
  functions := ()
  formats := trits
  readers := ReadersAligned.of_check rfl

instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf plainly type) :=
  (⟨fun _ _ => (inferInstance : SampleableType (Fin 3))⟩ : Sampling plainly).uniform type

/-- What is written of the round at the stand-in, where every label is served. -/
abbrev writing := Round.Writing.sent plainly (standIn fun _ => true) 0

/-- The types of a weight and of the one position. -/
def weighed : CoinTypeOf vocabulary := ⟨.bounded 16, by decide +kernel⟩
def placed : CoinTypeOf vocabulary := ⟨.bounded 1, by decide +kernel⟩

/-- The weight one and the one position. -/
noncomputable def drawing (type : CoinTypeOf vocabulary) : CoinOf plainly type :=
  if same : type = weighed then same ▸ (⟨1, by decide⟩ : Fin 16)
  else choosing (coin := placed) (⟨0, by decide⟩ : Fin 1) type

/-- Whether the run of either prover at the entry two is taken by the hearing and the decision of
its round. -/
noncomputable def ran (linked : ResolvedDescription)
    (witnesses : ElAll plainly.carrier (Round.witnessTypes linked [1, 1, 0, 1]))
    (claim : El plainly.carrier (Round.claimType linked [1, 1, 0, 1])) : Bool :=
  takesRound writing linked [1, 1, 0, 1] [0, 1] (fun _ => drawing) drawing claim witnesses

/-- The kernel takes that of the matrix, -/
theorem ran_matrix : ran matrixLinked (single 2, ()) () = true := by kernel_rfl
/-- and refuses that of the shifted prover, which says three where the product is two. -/
theorem ran_shifted : ran shiftedLinked (single 2, ()) () = false := by kernel_rfl

/-- **The run of the prover passes at the stand-in**, at every matrix of one entry: both premises
of `matrix_passes` hold there. -/
theorem matrix_passing (entry : Nat) (tape : Tape plainly) :
    Round.Passes writing matrixExport [1, 1, 0, 1] [0, 1] (fixedly ⟨fun _ => none⟩) tape ()
      (single entry, ()) fun _ _ => True :=
  matrix_passes rfl (fun _ => readsBack_of_formats (trits_readsBack 0) _) entry [0, 1] rfl _ tape

/-- **That of the shifted prover does not**, whatever is asked of the output claim. -/
theorem shifted_fails (holds : El plainly.carrier (Round.outputType shiftedLinked [1, 1, 0, 1]) →
      ElAll plainly.carrier (Round.resultTypes shiftedLinked [1, 1, 0, 1]) → Prop) :
    ¬ Round.Passes writing shiftedExport [1, 1, 0, 1] [0, 1] (fixedly ⟨fun _ => none⟩)
      (fun _ => drawing) () (single 2, ()) holds :=
  not_passes (exported := shiftedExport) ran_shifted holds

end DemonstrandumTests.Source.Round.Matrix
