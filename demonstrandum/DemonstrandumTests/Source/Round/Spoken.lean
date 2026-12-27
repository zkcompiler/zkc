module

import Demonstrandum.Bridge.World.Coins
import Demonstrandum.Source.Round.Spoken
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Trits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Two plain rounds, and their provers

The theorem on the prover of a plain round (`Demonstrandum.Source.Round.Prover.of_spoken`) at two
descriptions over the integers modulo three, with their sum and their product.

**A prover that returns a value** (`halves`). A claim that a number is a sum of two products,
`p = x₀ * g₀ + x₁ * g₁`, becomes the claim of one product. The prover returns the factor of the
claim that is left, `x₀ + c * x₁`, which depends on the challenge `c`. Its author says what holds of
that claim and of that factor (`halving_completes`), and the library gives it of what the run
returns, as the round that comes next takes it (`halving_called`).

**What is refused.** The prover of `answers` knows a factor `x`, and its response to a challenge `c`
is its nonce and a second number: `c * x` in the right round, and `c` alone in the wrong one. The
class does not tell the two apart (`answered_isSpoken`). What does:

- The author's part of the right round is given (`right_completes`). That of the wrong round cannot
  be, whatever is asked of what the prover returns (`wrong_incomplete`): its run is refused, by the
  kernel at one nonce and one challenge (`wrong_fails`).
- **The speaker has to be the one that projection gives.** Beside the verifier of the right round
  its own speaker passes (`right_passes`) and that of the wrong round does not (`other_fails`).

**What the theorem needs beside the author's part**, which is given in each of these:

- the number of sizes and of addresses that the description has, since the run is a fault at
  another (`size_needed`, `addresses_needed`);
- in a loop, a prover that asks no sample, since nothing there answers one (`unsampled_needed`);
- a prover of the class. Where the nonce of the right round comes from an operation of the prover's
  own that is no sample (`advised`), what answers it may give nothing (`class_needed`).
-/

namespace DemonstrandumTests.Source.Round.Spoken

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

/-! ## What both are written with -/

/-- The numbers: the integers modulo three. -/
abbrev Z : Type := ZMod 3

abbrev unit : Ty := Core.unit
abbrev number : Ty := .primitive key% "number"

/-- An operation of a role's own that is no sample: it gives a number. -/
def advice : OperationDecl := ⟨.declared key% "advice", ⟨0, []⟩, [], number⟩

/-- The vocabulary: the numbers, their sum and their product, and the operation. -/
def vocabulary : Vocabulary where
  types := [⟨key% "number", true⟩]
  functions := [
    ⟨key% "sum", ⟨0, []⟩, [number, number], number, false, false⟩,
    ⟨key% "product", ⟨0, []⟩, [number, number], number, false, false⟩]
  operations := [advice]
  kinds := []

/-- Each number is written in one byte. -/
def I : Interpretation vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Z
  inhabited := fun _ => ⟨0⟩
  functions := (.total fun _ (left, right, ()) => HAdd.hAdd (α := Z) (β := Z) left right,
    .total fun _ (left, right, ()) => HMul.hMul (α := Z) (β := Z) left right, ())
  formats := DemonstrandumTests.trits
  readers := ReadersAligned.empty rfl

instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf I type) :=
  (⟨fun _ _ => (inferInstance : SampleableType (Fin 3))⟩ : Sampling I).uniform type

/-- A number as a value. -/
def value (number : Z) : Val I.carrier := .primitive key% "number" number

def plus (left right : Nat) : Expression := .function key% "sum" ⟨[], []⟩ [left, right]
def times (left right : Nat) : Expression := .function key% "product" ⟨[], []⟩ [left, right]

/-- The public verifier, which draws the challenge. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-! ## A prover that returns a value -/

/-- The claim is `(g₀, g₁, p)` and the witness `(x₀, x₁)`. The prover says `(x₀ * g₁, x₁ * g₀)`,
is given `c` and returns `x₀ + c * x₁`. The claim that is left is `c * g₀ + g₁` with the number
`x₀ * g₁ + c * (p + c * (x₁ * g₀))`, which is to be a product of it. -/
def halves : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [
      ⟨false, .tuple [number, number], number, ⟨[], []⟩, [.fixed Core.send.key], []⟩, verifier]
    claim := .tuple [number, number, number]
    output := .tuple [number, number]
    transcript := .tuple [.tuple [number, number], number]
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .own 0 (.compute number (.project 1 0)),
    .own 0 (.compute number (.project 2 1)),
    .shared (.compute number (.project 4 0)),
    .shared (.compute number (.project 5 1)),
    .own 0 (.compute number (times 3 0)),
    .own 0 (.compute number (times 3 2)),
    .own 0 (.compute (.tuple [number, number]) (.tuple [1, 0])),
    .send 0 (.tuple [number, number]) 0,
    .coin 1 number,
    .own 0 (.compute number (times 0 7)),
    .own 0 (.compute number (plus 9 0)),
    .shared (.compute number (times 2 8)),
    .shared (.compute number (plus 0 8)),
    .shared (.compute number (.project 15 2)),
    .shared (.compute number (.project 6 1)),
    .shared (.compute number (times 6 0)),
    .shared (.compute number (plus 2 0)),
    .shared (.compute number (times 8 0)),
    .shared (.compute number (.project 10 0)),
    .shared (.compute number (plus 0 1)),
    .shared (.compute (.tuple [number, number]) (.tuple [7, 0]))] [0, 10, 21]

/-- The round as an export. -/
def halving : Exported vocabulary :=
  ⟨.mk halves 0 [] [] [] [] [], by decide +kernel, by decide +kernel⟩

theorem halving_isPlain : Round.isPlain halving.description = true := by decide +kernel
theorem halving_isSpoken : Round.isSpoken halving.description = true := by decide +kernel
theorem halving_unsampled : Round.samples halving.description = false := by decide +kernel

/-- What the author says of the claim that is left and of what the prover returns: the second part
of the claim is the product of the first part and the factor. -/
def Factor (output : Z × Z × Unit) (results : Z × Unit) : Prop :=
  output.2.1 = results.1 * output.1

/-- **The author's part**: the prover returns the factor of the claim that is left. -/
theorem halving_completes (g₀ g₁ x₀ x₁ : Z) :
    Round.Completes I halving [] ((g₀, g₁, x₀ * g₀ + x₁ * g₁, ()) : Z × Z × Z × Unit)
      (((x₀, x₁, ()), ()) : (Z × Z × Unit) × Unit) Factor := by
  refine .of_steps (by cbv) ?_
  intro (c : Z)
  exact ⟨(c * g₀ + g₁, x₀ * g₁ + c * (x₀ * g₀ + x₁ * g₁ + c * (x₁ * g₀)), ()), (x₀ + c * x₁, ()),
    rfl, rfl, (by ring : x₀ * g₁ + c * (x₀ * g₀ + x₁ * g₁ + c * (x₁ * g₀)) =
      (x₀ + c * x₁) * (c * g₀ + g₁))⟩

/-- **What a caller takes of it**: at the addresses of its players the run passes the hearing of
the round, and what it returns is the factor of the claim that the decision accepts. -/
theorem halving_called (answers : QueryImpl (Asks I) Id) (g₀ g₁ x₀ x₁ : Z)
    (prover verifier : Nat) (answer : QueryImpl (signature I) (OptionT ProbComp)) :
    FailsAtMost answer uniformly
      ((halving.detailed I (decode I.carrier) answers []).hearing
        (.tuple [value g₀, value g₁, value (x₀ * g₀ + x₁ * g₁)]))
      (simulateQ (classify I) (halving.description.run I [0] [prover, verifier]
        [.tuple [value g₀, value g₁, value (x₀ * g₀ + x₁ * g₁)], .tuple [value x₀, value x₁]]))
      (fun packet mine => ∃ g p x : Z, p = x * g ∧
        mine = .tuple [Source.wireOf packet, .tuple [value g, value p], .tuple [value x]] ∧
        (halving.detailed I (decode I.carrier) answers []).accepts
          (.tuple [value g₀, value g₁, value (x₀ * g₀ + x₁ * g₁)]) packet
          (.tuple [value g, value p])) 0 :=
  ((Round.Prover.of_spoken halving rfl halving_isPlain halving_isSpoken).called rfl halving_isPlain
    halving_unsampled answers (halving_completes g₀ g₁ x₀ x₁) [prover, verifier] rfl answer).mono
    (fun _ _ _ _ ⟨(g, p, ()), (x, ()), same, factor, _, accepted⟩ =>
      ⟨g, p, x, factor, same, accepted⟩) le_rfl

/-! ## A right response and a wrong one -/

/-- The check of a response. -/
def checks : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.tuple [number, number], number, number, number], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute number (.project 3 0),
    .compute number (.project 4 1),
    .compute number (times 2 1),
    .compute number (times 4 1),
    .compute number (plus 6 0),
    .compute .bool (.function key% "data.eq" ⟨[], [number]⟩ [2, 0])] 0

/-- A proof that the prover knows the factor `x` of a claim `(g, x * g)`. It has its nonce from the
operation `asked` of its own. Its response is the nonce and the value that stands at `added`: the
product of the challenge and the factor at 0, and the challenge at 1. -/
def answers (asked : OperationKey) (statics : StaticArgs) (added : Nat) : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [checks.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [
      ⟨false, number, unit, ⟨[asked], []⟩, [.fixed Core.send.key], []⟩, verifier]
    claim := .tuple [number, number]
    output := unit
    transcript := .tuple [number, number, number]
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .perform 0 number asked statics [],
    .own 0 (.compute number (.project 3 0)),
    .own 0 (.compute number (times 1 0)),
    .send 0 number 0,
    .coin 1 number,
    .own 0 (.compute number (times 0 6)),
    .own 0 (.compute number (plus 5 added)),
    .send 0 number 0,
    .tell 0 [] [10, 4, 3, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- A description with the check that it calls. -/
def checking (description : Description) : ResolvedDescription :=
  .mk description 0 [] [] [(.mk checks 0 [] [] [] [], [])] [] []

/-- It with a sample as the nonce. -/
def answered (added : Nat) : ResolvedDescription :=
  checking (answers Core.sample.key ⟨[], [number]⟩ added)

def right : Exported vocabulary := ⟨answered 0, by decide +kernel, by decide +kernel⟩
def wrong : Exported vocabulary := ⟨answered 1, by decide +kernel, by decide +kernel⟩

theorem answered_isPlain : ∀ added ∈ [0, 1], Round.isPlain (answered added) = true := by
  decide +kernel

/-- Both are in the class. -/
theorem answered_isSpoken : ∀ added ∈ [0, 1], Round.isSpoken (answered added) = true := by
  decide +kernel

/-- **What the check means.** -/
theorem check_meaning (g u a c z : Z) :
    meaning I (.mk checks 0 [] [] [] []) [] [.tuple [value g, value u], value a, value c, value z] =
      pure (.bool (decide (z * g = a + c * u))) := rfl

/-- **The author's part of the right round**, at any list of sizes. -/
theorem right_completes (sizes : List Nat) (g x : Z) :
    Round.Completes I right sizes ((g, x * g, ()) : Z × Z × Unit) ((x, ()) : Z × Unit)
      fun _ _ => True := by
  refine .of_steps (by cbv) ?_
  intro (r : Z) (c : Z)
  exact ⟨Round.valueOf_of_holds (check_meaning g (x * g) (r * g) c (r + c * x))
    (decide_eq_true (by ring)), (), ((), ()), rfl, rfl, trivial⟩

/-! ## A run of the kernel -/

/-- The type of the nonce and of the challenge. -/
def coin : CoinTypeOf vocabulary := ⟨.primitive key% "number", by decide +kernel⟩

/-- A choice of a value of each type that gives one number at the type of the numbers. -/
noncomputable def always (value : Z) (type : CoinTypeOf vocabulary) : CoinOf I type :=
  if same : type = coin then same ▸ (show CoinOf I coin from value)
  else Classical.choice (SampleableType.nonempty (CoinOf I type))

/-- Whether a speaker at a chosen challenge, no operation of its own answered, says and awaits what
a hearing hears, up to a transcript that a test takes. -/
noncomputable def takes {Transcript α : Type}
    (hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) Transcript)
    (test : Transcript → Bool) (challenge : Z) (speaker : LineSpeaking I α) : Bool :=
  match Speaking.said (⟨fun _ => none⟩ : QueryImpl (signature I) Option)
      (fun _ type => some (always challenge type)) speaker [] with
  | some (_, path) =>
    match hearing.advance path with
    | some (.done transcript) => test transcript
    | _ => false
  | none => false

/-- **What passes with no error is taken at every challenge**, by every test that takes what the
bound says of a transcript. So one challenge at which it is not taken refutes the bound. -/
theorem takes_of_passes {Transcript α : Type}
    {hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) Transcript}
    {speaker : LineSpeaking I α} {good : Transcript → α → Prop}
    (passes : FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly hearing speaker good 0)
    {test : Transcript → Bool}
    (takesGood : ∀ transcript mine, good transcript mine → test transcript = true)
    (challenge : Z) : takes hearing test challenge speaker = true := by
  obtain ⟨mine, path, transcript, ended, reached, holds⟩ :=
    FailsAtMost.chosen passes fun _ => always challenge
  unfold takes
  rw [ended]
  simp only [reached, takesGood _ _ holds]

/-- Whether the run of the prover of either round is taken by the hearing and the decision of its
round, at the claim that two is the factor of one and two, the nonce two and the challenge one. -/
noncomputable def ran (added : Nat) : Bool :=
  takes (Round.hears (Round.Reading.names (decode I.carrier)) Round.byName
      (benchOf I (answered added) []) (Round.scaleOf (answered added) [])
      (Round.publicView (answered added)).body.steps [] [.tuple [value 1, value 2]])
    (fun values => (Round.gives (.names (Round.nothingKnown I)) (answered added) []
      ((1, 2, ()) : Z × Z × Unit) values).isSome) 1
    (simulateQ (classify I) (resolved I (fun _ => always 2)
      ((answered added).run I (Round.speakers (answered added)) [0, 1]
        [.tuple [value 1, value 2], value 2])))

/-- The kernel takes the right response, `2 + 1 * 2`, and refuses the wrong one, `2 + 1`. -/
theorem ran_right : ran 0 = true := by kernel_rfl
theorem ran_wrong : ran 1 = false := by kernel_rfl

/-- **The prover of the wrong round does not pass it**, whatever is asked of what it returns. -/
theorem wrong_fails (holds : El I.carrier (Round.outputType wrong.description []) →
      ElAll I.carrier (Round.resultTypes wrong.description []) → Prop) :
    ¬ Round.Passes (.values I) wrong [] [0, 1] (fixedly ⟨fun _ => none⟩) (fun _ => always 2)
      ((1, 2, ()) : Z × Z × Unit) ((2, ()) : Z × Unit) holds := fun passes =>
  Bool.false_ne_true (ran_wrong.symm.trans (takes_of_passes passes.values
    (fun _ _ ⟨_, _, _, gave, _⟩ => congrArg Option.isSome gave) 1))

/-- **The author's part of the wrong round cannot be given**, whatever is asked of what the prover
returns: by the library it would pass. -/
theorem wrong_incomplete (holds : El I.carrier (Round.outputType wrong.description []) →
      ElAll I.carrier (Round.resultTypes wrong.description []) → Prop) :
    ¬ Round.Completes I wrong [] ((1, 2, ()) : Z × Z × Unit) ((2, ()) : Z × Unit) holds :=
  fun completes => wrong_fails holds ((Round.Prover.of_spoken wrong rfl
    (answered_isPlain 1 (by decide)) (answered_isSpoken 1 (by decide))).passes completes (.values I)
      (Round.Writing.values_writes (answered_isPlain 1 (by decide))) [0, 1] rfl _ _)

/-! ## Another speaker, over the line -/

/-- The programs of the public verifier of the right round. -/
def hearing : Resolved := (right.description.hearer? vocabulary).get (by decide +kernel)
def decision : Resolved :=
  (right.description.roleProgram? vocabulary .decide).get (by decide +kernel)

/-- The program that projection gives of the speaking role of each round. -/
def rightSpeaker : Resolved := (right.description.roleProgram? vocabulary
  (.live (Round.speakers right.description))).get (by decide +kernel)
def wrongSpeaker : Resolved := (wrong.description.roleProgram? vocabulary
  (.live (Round.speakers wrong.description))).get (by decide +kernel)

/-- That a program passes beside the verifier of the right round over the line, at a claim and a
factor. -/
def PassesLine (speaker : Resolved) (answer : QueryImpl (signature I) (OptionT ProbComp))
    (tape : Tape I) (g u x : Z) : Prop :=
  let line := valueInteraction I hearing decision [] (Round.claimType right.description [])
  FailsAtMost answer uniformly (line.hearing ((g, u, ()) : Z × Z × Unit))
    (simulateQ (classify I) (resolved I tape
      (meaning I speaker [0, 1] [.tuple [value g, value u], value x])))
    (fun transcript _ => line.accepts ((g, u, ()) : Z × Z × Unit) transcript ()) 0

/-- **The speaker of the right round passes**, at every claim that its factor makes true. -/
theorem right_passes (answer : QueryImpl (signature I) (OptionT ProbComp)) (tape : Tape I)
    (g x : Z) : PassesLine rightSpeaker answer tape g (x * g) x :=
  (Round.Prover.of_spoken right rfl (answered_isPlain 0 (by decide))
    (answered_isSpoken 0 (by decide))).accepts rfl (answered_isPlain 0 (by decide))
    (Option.some_get _).symm (Option.some_get _).symm (Option.some_get _).symm
    (right_completes [] g x) answer tape

/-- Whether the kernel takes a program there, at the claim, the nonce and the challenge of
`ran`. -/
noncomputable def ranLine (speaker : Resolved) : Bool :=
  takes ((valueInteraction I hearing decision [] (Round.claimType right.description [])).hearing
      ((1, 2, ()) : Z × Z × Unit))
    (fun transcript => (Round.valueOf I (Round.nothingKnown I)
      (meaning I decision [] [.tuple [value 1, value 2], transcript])).isSome) 1
    (simulateQ (classify I) (resolved I (fun _ => always 2)
      (meaning I speaker [0, 1] [.tuple [value 1, value 2], value 2])))

theorem ranLine_right : ranLine rightSpeaker = true := by kernel_rfl
theorem ranLine_wrong : ranLine wrongSpeaker = false := by kernel_rfl

/-- **The speaker of the wrong round does not**, beside the same verifier and at a claim at which
the author's part of the right round is given. So the theorem over the line needs the premise that
the speaker is the program which projection gives of the round. -/
theorem other_fails :
    ¬ PassesLine wrongSpeaker (fixedly ⟨fun _ => none⟩) (fun _ => always 2) 1 2 2 := fun passes =>
  Bool.false_ne_true (ranLine_wrong.symm.trans (takes_of_passes passes
    (fun _ _ ⟨_, returned⟩ => congrArg Option.isSome (Round.valueOf_of_pure returned)) 1))

/-! ## What the theorem needs beside the author's part -/

/-- **The number of sizes is needed**: with one more than the description has, the author's part of
the right round is given still (`right_completes`), and its run is a fault. -/
theorem size_needed : ¬ Round.Prover I right [0] := fun prover =>
  Bool.false_ne_true (Eq.trans (by kernel_rfl) (takes_of_passes
    (prover.passes (right_completes [0] 1 2) (.values I)
      (Round.Writing.values_writes (answered_isPlain 0 (by decide))) [0, 1] rfl
      (fixedly ⟨fun _ => none⟩) fun _ => always 2).values (test := fun _ => true)
        (fun _ _ _ => rfl) 1))

/-- **The number of addresses is needed**: with one address for the two roles the run of the right
round is a fault. -/
theorem addresses_needed :
    ¬ Round.Passes (.values I) right [] [0] (fixedly ⟨fun _ => none⟩) (fun _ => always 2)
      ((1, 2, ()) : Z × Z × Unit) ((2, ()) : Z × Unit) fun _ _ => True := fun passes =>
  Bool.false_ne_true (Eq.trans (by kernel_rfl) (takes_of_passes passes.values
    (test := fun _ => true) (fun _ _ _ => rfl) 1))

/-- **In a loop the prover has to ask no sample**: with no tape nothing answers the nonce of the
right round, and its run does not pass, though nothing is asked of what it returns. -/
theorem unsampled_needed (answers : QueryImpl (Asks I) Id) :
    ¬ FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
      ((right.detailed I (decode I.carrier) answers []).hearing (.tuple [value 1, value 2]))
      (simulateQ (classify I) (right.description.run I (Round.speakers right.description) [0, 1]
        [.tuple [value 1, value 2], value 2])) (fun _ _ => True) 0 := fun passes =>
  Bool.false_ne_true (Eq.trans (by kernel_rfl) (takes_of_passes passes
    (test := fun _ => true) (fun _ _ _ => rfl) 1))

/-- The right round with its nonce from the operation that is no sample. -/
def advised : Exported vocabulary :=
  ⟨checking (answers advice.key ⟨[], []⟩ 0), by decide +kernel, by decide +kernel⟩

/-- It is a plain round, and outside the class of the prover. -/
theorem advised_outside : Round.isPlain advised.description = true ∧
    Round.isSpoken advised.description = false := by decide +kernel

/-- Its author's part is given as that of the right round is. -/
theorem advised_completes (g x : Z) :
    Round.Completes I advised [] ((g, x * g, ()) : Z × Z × Unit) ((x, ()) : Z × Unit)
      fun _ _ => True := by
  refine .of_steps (by cbv) ?_
  intro (r : Z) (c : Z)
  exact ⟨Round.valueOf_of_holds (check_meaning g (x * g) (r * g) c (r + c * x))
    (decide_eq_true (by ring)), (), ((), ()), rfl, rfl, trivial⟩

/-- **The class is needed**: where nothing answers the operation, the run does not pass. -/
theorem class_needed : ¬ Round.Prover I advised [] := fun prover =>
  Bool.false_ne_true (Eq.trans (by kernel_rfl) (takes_of_passes
    (prover.passes (advised_completes 1 2) (.values I)
      (Round.Writing.values_writes advised_outside.1) [0, 1] rfl (fixedly ⟨fun _ => none⟩)
      fun _ => always 2).values (test := fun _ => true) (fun _ _ _ => rfl) 1))

end DemonstrandumTests.Source.Round.Spoken
