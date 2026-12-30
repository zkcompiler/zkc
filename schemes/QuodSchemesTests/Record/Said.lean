module

import QuodSchemes.EqualLogarithm.Published
import QuodSchemes.OpenedEntry.Instance
import QuodSchemes.Record.OverLine.Soundness
import QuodSchemes.SumCheck.Published
import QuodSchemesTests.EqualLogarithm.Text.Meaning
import QuodSchemesTests.EqualRatioLine.Record
import QuodSchemesTests.EqualRatioLine.Text.Meaning
import QuodSchemesTests.OpenedEntry.Text.Meaning
import QuodSchemesTests.RepeatedRound.Record
import QuodSchemesTests.RepeatedRound.Text.Meaning
import QuodSchemesTests.SumCheck.Text.Meaning
import QuodSchemesTests.Support.InstanceAsSaid
import QuodTests.Support.KernelRfl

/-!
# The published instances, and what their texts say

Each scheme that the library publishes is the record of a text. Its instance and its prover are made
of programs that mean what the text says of the scheme (`logarithm_as_said`, `ratio_as_said`,
`rounds_as_said`, `entry_as_said`, `sums_as_said`). Each is the theorem of the text (`code_as_said`)
and that the record makes the two, with nothing else said of a program. The repeated round and the
four schemes of the text of sum-check have this at every size at which the record makes an instance
(`rounds_as_said_of_made`, `sums_as_said`).

An instance or a prover that the record does not make is not made as the text says
(`not_said_of_not_made`). Nor is anything made as a text says under a name of no scheme, or where
two declarations of the text have one name (`not_said_of_unnamed`). What a relation says does not
show in what a record makes: with a relation that always holds, the record of the repeated round
makes the same instance and the same prover (`lax_made`). That record is not of the text
(`lax_apart`). Nor do the operators of a unit show there. At a catalogue whose records say none, the
equal ratio has the same instance and the same prover (`unsigned_made`), and they are not made as
its text says (`unsigned_apart`).
-/

namespace QuodSchemesTests.Record.Said

open Demonstrandum Demonstrandum.Text Quod.Datum QuodSchemes Support.InstanceAsSaid
open Quod.Frontend (parse)
open QuodLibrary (catalogue provers)

/-- **The equality of two logarithms.** -/
theorem logarithm_as_said : MadeAsSaid EqualLogarithm.equal_logarithm.vocabulary
    (file_characters% "../../QuodSchemes/EqualLogarithm/equal_logarithm.quod") key% "Line"
    EqualLogarithm.Line.scheme catalogue provers EqualLogarithm.deployed.1
    EqualLogarithm.deployed.2 :=
  .of_says EqualLogarithm.Text.code_as_said EqualLogarithm.Published.made
    (names := ⟨key% "Exchange", [key% "P"], key% "SameLogarithm"⟩)
    (by decide +kernel) (by kernel_rfl)
    (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- **The equal ratio over the line.** -/
theorem ratio_as_said : MadeAsSaid EqualRatioLine.equal_ratio_line.vocabulary
    (file_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod") key% "Line"
    EqualRatioLine.Line.scheme catalogue provers
    (EqualRatioLine.deployed 64 QuodLibrary.Arithmetic.Primes.p25519 32)
    (EqualRatioLine.proverCode 64) :=
  .of_says EqualRatioLine.Text.code_as_said EqualRatioLine.Record.made
    (names := ⟨key% "Exchange", [key% "P"], key% "SameRatio"⟩)
    (by decide +kernel) (by kernel_rfl)
    (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- **The repeated round**, at every number of rounds and every size of a challenge at which its
record makes an instance. -/
theorem rounds_as_said_of_made {naturals : List Nat} {whole : Instance} {prover : Resolved}
    (made : RepeatedRound.Rounds.scheme.made naturals catalogue provers = some (whole, prover)) :
    MadeAsSaid RepeatedRound.repeated_round.vocabulary
      (file_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod") key% "Rounds"
      RepeatedRound.Rounds.scheme catalogue provers whole prover :=
  .of_says RepeatedRound.Text.code_as_said made
    (names := ⟨key% "Repeated", [key% "P"], key% "Valid"⟩)
    (by cases catalogue.assembly _ _ <;> rfl) (by kernel_rfl)
    (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- So it is with the one that is published by itself, at two rounds and challenges of a whole
byte. -/
theorem rounds_as_said : MadeAsSaid RepeatedRound.repeated_round.vocabulary
    (file_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod") key% "Rounds"
    RepeatedRound.Rounds.scheme catalogue provers (RepeatedRound.deployed 2 255)
    RepeatedRound.proverCode :=
  rounds_as_said_of_made RepeatedRound.Record.made

/-- **The opened entry**, which commits to its message. -/
theorem entry_as_said : MadeAsSaid OpenedEntry.opened_entry.vocabulary
    (file_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod") key% "Entry"
    OpenedEntry.Entry.scheme catalogue provers OpenedEntry.deployed OpenedEntry.proverCode :=
  .of_says OpenedEntry.Text.code_as_said OpenedEntry.made
    (names := ⟨key% "Opening", [key% "P"], key% "Zero"⟩)
    (by decide +kernel) (by kernel_rfl)
    (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- The units of a record over the line and one field declare what the text of sum-check does, at
every capacity. -/
theorem sums_held {text : Scheme}
    (over : OverLine.overField text 64 QuodLibrary.Arithmetic.Primes.p25519 32 = true)
    (capacity : Nat) :
    (catalogue.assembly text.choices capacity).all (·.1.holds SumCheck.sum_check.vocabulary) =
      true := by
  obtain ⟨wide, room, kinds, _, _, all, carries, slot, computes, given⟩ :=
    OverLine.of_overField over
  rw [Catalogue.assembly,
    OverLine.placed_units 64 capacity _ 32 room all carries slot wide computes given]
  dsimp only
  split
  · rfl
  split
  · change (PlacedUnit.vocabulary text.choices.kinds _).holds _ = true
    rw [kinds]
    rfl
  · rfl

set_option maxRecDepth 100000 in
/-- **The four schemes of the text of sum-check**, each at every size at which its record makes an
instance. They are said together, so the kernel reads the text once. -/
theorem sums_as_said {naturals : List Nat} {whole : Instance} {prover : Resolved} :
    ∀ one ∈ [(key% "Table", SumCheck.Table.scheme), (key% "Tree", SumCheck.Tree.scheme),
        (key% "CircuitAt", SumCheck.CircuitAt.scheme), (key% "Circuit", SumCheck.Circuit.scheme)],
      one.2.made naturals catalogue provers = some (whole, prover) →
        MadeAsSaid SumCheck.sum_check.vocabulary
          (file_characters% "../../QuodSchemes/SumCheck/sum_check.quod") one.1 one.2 catalogue
          provers whole prover := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun made => .of_says SumCheck.Text.code_as_said made
      (names := ⟨key% "Sum", [key% "P"], key% "Adds"⟩) (sums_held (by decide +kernel) _)
      ?_ ?_ rfl ?_ ?_ ?_ ?_,
    fun made => .of_says SumCheck.Text.code_as_said made
      (names := ⟨key% "Product", [key% "P"], key% "Multiplies"⟩) (sums_held (by decide +kernel) _)
      ?_ ?_ rfl ?_ ?_ ?_ ?_,
    fun made => .of_says SumCheck.Text.code_as_said made
      (names := ⟨key% "OutputAt", [key% "P"], key% "ComputesAt"⟩) (sums_held (by decide +kernel) _)
      ?_ ?_ rfl ?_ ?_ ?_ ?_,
    fun made => .of_says SumCheck.Text.code_as_said made
      (names := ⟨key% "Output", [key% "P"], key% "Computes"⟩) (sums_held (by decide +kernel) _)
      ?_ ?_ rfl ?_ ?_ ?_ ?_⟩ <;> kernel_rfl

/-! ## What the record does not make, or the text does not declare -/

section

variable {small : Vocabulary} {characters : List Nat} {name : Key}

/-- What a record does not make is not made as a text says, whatever the text is. -/
theorem not_said_of_not_made {text : Scheme} {whole : Instance} {prover : Resolved}
    (apart : text.made whole.naturals catalogue provers ≠ some (whole, prover)) :
    ¬ MadeAsSaid small characters name text catalogue provers whole prover :=
  fun said => apart said.1

-- The instance of the repeated round, said to be at naturals where the record makes none.
example : ¬ MadeAsSaid small characters name RepeatedRound.Rounds.scheme catalogue provers
    { RepeatedRound.deployed 2 255 with naturals := [2, 250] } RepeatedRound.proverCode :=
  not_said_of_not_made (by decide +kernel)

-- The equal ratio with a slot of 96 bytes for a challenge, where the record has 64.
example : ¬ MadeAsSaid small characters name EqualRatioLine.Line.scheme catalogue provers
    (EqualRatioLine.deployed 96 QuodLibrary.Arithmetic.Primes.p25519 32)
    (EqualRatioLine.proverCode 96) :=
  not_said_of_not_made (by decide +kernel)

-- The verifier in the place of the prover.
example : ¬ MadeAsSaid small characters name EqualRatioLine.Line.scheme catalogue provers
    (EqualRatioLine.deployed 64 QuodLibrary.Arithmetic.Primes.p25519 32)
    (EqualRatioLine.deployed 64 QuodLibrary.Arithmetic.Primes.p25519 32).verifier :=
  not_said_of_not_made (by decide +kernel)

/-- Where a text names nothing under a name, nothing is made as it says. -/
theorem not_said_of_unnamed {text : Scheme} {whole : Instance} {prover : Resolved}
    (unnamed : (parse characters).toOption.bind (schemeNames? · name) = none) :
    ¬ MadeAsSaid small characters name text catalogue provers whole prover := by
  rintro ⟨-, _, _, _, declared, -⟩
  exact nomatch unnamed.symm.trans declared

-- The name of the protocol, under which the text declares no scheme.
example {text : Scheme} {whole : Instance} {prover : Resolved} :
    ¬ MadeAsSaid small
      (file_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod") key% "Repeated"
      text catalogue provers whole prover :=
  not_said_of_unnamed (by kernel_rfl)

end

/-! ## Two declarations with one name -/

/-- The text of the repeated round with a second protocol under a name, whose roles have others. -/
local macro "second% " name:str : term => do
  let more := "protocol " ++ name.getString ++ "<count: nat, top: nat> roles(Q, public W)(
        claim: bool @(Q, W), guess: index<top + 1> @Q):
    said <- send guess to W
    guard @W holds(claim)

relation Valid of Repeated: claim\n"
  `(changed_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod"
    "relation Valid of Repeated: claim\n" $(Lean.Syntax.mkStrLit more))

/-- The text with a second scheme under a name, of the same protocol. -/
local macro "twice% " name:str : term => do
  let more := "scheme " ++ name.getString ++ " of Repeated:
    relation = Valid
    deployment = channel(format = 0)

scheme Rounds of Repeated:\n"
  `(changed_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod"
    "scheme Rounds of Repeated:\n" $(Lean.Syntax.mkStrLit more))

/-- **Nothing is named where two declarations have one name.** With a second protocol or a second
scheme under another name the names are those of the text as it is. There are none where the second
has the name of the first. The parser takes each of the four texts. That two declarations have two
names is asked by what reads its result. -/
example : [second% "Other", twice% "Other", second% "Repeated", twice% "Rounds"].map
      (fun text => (parse text).toOption.map (schemeNames? · key% "Rounds")) =
    [some (some ⟨key% "Repeated", [key% "P"], key% "Valid"⟩),
      some (some ⟨key% "Repeated", [key% "P"], key% "Valid"⟩), some none, some none] := by
  kernel_rfl

-- So the published instance is not made as a text says that declares the scheme twice.
example {small : Vocabulary} : ¬ MadeAsSaid small (twice% "Rounds") key% "Rounds"
    RepeatedRound.Rounds.scheme catalogue provers (RepeatedRound.deployed 2 255)
    RepeatedRound.proverCode :=
  not_said_of_unnamed (by kernel_rfl)

/-- What such a text says of the name is what it says of the last declaration, here of the protocol
with the other roles. -/
example (I : Interpretation RepeatedRound.repeated_round.vocabulary) :
    [second% "Other", second% "Repeated"].map (fun text => (parse text).toOption.bind fun file => do
      let (_, played) ← (Names.ofFile (I := I) catalogue.records file).protocols.lookup
        key% "Repeated"
      return (← played [2, 255]).roles) =
    [some [key% "P", key% "V"], some [key% "Q", key% "W"]] := by kernel_rfl

/-! ## Another relation -/

/-- A relation at the types of that of the repeated round, which holds of each claim with each
witness: the claim is itself. -/
def always : Resolved :=
  .mk { RepeatedRound.Valid.code with
    body := .mk [.compute .bool (.function key% "data.eq" ⟨[], [.bool]⟩ [1, 1])] 0 } 0 [] [] [] []

/-- The record of the repeated round with that relation. -/
def lax : Scheme := { RepeatedRound.Rounds.scheme with relation := always }

/-- It makes the instance and the prover that are published. -/
theorem lax_made : lax.made [2, 255] catalogue provers =
    some (RepeatedRound.deployed 2 255, RepeatedRound.proverCode) := by decide +kernel

/-- **A record with a relation that always holds is not of the text**, whatever instance and prover
it makes: the text says one thing of the relation, and that does not hold of a claim that is
false. -/
theorem lax_apart (whole : Instance) (prover : Resolved) :
    ¬ MadeAsSaid RepeatedRound.repeated_round.vocabulary
      (file_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod") key% "Rounds"
      lax catalogue provers whole prover := by
  rintro ⟨-, names, _, a, declared, -, wrong⟩
  obtain rfl : (⟨key% "Repeated", [key% "P"], key% "Valid"⟩ : SchemeNames) = names :=
    Option.some.inj (Eq.trans (by kernel_rfl) declared)
  obtain ⟨_, _, held, -⟩ := id wrong
  have same := ((SaysAt.of_says (says_of_operators RepeatedRound.Text.code_as_said (by kernel_rfl))
    a.model.interpretation held).unique wrong
    (one := RepeatedRound.Valid.linked) (other := always) (subject := .definition key% "Valid")
    (naturals := [2, 255]) (mem_of_codeOf (by kernel_rfl)) (mem_of_codeOf (by kernel_rfl)) rfl
    rfl).2 (false, (⟨0, by decide⟩ : Fin 256), ())
  have here : meaning a.model.interpretation RepeatedRound.Valid.linked [2, 255]
      [.bool false, .nat 0] = PFunctor.FreeM.pure (.bool false) := by kernel_rfl
  have there : meaning a.model.interpretation always [2, 255] [.bool false, .nat 0] =
      PFunctor.FreeM.pure (.bool true) := by kernel_rfl
  nomatch here.symm.trans (Eq.trans same there)

/-! ## Other operators -/

-- A unit gives a text its operators where the instance has the unit: beside what the repeated round
-- chooses, which is the line alone, the text of the equal ratio has none.
example : operators? (recordsOf catalogue RepeatedRound.Rounds.scheme.choices)
    (file_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod") = some [] := by
  kernel_rfl

/-- The catalogue of the library, with records that say no operator of a unit. -/
def unsigned : Catalogue := catalogue.map fun unit =>
  { record := { unit.record with operators := [] }
    meaning := unit.meaning
    lawful := fun use capacity placed means =>
      let lawful := unit.lawful use capacity placed means
      { declared := lawful.declared
        counted := lawful.counted
        provided := lawful.provided
        apart := lawful.apart
        checks := lawful.checks
        kept := lawful.kept
        told := lawful.told
        asks := lawful.asks } }

/-- There the record of the equal ratio makes the instance and the prover that are published. -/
theorem unsigned_made : EqualRatioLine.Line.scheme.made [] unsigned provers =
    some (EqualRatioLine.deployed 64 QuodLibrary.Arithmetic.Primes.p25519 32,
      EqualRatioLine.proverCode 64) := by decide +kernel

/-- **Nothing is made there as the text says**: the text writes `*`, and no record says what that
is. -/
theorem unsigned_apart (whole : Instance) (prover : Resolved) :
    ¬ MadeAsSaid EqualRatioLine.equal_ratio_line.vocabulary
      (file_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod") key% "Line"
      EqualRatioLine.Line.scheme unsigned provers whole prover := by
  rintro ⟨made, names, _, a, declared, -, file, parsed, _, checked, functions, -, each⟩
  obtain rfl : (⟨key% "Exchange", [key% "P"], key% "SameRatio"⟩ : SchemeNames) = names :=
    Option.some.inj (Eq.trans (by kernel_rfl) declared)
  obtain ⟨_, is, -, all⟩ := each ⟨.definition key% "SameRatio", EqualRatioLine.Line.scheme.relation⟩
    (by simp)
  cases is
  obtain ⟨said, there, -⟩ := all [] rfl
  rw [(Scheme.of_made made).2.1] at there
  have unsaid : ((parse (file_characters%
      "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod")).toOption.bind fun file =>
        (Names.ofFile (I := a.model.interpretation.over _ checked functions)
          (recordsOf unsigned EqualRatioLine.Line.scheme.choices) file).subject
            (.definition key% "SameRatio") []) = none := by kernel_rfl
  rw [parsed] at unsaid
  exact Option.some_ne_none _ (there.symm.trans unsaid)

end QuodSchemesTests.Record.Said
