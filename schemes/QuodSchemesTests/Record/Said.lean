module

import QuodSchemes.EqualLogarithm.Published
import QuodSchemes.OpenedEntry.Instance
import QuodSchemes.Record.OverLine.Soundness
import QuodSchemes.SumCheck.Published
import QuodSchemesTests.EqualLogarithm.Text.Meaning
import QuodSchemesTests.OpenedEntry.Text.Meaning
import QuodSchemesTests.SumCheck.Text.Meaning
import QuodSchemesTests.Support.InstanceAsSaid
import QuodTests.Support.KernelRfl

/-!
# The published instances, and what their texts say

Each scheme that the library publishes is the record of a text. Its instance and its prover are made
of programs that mean what the text says of the scheme (`logarithm_as_said`, `entry_as_said`,
`sums_as_said`). Each is the theorem of the text (`code_as_said`) and that the record makes the two,
with nothing else said of a program. The four schemes of the text of sum-check have this at every
size at which the record makes an instance.

An instance or a prover that the record does not make is not made as the text says
(`not_said_of_not_made`). Nor is anything made as a text says under a name of no scheme, or where
two declarations of the text have one name (`not_said_of_unnamed`). What a relation says does not
show in what a record makes: with a relation that always holds, the record of the opened entry
makes the same instance and the same prover (`lax_made`). That record is not of the text
(`lax_apart`). Nor do the operators of a unit show there. At a catalogue whose records say none, the
equality of two logarithms has the same instance and the same prover (`unsigned_made`), and they are
not made as its text says (`unsigned_apart`).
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

/-- **The opened entry**, which commits to its message. -/
theorem entry_as_said : MadeAsSaid OpenedEntry.opened_entry.vocabulary
    (file_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod") key% "Entry"
    OpenedEntry.Entry.scheme catalogue provers OpenedEntry.deployed OpenedEntry.proverCode :=
  .of_says OpenedEntry.Text.code_as_said OpenedEntry.made
    (names := ⟨key% "Opening", [key% "P"], key% "Zero"⟩)
    (by decide +kernel) (by kernel_rfl)
    (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- The units of a record over the line and the arithmetic of one field declare what the text of
sum-check does, at every capacity. -/
theorem sums_held {text : Scheme}
    (over : OverLine.overUnit text 64
      (QuodLibrary.Arithmetic.unitAt QuodLibrary.Arithmetic.Primes.p25519 32) = true)
    (capacity : Nat) :
    (catalogue.assembly text.choices capacity).all (·.1.holds SumCheck.sum_check.vocabulary) =
      true := by
  obtain ⟨wide, takes, kinds, _, _, all, carries, slot, named, given⟩ :=
    OverLine.of_overUnit over
  rw [Catalogue.assembly,
    OverLine.placed_units 64 capacity _ takes all carries slot wide named given]
  dsimp only
  split
  · rfl
  split
  · change (PlacedUnit.vocabulary text.choices.kinds _).holds _ = true
    rw [kinds]
    rfl
  · rfl

set_option maxRecDepth 50000 in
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

-- The instance of the opened entry, said to be at a natural, where the record makes none.
example : ¬ MadeAsSaid small characters name OpenedEntry.Entry.scheme catalogue provers
    { OpenedEntry.deployed with naturals := [2] } OpenedEntry.proverCode :=
  not_said_of_not_made (by decide +kernel)

/-- The opened entry with a slot of 64 bytes for a natural, where the record has 32. -/
def widened : Option (Instance × Resolved) :=
  { OpenedEntry.Entry.scheme with choices := { OpenedEntry.Entry.scheme.choices with
      carrier := .line [3] ⟨key% "line", QuodLibrary.Transport.record.name, [64],
        [.named key% "sha2-256.mgf1"]⟩ } }.made [] catalogue provers

-- That is an instance with a prover, and not those of the record.
example : widened.isSome = true := by decide +kernel
example : ¬ MadeAsSaid small characters name OpenedEntry.Entry.scheme catalogue provers
    (widened.getD (OpenedEntry.deployed, OpenedEntry.proverCode)).1
    (widened.getD (OpenedEntry.deployed, OpenedEntry.proverCode)).2 :=
  not_said_of_not_made (by decide +kernel)

-- The verifier in the place of the prover.
example : ¬ MadeAsSaid small characters name OpenedEntry.Entry.scheme catalogue provers
    OpenedEntry.deployed OpenedEntry.deployed.verifier :=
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
      (file_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod") key% "Opening"
      text catalogue provers whole prover :=
  not_said_of_unnamed (by kernel_rfl)

end

/-! ## Two declarations with one name -/

/-- The text of the opened entry with a second protocol under a name, whose roles have others. -/
local macro "second% " name:str : term => do
  let more := "protocol " ++ name.getString ++ " roles(Q, public W)(
        claim: bool @(Q, W), guess: nat @Q):
    said <- send guess to W
    guard @W claim

relation Zero of Opening:\n"
  `(changed_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod"
    "relation Zero of Opening:\n" $(Lean.Syntax.mkStrLit more))

/-- The text with a second scheme under a name, of the same protocol. -/
local macro "twice% " name:str : term => do
  let more := "scheme " ++ name.getString ++ " of Opening:
    relation = Zero
    deployment = channel(format = 0)

scheme Entry of Opening:\n"
  `(changed_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod"
    "scheme Entry of Opening:\n" $(Lean.Syntax.mkStrLit more))

/-- **Nothing is named where two declarations have one name.** With a second protocol or a second
scheme under another name the names are those of the text as it is. There are none where the second
has the name of the first. The parser takes each of the four texts. That two declarations have two
names is asked by what reads its result. -/
example : [second% "Other", twice% "Other", second% "Opening", twice% "Entry"].map
      (fun text => (parse text).toOption.map (schemeNames? · key% "Entry")) =
    [some (some ⟨key% "Opening", [key% "P"], key% "Zero"⟩),
      some (some ⟨key% "Opening", [key% "P"], key% "Zero"⟩), some none, some none] := by
  kernel_rfl

-- So the published instance is not made as a text says that declares the scheme twice.
example {small : Vocabulary} : ¬ MadeAsSaid small (twice% "Entry") key% "Entry"
    OpenedEntry.Entry.scheme catalogue provers OpenedEntry.deployed OpenedEntry.proverCode :=
  not_said_of_unnamed (by kernel_rfl)

/-- What such a text says of the name is what it says of the last declaration, here of the protocol
with the other roles. -/
example (I : Interpretation OpenedEntry.opened_entry.vocabulary) :
    [second% "Other", second% "Opening"].map (fun text => (parse text).toOption.bind fun file => do
      let (_, played) ← (Names.ofFile (I := I) catalogue.records file).protocols.lookup
        key% "Opening"
      return (← played []).roles) =
    [some [key% "P", key% "V"], some [key% "Q", key% "W"]] := by kernel_rfl

/-! ## Another relation -/

/-- A relation at the types of that of the opened entry, which holds of each claim with each
witness: the claim is itself. -/
def always : Resolved :=
  .mk { OpenedEntry.Zero.code with
    body := .mk [.compute .bool (.function key% "data.eq" ⟨[], [.bool]⟩ [1, 1])] 0 } 0 [] [] [] []

/-- The record of the opened entry with that relation. -/
def lax : Scheme := { OpenedEntry.Entry.scheme with relation := always }

/-- It makes the instance and the prover that are published. -/
theorem lax_made : lax.made [] catalogue provers =
    some (OpenedEntry.deployed, OpenedEntry.proverCode) := by decide +kernel

/-- **A record with a relation that always holds is not of the text**, whatever instance and prover
it makes: the text says one thing of the relation, and that does not hold of a claim that is
false. -/
theorem lax_apart (whole : Instance) (prover : Resolved) :
    ¬ MadeAsSaid OpenedEntry.opened_entry.vocabulary
      (file_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod") key% "Entry"
      lax catalogue provers whole prover := by
  rintro ⟨-, names, _, a, declared, -, wrong⟩
  obtain rfl : (⟨key% "Opening", [key% "P"], key% "Zero"⟩ : SchemeNames) = names :=
    Option.some.inj (Eq.trans (by kernel_rfl) declared)
  obtain ⟨_, _, held, -⟩ := id wrong
  let zeros : ElAll a.model.interpretation.carrier [.bool, .sequence 4 fun _ => .nat] :=
    (false, (fun _ => (0 : Nat)), ())
  have same := ((SaysAt.of_says (says_of_operators OpenedEntry.Text.code_as_said (by kernel_rfl))
    a.model.interpretation held).unique wrong
    (one := OpenedEntry.Zero.linked) (other := always) (subject := .definition key% "Zero")
    (naturals := []) (mem_of_codeOf (by kernel_rfl)) (mem_of_codeOf (by kernel_rfl)) rfl
    rfl).2 zeros
  have here : meaning a.model.interpretation OpenedEntry.Zero.linked []
      (encodeAll _ _ zeros) = PFunctor.FreeM.pure (.bool false) := by kernel_rfl
  have there : meaning a.model.interpretation always [] (encodeAll _ _ zeros) =
      PFunctor.FreeM.pure (.bool true) := by kernel_rfl
  nomatch here.symm.trans (Eq.trans same there)

/-! ## Other operators -/

-- A unit gives a text its operators where the instance has the unit: beside what the opened entry
-- chooses, which has no group, the text of the equality of two logarithms has none.
example : operators? (recordsOf catalogue OpenedEntry.Entry.scheme.choices)
    (file_characters% "../../QuodSchemes/EqualLogarithm/equal_logarithm.quod") = some [] := by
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

/-- There the record of the equality of two logarithms makes the instance and the prover that are
published. -/
theorem unsigned_made : EqualLogarithm.Line.scheme.made [] unsigned provers =
    some EqualLogarithm.deployed := by decide +kernel

/-- **Nothing is made there as the text says**: the text writes `*`, and no record says what that
is. -/
theorem unsigned_apart (whole : Instance) (prover : Resolved) :
    ¬ MadeAsSaid EqualLogarithm.equal_logarithm.vocabulary
      (file_characters% "../../QuodSchemes/EqualLogarithm/equal_logarithm.quod") key% "Line"
      EqualLogarithm.Line.scheme unsigned provers whole prover := by
  rintro ⟨made, names, _, a, declared, -, file, parsed, _, checked, functions, -, each⟩
  obtain rfl : (⟨key% "Exchange", [key% "P"], key% "SameLogarithm"⟩ : SchemeNames) = names :=
    Option.some.inj (Eq.trans (by kernel_rfl) declared)
  obtain ⟨_, is, -, all⟩ := each
    ⟨.definition key% "SameLogarithm", EqualLogarithm.Line.scheme.relation⟩ (by simp)
  cases is
  obtain ⟨said, there, -⟩ := all [] rfl
  rw [(Scheme.of_made made).2.1] at there
  have unsaid : ((parse (file_characters%
      "../../QuodSchemes/EqualLogarithm/equal_logarithm.quod")).toOption.bind fun file =>
        (Names.ofFile (I := a.model.interpretation.over _ checked functions)
          (recordsOf unsigned EqualLogarithm.Line.scheme.choices) file).subject
            (.definition key% "SameLogarithm") []) = none := by kernel_rfl
  rw [parsed] at unsaid
  exact Option.some_ne_none _ (there.symm.trans unsaid)

end QuodSchemesTests.Record.Said
