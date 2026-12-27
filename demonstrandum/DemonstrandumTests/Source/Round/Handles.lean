module

import Demonstrandum.Bridge.World.Coins
import Demonstrandum.Source.Round.Sent
import Demonstrandum.Source.Round.Spoken
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Taken
import DemonstrandumTests.Support.Trits
import DemonstrandumTests.Support.Unwritten
import Mathlib.Tactic.FinCases
import Quod.Description.Linked
import Quod.Description.Check

/-!
# Which of two committed messages a check asks

Two provers speak. The first samples a number and commits to two copies of it. The verifier draws a
row of pairs of places, whose number of rounds is a natural of the description. The second prover
samples a number too, which it does not use, commits to two copies of its witness and says its
witness. The verifier draws a place. The told check asks one of the two messages there and compares
the number with the one that was said. The output claim is the handle of the second message, and
each prover returns its witness. Both messages are of one label, so nothing but the number of its
handle tells one from the other.

**Two rounds** are written so, and differ in the message that the check asks: the second in the
right round, and the first, the copies of the first sample, in the wrong one. The classes do not
tell them apart (`asking_isRound`, `asking_isSpoken`). What does:

- The author's part of the right round is given, with what the provers return: the handle of the
  second message, and the witness of each in order (`right_completes`). It has no word of how a
  message is written, so it is given at all formats of the numbers.
- That of the wrong round cannot be, at all formats and at every witness of either prover, whatever
  is asked of what they return (`wrong_incomplete`): its check compares the first sample with the
  second witness. At names over chunks its run is refused as well, by the kernel at one tape, two
  rounds of the row and one place (`wrong_fails`), and it is taken there where that sample is that
  witness (`ran_alike`).

Both statements are at every number of rounds of the row.

**What the round asks of a deployment** is met at a stand-in for one: the label of the messages is
served, by commitments that are Booleans and at which nothing is committed or opened (`serving`),
and the formats of the numbers read back what they write (`asking_writes`). So the run of the right
round passes there (`right_passes`), and the program that the compiler gives of the provers ends the
hearing at names where the generated decision gives the handle of the second message (`right_sent`).
Neither condition can be left out: the right round does not pass where no commitment serves the
label (`unserved_fails`), nor where the formats do not read back a number (`unread_fails`).
-/

namespace DemonstrandumTests.Source.Round.Handles

open Demonstrandum Demonstrandum.Opening Demonstrandum.Source Quod.Datum OracleSpec OracleComp

/-! ## The descriptions -/

abbrev unit : Ty := Core.unit
abbrev number : Ty := .primitive key% "number"

/-- Two numbers, and a place among them. -/
abbrev pair : Ty := .sequence number (.literal 2)
abbrev place : Ty := .bounded (.literal 2)

/-- The kind of a message: two numbers, asked one at a time. -/
def pairs : KindDecl where
  key := key% "pairs"
  statics := ⟨0, []⟩
  payload := pair
  index := place
  answer := number
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 2], [number]⟩

abbrev handle : Ty := .handle pairs.key [] []

/-- The vocabulary: the numbers and the kind. -/
def vocabulary : Vocabulary := ⟨[⟨key% "number", true⟩], [], [], [pairs]⟩

/-- The check: the number of a message at a place is the number said. -/
def asks : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [handle, place, number], .bool, ⟨[.ofKind pairs.key .query], []⟩⟩
  body := .mk [
    .op number (.ofKind pairs.key .query) ⟨[], []⟩ [2, 1],
    .compute .bool (.function Core.dataEq.key ⟨[], [number]⟩ [0, 1])] 0

/-- The first prover, which samples and commits. Its witness and its result are a number. -/
def committer : Role := ⟨false, number, number, ⟨[Core.sample.key], []⟩,
  [.fixed (.ofKind pairs.key .send)], []⟩

/-- The public verifier, which draws the places. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- The second prover, which samples, commits and says a number. Its witness and its result are a
number. -/
def sayer : Role := ⟨false, number, number, ⟨[Core.sample.key], []⟩,
  [.fixed (.ofKind pairs.key .send), .fixed Core.send.key], []⟩

/-- **The round**, whose check asks the handle that stands at `asked` of its scope: the second
message is at 2 and the first at 6. The natural is the number of rounds of the row. -/
def twice (asked : Nat) : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [asks.signature]
  packages := []
  protocols := []
  signature := { naturals := 1, roles := [committer, verifier, sayer], claim := unit,
                 output := handle,
                 transcript := .tuple [handle, .sequence (.tuple [place, place]) (.parameter 0),
                   handle, number, place],
                 decisionInterface := ⟨[.ofKind pairs.key .query], []⟩ }
  body := .mk [
    .perform 0 number Core.sample.key ⟨[], [number]⟩ [],
    .own 0 (.compute pair (.sequence [0, 0])),
    .sendOracle 0 pairs.key ⟨[], []⟩ 0,
    .loop (.parameter 0) [] [] (.mk [.coin 1 place, .coin 1 place] []),
    .perform 2 number Core.sample.key ⟨[], [number]⟩ [],
    .own 2 (.compute pair (.sequence [5, 5])),
    .sendOracle 2 pairs.key ⟨[], []⟩ 0,
    .send 2 number 7,
    .coin 1 place,
    .tell 0 [] [asked, 0, 1]] [2, 11, 10, 9]

/-- It, linked with its check. -/
def asking (asked : Nat) : ResolvedDescription :=
  .mk (twice asked) 0 [] [] [(.mk asks 0 [] [] [] [], [])] [] []

def right : Exported vocabulary := ⟨asking 2, by decide +kernel⟩
def wrong : Exported vocabulary := ⟨asking 6, by decide +kernel⟩

/-- Both are of the class of rounds, -/
theorem asking_isRound : ∀ asked ∈ [2, 6], Round.isRound (asking asked) = true := by
  decide +kernel

/-- and of the class of their provers. -/
theorem asking_isSpoken : ∀ asked ∈ [2, 6], Round.isSpoken (asking asked) = true := by
  decide +kernel

/-- Two roles speak, the first and the third. -/
example : Round.speakers (asking 2) = [0, 2] := by decide +kernel

/-- The one label at which both commit. -/
abbrev label : OracleLabel := ⟨pairs.key, [], []⟩

/-- The wire of both: a message, the row of pairs of places, a message, the number said and the
place. -/
theorem asking_wire {asked : Nat} (either : asked = 2 ∨ asked = 6) (rounds : Nat) :
    Round.wire (asking asked) [rounds] = [.committed label,
      .row rounds fun _ => [.bounded 2, .bounded 2], .committed label,
      .said (.primitive key% "number"), .drawn (.bounded 2)] := by
  rcases either with rfl | rfl <;>
    exact congrArg (fun count => ([.committed label, .row count fun _ => [.bounded 2, .bounded 2],
      .committed label, .said (.primitive key% "number"), .drawn (.bounded 2)] : List Round.Entry))
      (Size.value_eq [rounds] (.parameter 0)).symm

/-! ## The author's part -/

/-- The integers below three as the numbers, at formats. -/
def written (formats : Formats fun _ => Fin 3) : Interpretation vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Fin 3
  inhabited := fun _ => ⟨0⟩
  functions := ()
  formats := formats
  readers := ReadersAligned.of_check rfl

variable {formats : Formats fun _ => Fin 3}

instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf (written formats) type) :=
  (⟨fun _ _ => (inferInstance : SampleableType (Fin 3))⟩ : Sampling (written formats)).uniform type

/-- A number as a value. -/
def value (number : Fin 3) : Val (written formats).carrier := .primitive key% "number" number

/-- The message of two copies of a number. -/
def copies (number : Fin 3) : PayloadOf (written formats) label := fun _ => number

/-- **What the check means behind the handles of the two messages**: whether the number of the one
that is asked is the number said. -/
theorem asks_means (sampled known said : Fin 3) (drawn asked : Fin 2) :
    judgedBy (written formats) ((Round.Behind.payloads (written formats).read).answers
        [⟨label, copies sampled⟩, ⟨label, copies known⟩])
      (meaning (written formats) (.mk asks 0 [] [] [] []) []
        [Round.handleAt label asked.val, .nat drawn.val, value said]) =
      pure (.bool (decide ((if asked.val = 0 then sampled else known) = said))) := by
  fin_cases asked <;> fin_cases drawn <;> kernel_rfl

/-- **The author's part of the right round**, at all formats and every number of rounds: whatever is
sampled and drawn, the check holds, the output claim is the handle of the second message, and each
prover returns its witness. -/
theorem right_completes (rounds : Nat) (first second : Fin 3) :
    Round.Completes (written formats) right [rounds] () (first, second, ()) fun output results =>
      output = ⟨1⟩ ∧ results = (first, second, ()) := by
  refine .of_steps (by cbv) ?_
  intro (sampled : Fin 3)
  refine Exists.intro (copies sampled) (And.intro rfl fun _ (_ : Fin 3) => ?_)
  refine Exists.intro (copies second) (And.intro rfl fun (drawn : Fin 2) => ?_)
  exact And.intro (Round.valueOf_eq_some.mpr
      ((asks_means sampled second second drawn 1).trans (by simp)))
    (Exists.intro ⟨1⟩ (Exists.intro (first, second, ()) ⟨rfl, rfl, rfl, rfl⟩))

/-- The payload that an author names of a message is the one that the prover holds. -/
theorem payload_eq {held named : PayloadOf (written formats) label}
    (same : some (encode (written formats).carrier (label.payload vocabulary) held) =
      some (encode (written formats).carrier (label.payload vocabulary) named)) : held = named :=
  Option.some.inj ((decode_encode _ _ held).symm.trans
    ((congrArg (decode _ _) (Option.some.inj same)).trans (decode_encode _ _ named)))

/-- **The author's part of the wrong round cannot be given**, at all formats, at every number of
rounds and at every witness of either prover, whatever is asked of what they return: where the first
sample is not the second witness, the check of the first message fails. -/
theorem wrong_incomplete (rounds : Nat) (first second : Fin 3)
    (holds : El (written formats).carrier (Round.outputType (asking 6) [rounds]) →
      ElAll (written formats).carrier (Round.resultTypes (asking 6) [rounds]) → Prop) :
    ¬ Round.Completes (written formats) wrong [rounds] ()
      ((first, second, ()) : Fin 3 × Fin 3 × Unit) holds := by
  intro completes
  obtain ⟨sampled, other⟩ : ∃ sampled : Fin 3, sampled ≠ second := exists_ne second
  obtain ⟨message, messageIs, owed⟩ := completes.owed sampled
  obtain ⟨later, laterIs, owed⟩ := owed (fun _ => ((0 : Fin 2), (0 : Fin 2), ())) (0 : Fin 3)
  obtain rfl : copies sampled = message := payload_eq messageIs
  obtain rfl : copies second = later := payload_eq laterIs
  have passed := (Round.valueOf_eq_some.mp (owed (0 : Fin 2)).1).symm.trans
    (asks_means sampled second second 0 0)
  exact other (of_decide_eq_true (Val.bool.inj (Option.some.inj (Option.some.inj
    (congrArg OptionT.run passed)))).symm)

/-! ## At a stand-in that meets both conditions -/

/-- The stand-in for a deployment: its commitments serve the label of the messages, or none. -/
def serving (served : Bool) : Grounds := standIn fun asked => served && decide (asked = label)

/-- **Both conditions of the wire are met**: the label is served, and a number is read back. -/
theorem asking_writes {asked : Nat} (either : asked = 2 ∨ asked = 6) (rounds profile : Nat) :
    ∀ entry ∈ Round.wire (asking asked) [rounds],
      (Round.Writing.sent (written trits) (serving true) profile).Writes entry := by
  rw [asking_wire either]
  refine Round.Writing.sent_writes (fun _ member => ?_)
    fun _ _ _ => readsBack_of_formats (trits_readsBack profile) _
  obtain rfl := by simpa using member
  decide +kernel

/-- **So the run of the right round passes** at names over chunks, at every number of rounds, and
returns what its author says of it. -/
theorem right_passes (rounds : Nat) (first second : Fin 3) (profile : Nat) (addresses : List Nat)
    (counted : addresses.length = 3)
    (answer : QueryImpl (signature (written trits)) (OptionT ProbComp))
    (tape : Tape (written trits)) :
    Round.Passes (.sent (written trits) (serving true) profile) right [rounds] addresses answer
      tape () (first, second, ()) fun output results =>
        output = ⟨1⟩ ∧ results = (first, second, ()) :=
  (Round.Prover.of_round right rfl (asking_isRound 2 (by decide))
    (asking_isSpoken 2 (by decide))).passes (right_completes rounds first second) _
      (asking_writes (.inl rfl) rounds profile) addresses counted answer tape

/-- The programs that the compiler gives of the public verifier, -/
def hearer : Resolved := (right.description.hearer? vocabulary).get (by decide +kernel)
def decision : Resolved :=
  (right.description.roleProgram? vocabulary .decide).get (by decide +kernel)

/-- and of the two provers together. -/
def speaker : Resolved := (right.description.roleProgram? vocabulary
  (.live (Round.speakers right.description))).get (by decide +kernel)

/-- **The generated provers end the hearing of the generated verifier at names**, at every number of
rounds, whatever answers their own operations and whichever places are chosen, and the generated
decision gives the handle of the second message there. -/
theorem right_sent (rounds : Nat) (first second : Fin 3) (profile : Nat)
    (fixed : QueryImpl (signature (written trits)) Option) (tape : Tape (written trits))
    (choose : Path (Heard (List UInt8) OracleLabel
        (Provider.Unsalted (SentOf (written trits) (serving true))))
      (CoinTypeOf vocabulary) (CoinOf (written trits)) →
        (type : CoinTypeOf vocabulary) → CoinOf (written trits) type) :
    let names := namesOf (written trits) profile hearer decision [rounds]
      (Round.claimType (asking 2) [rounds])
    Ends ((names.over (Provider.Unsalted (SentOf (written trits) (serving true)))).hearing ())
      (fun transcript view => view = transcript.1 ∧
        (names.ideal (fun _ => Unit) fun label
            (payload : SentOf (written trits) (serving true) label) =>
          (written trits).read label payload.val).accepts () transcript (Round.handleAt label 1))
      (Speaking.said fixed (fun path type => some (choose path type))
        ((·.1) <$> (simulateQ (speakingNames (written trits) (serving true) profile)
          (givenView (written trits) <$> resolved (written trits) tape
            (meaning (written trits) speaker [rounds, 0, 1, 2]
              [.tuple [], value first, value second]))).run 0) []) := by
  obtain ⟨_, _, ⟨rfl, -⟩, ends⟩ := (Round.Prover.of_round right rfl (asking_isRound 2 (by decide))
    (asking_isSpoken 2 (by decide))).sent (g := serving true) (profile := profile) rfl
      (asking_isRound 2 (by decide)) (Option.some_get _).symm (Option.some_get _).symm
      (Option.some_get _).symm
      (fun _ member => by
        rw [show Round.wire right.description [rounds] = _ from asking_wire (.inl rfl) rounds]
          at member
        obtain rfl := by simpa using member
        decide +kernel)
      (fun _ _ _ => readsBack_of_formats (trits_readsBack profile) _)
      (right_completes rounds first second) fixed tape choose
  exact ends

/-! ## What does not pass -/

/-- The type of a number that is sampled, and that of a place that is drawn. -/
def numbers : CoinTypeOf vocabulary := ⟨.primitive key% "number", by decide +kernel⟩
def places : CoinTypeOf vocabulary := ⟨.bounded 2, by decide +kernel⟩

/-- The samples of a run: the first prover's, and one for the second. -/
noncomputable def sampling (sampled : Fin 3) : Tape (written formats) :=
  fun count => choosing (coin := numbers) (if count = 0 then sampled else 1 : Fin 3)

/-- Whether the run of the provers at names, at two rounds of the row, with the witnesses one and
two and the first place at every draw, is taken by the hearing and the decision of its round: at
formats of the numbers, at commitments that serve the label or not, with the check at `asked`, and
at a sample of the first prover. -/
noncomputable def ran (formats : Formats fun _ => Fin 3) (served : Bool) (asked : Nat)
    (sampled : Fin 3) : Bool :=
  takesRound (.sent (written formats) (serving served) 0) (asking asked) [2] [0, 1, 2]
    (sampling sampled) (choosing (coin := places) (⟨0, by decide⟩ : Fin 2)) ()
    ((1, 2, ()) : Fin 3 × Fin 3 × Unit)

/-- The kernel takes the right round where both conditions are met, -/
theorem ran_right : ran trits true 2 0 = true := by kernel_rfl
/-- and refuses the wrong round there, -/
theorem ran_wrong : ran trits true 6 0 = false := by kernel_rfl
/-- which it takes where the first sample is the second witness: the check asks the copies of that
sample. -/
theorem ran_alike : ran trits true 6 2 = true := by kernel_rfl
/-- It refuses the right round where no commitment serves the label, -/
theorem ran_unserved : ran trits false 2 0 = false := by kernel_rfl
/-- and where a number is written as no bytes. -/
theorem ran_unread : ran (unwritten _) true 2 0 = false := by kernel_rfl

/-- That this run passes the round at the sample zero, with some relation of what the provers
return. -/
def Passing (formats : Formats fun _ => Fin 3) (served : Bool) {asked : Nat}
    (supported : Supported vocabulary (asking asked)) : Prop :=
  ∃ holds, Round.Passes (.sent (written formats) (serving served) 0) ⟨asking asked, supported⟩ [2]
    [0, 1, 2] (fixedly ⟨fun _ => none⟩) (sampling 0) ()
    ((1, 2, ()) : Fin 3 × Fin 3 × Unit) holds

/-- A run that the kernel refuses does not pass. -/
theorem not_passing {served : Bool} {asked : Nat} (supported : Supported vocabulary (asking asked))
    (refused : ran formats served asked 0 = false) : ¬ Passing formats served supported :=
  fun ⟨holds, passes⟩ => not_passes (exported := ⟨asking asked, supported⟩) refused holds passes

/-- The right round passes, where a commitment serves the label and a number is read back, -/
theorem right_passing : Passing trits true right.supported :=
  ⟨_, right_passes 2 1 2 0 [0, 1, 2] rfl _ _⟩

/-- **and the wrong round does not**: its check asks the copies of the first sample. -/
theorem wrong_fails : ¬ Passing trits true wrong.supported := not_passing _ ran_wrong

/-- **That a commitment serves the label is needed.** Where none does, the right round does not
pass, though its author's part is given (`right_completes`). -/
theorem unserved_fails : ¬ Passing trits false right.supported := not_passing _ ran_unserved

/-- **So is that the formats read back a number**: where one is written as no bytes, the right round
does not pass. -/
theorem unread_fails : ¬ Passing (unwritten _) true right.supported := not_passing _ ran_unread

end DemonstrandumTests.Source.Round.Handles
