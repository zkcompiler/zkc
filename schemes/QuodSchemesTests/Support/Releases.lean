module

public meta import QuodLibrary.Provers
public meta import QuodSchemes.EqualLogarithm.Datum
public meta import QuodSchemes.EqualRatioLine.Datum
public meta import QuodSchemes.OpenedEntry.Datum
public meta import QuodSchemes.Record
public meta import QuodSchemes.RepeatedRound.Spec

/-!
# What is released of the schemes

A release of a scheme is what someone needs to run it: the published theorems, and the sequences of
bytes that are hashed for the digests that the theorems name and for those that these lead to
(`Quod.Datum.Instance.items`). Whoever has a digest from a theorem finds the record of the instance
in it, in the record the verifier by its digest and what each unit declares by its pin, and in the
programs every part that they use. Beside them stand examples, to try a verifier on.

**A release is of one text.** `releases` has for each the record of the text (`Quod.Datum.Scheme`)
and the static naturals of each instance that is released. What is chosen of the deployment stands
in the record, so the instances of a release have one purpose (`Release.purpose?`). A text with
other numbers in its deployment is another text and another release, at a purpose of its own
(`wellFormed`), and its theorems stand in a namespace of their own, since `scripts/check_digests.py`
takes the folder of a theorem from its name.

**Two commands write a release.** `just releases` makes `theorems.txt` and `items.txt` from the
theorems of the library (`QuodSchemesTests.Support.ReleaseFiles`). `just cases` writes
`examples.txt` with the cases of the native side (`QuodSchemesTests.Support.ReleaseCases`), which
rest on no theorem and so on no digest that one names.

**What it does not say.** The files are for programs and carry no authority: a reader starts from
the digest that a theorem names, which Lean has checked, and takes what hashes to it.
-/

namespace QuodSchemesTests.Support.Releases

open Quod.Datum QuodSchemes

public meta section

/-- A text that is released: the name of the folder, the record of the text, and the static naturals
of each instance that is released. -/
structure Release where
  name : String
  text : Scheme
  naturals : List (List Nat)

/-- The releases, in the order of their names. -/
def releases : List Release :=
  [⟨"equal-logarithm", EqualLogarithm.Line.scheme, [[]]⟩,
    ⟨"equal-ratio-line", EqualRatioLine.Line.scheme, [[]]⟩,
    ⟨"opened-entry", OpenedEntry.Entry.scheme, [[]]⟩,
    ⟨"repeated-round", RepeatedRound.Rounds.scheme, [[2, 255]]⟩]

/-- **The purpose of the line of a release**, where its text is deployed over one. It is that of the
text, and so of every instance of the release. -/
def Release.purpose? (release : Release) : Option (List UInt8) :=
  match release.text.choices.carrier with
  | .line purpose _ => some purpose
  | _ => none

/-- **Whether these can be the releases**: no two have one name, each is over a line, no two are at
one purpose, and each is at some lists of static naturals, none of them twice. -/
def wellFormed (releases : List Release) : Bool :=
  (releases.map (·.name)).Nodup && releases.all (·.purpose?.isSome) &&
    (releases.map (·.purpose?)).Nodup &&
    releases.all fun release => !release.naturals.isEmpty && release.naturals.Nodup

end

/-! ## Which releases there can be

A line starts from the purpose of its deployment, and the tag follows
(`QuodLibrary.Transport.Wrapper`). In a run the tag is a digest of the digest of the instance, and
tells the lines of two schemes at one purpose apart. In the games the player chooses the tag, so a
published theorem speaks of lines at every tag, and there two schemes at one purpose can have a line
in common. So a purpose is that of one release, and every published theorem is in a release
(`everyTheorem`, in `QuodSchemesTests.Support.ReleaseFiles`). -/

-- The releases as they are.
example : wellFormed releases = true := by decide

/-- A release beside those: of the text of the equal ratio, over a line at a purpose that no other
release has. An argument takes the place of its name, of what it is deployed over, or of its
naturals. -/
meta def another (name : String := "another") (carrier : Option Carrier := none)
    (naturals : List (List Nat) := [[]]) : Release :=
  let choices := EqualRatioLine.Line.choices
  let own := choices.carrier.transport?.elim .transcript (.line [255])
  ⟨name, { EqualRatioLine.Line.scheme with
    choices := { choices with carrier := carrier.getD own } }, naturals⟩

-- It stands beside them. With one thing else it is refused: a name that is taken; the line of the
-- equal ratio, whose purpose is taken; no line; no list of naturals; and one list of them twice.
example : wellFormed (releases ++ [another]) = true := by decide
example : wellFormed (releases ++ [another (name := "repeated-round")]) = false := by decide
example : wellFormed (releases ++ [another (carrier := EqualRatioLine.Line.choices.carrier)]) =
    false := by decide
example : wellFormed (releases ++ [another (carrier := some .transcript)]) = false := by decide
example : wellFormed (releases ++ [another (naturals := [])]) = false := by decide
example : wellFormed (releases ++ [another (naturals := [[], []])]) = false := by decide

/-- The text of the repeated round over a line at a purpose, at a slot of a byte more. -/
meta def wider (purpose : List UInt8) : Scheme :=
  { RepeatedRound.Rounds.scheme with choices := { RepeatedRound.Rounds.choices with
    carrier := .line purpose { RepeatedRound.lineUse with arguments := [2] } } }

-- With another slot the repeated round is another text, which has an instance at the same naturals.
-- Beside the repeated round it is refused at the purpose of that one, and not at one of its own.
example : RepeatedRound.Rounds.choices.carrier = .line [2] RepeatedRound.lineUse ∧
    RepeatedRound.lineUse.arguments ≠ [2] ∧
    wellFormed (releases ++ [⟨"another", wider [2], [[2, 255]]⟩]) = false ∧
    wellFormed (releases ++ [⟨"another", wider [255], [[2, 255]]⟩]) = true := by decide
#guard ((wider [2]).made [2, 255] QuodLibrary.catalogue QuodLibrary.provers).isSome

end QuodSchemesTests.Support.Releases
