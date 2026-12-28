module

public meta import DemonstrandumTests.Support.Published
public meta import QuodLibrary.Provers
public meta import QuodSchemes.EqualLogarithm.Published
public meta import QuodSchemes.EqualRatioLine.Published
public meta import QuodSchemes.OpenedEntry.Published
public meta import QuodSchemes.Record
public meta import QuodSchemes.RepeatedRound.Published
import QuodSchemesTests.EqualRatioLine.Published
import QuodSchemesTests.RepeatedRound.Unlisted
import QuodSchemesTests.RepeatedRound.Unreleased

/-!
# What is released of the schemes

A release of a scheme is what someone needs to run it: the published theorems, and the sequences of
bytes that are hashed for the digests that the theorems name and for those that these lead to
(`Quod.Datum.Instance.items`). Whoever has a digest from a theorem finds the record of the instance
in it, in the record the verifier by its digest and what each unit declares by its pin, and in the
programs every part that they use.

**A release is of one text.** `releases` has for each the record of the text (`Quod.Datum.Scheme`)
and the static naturals of each instance that is released. What is chosen of the deployment stands
in the record, so the instances of a release have one purpose (`Release.purpose?`). A text with
other numbers in its deployment is another text and another release, at a purpose of its own
(`wellFormed`), and its theorems stand in a namespace of their own, since `scripts/check_digests.py`
takes the folder of a theorem from its name.

`Release.files` makes the files from that and from the theorems of the library alone: the record
makes the instance at each of the naturals and its prover (`Quod.Datum.Scheme.made`), and the
theorems are those whose digest is the one of that instance. It fails where the record makes no
instance, where an instance has no published theorem, and where a theorem names another prover than
the generated one. `everyTheorem` fails where a published theorem of the modules that this one
imports is in no release. The audit lists the theorems of every module, and
`scripts/check_digests.py` compares the releases with its list.

**What it does not say.** The files are for programs and carry no authority: a reader starts from
the digest that a theorem names, which Lean has checked, and takes what hashes to it.
-/

namespace QuodSchemesTests.Support.Releases

open Demonstrandum Quod.Datum QuodSchemes
open DemonstrandumTests.Support (Published)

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

/-- The published theorems of the schemes. -/
def published : List Published := published_theorems% QuodSchemes at QuodLibrary.catalogue

/-- The theorems about the instance of a text at static naturals, each with the items of the
instance and what is hashed for the prover that it names. -/
def about (theorems : List Published) (text : Scheme) (naturals : List Nat) :
    Except String (List (Published × List (List UInt8))) := do
  let some (whole, prover) := text.made naturals QuodLibrary.catalogue QuodLibrary.provers
    | throw s!"the record makes no instance at the naturals {naturals}"
  let own := theorems.filter (·.whole == whole.digest.val)
  if own.isEmpty then
    throw s!"no published theorem names the instance at the naturals {naturals}"
  for stated in own do
    if stated.prover.any (· != prover.number.val) then
      throw s!"{stated.name} names another prover than the one generated from the text"
  let some items := whole.items QuodLibrary.records
    | throw "the library does not have a unit of the instance"
  return own.map fun stated =>
    (stated, items ++ if stated.prover.isSome then prover.inputs else [])

/-- The lines of `theorems.txt` and those of `items.txt` of a release: the theorems in the order of
their names, and the sequences of bytes that they lead to in that order, each once, in
hexadecimal. -/
def Release.files (theorems : List Published) (release : Release) :
    Except String (List String × List String) := do
  let parts ← release.naturals.mapM (about theorems release.text)
  let own := theorems.filterMap fun stated => parts.flatten.find? (·.1.name == stated.name)
  let items := own.flatMap fun (_, items) => items.map fun item => Bytes.hex ⟨item.toArray⟩
  return (own.map (·.1.line), items.eraseDups)

/-- Fails where a published theorem is in none of the releases, or in two. -/
def everyTheorem (theorems : List Published) (files : List (List String × List String)) :
    Except String Unit := do
  for stated in theorems do
    let there := (files.filter (·.1.contains stated.line)).length
    if there != 1 then throw s!"{stated.name} is in {there} releases"

end

/-! ## Theorems that are refused, and theorems that are not seen -/

/--
error: QuodSchemesTests.RepeatedRound.Unreleased.checked says a published form through
QuodSchemesTests.RepeatedRound.Abbreviated.Checked and is no theorem of it
QuodSchemesTests.RepeatedRound.Unreleased.elsewhere is stated at the catalogue
RepeatedRound.Unreleased.renamed
QuodSchemesTests.RepeatedRound.Unreleased.given says a published form through
QuodSchemesTests.RepeatedRound.Abbreviated.Rejects and is no theorem of it
QuodSchemesTests.RepeatedRound.Unreleased.kept is stated over
[QuodSchemesTests.RepeatedRound.Abbreviated.Kept], of which no body is seen here
QuodSchemesTests.RepeatedRound.Unreleased.overlong has a digest that is no numeral of 32 bytes
QuodSchemesTests.RepeatedRound.Unreleased.rejects says a published form through
QuodSchemesTests.RepeatedRound.Abbreviated.Rejects and is no theorem of it
QuodSchemesTests.RepeatedRound.Unreleased.rejects₁ has a character in its name that is no visible
one of ASCII
QuodSchemesTests.RepeatedRound.Unreleased.supposing says a published form through
Demonstrandum.Sound and is no theorem of it
QuodSchemesTests.RepeatedRound.Unreleased.twice says a published form through Demonstrandum.Sound
and is no theorem of it
QuodSchemesTests.RepeatedRound.Unreleased.unshown has a digest that is no numeral of 32 bytes
-/
#guard_msgs (whitespace := lax) in
#published_theorems QuodSchemesTests.RepeatedRound.Unreleased at QuodLibrary.catalogue

-- A root that no module has.
/-- error: no declaration in a module under QuodScheme -/
#guard_msgs in
#published_theorems QuodScheme at QuodLibrary.catalogue

-- With one of the three axioms fewer, each theorem of the library is refused.
/--
error: QuodSchemes.EqualLogarithm.Published.complete rests on the axiom Classical.choice
QuodSchemes.EqualLogarithm.Published.sound rests on the axiom Classical.choice
QuodSchemes.EqualRatioLine.Published.complete_p25519 rests on the axiom Classical.choice
QuodSchemes.EqualRatioLine.Published.sound_p25519 rests on the axiom Classical.choice
QuodSchemes.OpenedEntry.Published.complete_opening rests on the axiom Classical.choice
QuodSchemes.OpenedEntry.Published.sound_opening rests on the axiom Classical.choice
QuodSchemes.RepeatedRound.Published.complete_bytes rests on the axiom Classical.choice
QuodSchemes.RepeatedRound.Published.sound_bytes rests on the axiom Classical.choice
-/
#guard_msgs (whitespace := lax) in
run_meta discard (DemonstrandumTests.Support.publishedUnder `QuodSchemes ``QuodLibrary.catalogue
  (axioms := [``propext, ``Quot.sound]))

-- Two theorems that name neither form, and a private one in a form: none is listed, and none is
-- refused.
example : (published_theorems% QuodSchemesTests.RepeatedRound.Unlisted at
    QuodLibrary.catalogue).map (·.name) = [] := by decide

-- What is asked of every published theorem is refused at this root, and does not hold of none.
/-- error: nothing is published under QuodSchemesTests.RepeatedRound.Unlisted -/
#guard_msgs in
#published_shared_programs with QuodLibrary.provers in QuodSchemesTests.RepeatedRound.Unlisted
  at QuodLibrary.catalogue
/-- error: nothing is published under QuodSchemesTests.RepeatedRound.Unlisted -/
#guard_msgs in
#published_places_of_code QuodSchemesTests.RepeatedRound.Unlisted at QuodLibrary.catalogue

-- The list has the theorems of the schemes, and none of those that the tests state in the forms.
example : published.map (·.name) = ["QuodSchemes.EqualLogarithm.Published.complete",
    "QuodSchemes.EqualLogarithm.Published.sound",
    "QuodSchemes.EqualRatioLine.Published.complete_p25519",
    "QuodSchemes.EqualRatioLine.Published.sound_p25519",
    "QuodSchemes.OpenedEntry.Published.complete_opening",
    "QuodSchemes.OpenedEntry.Published.sound_opening",
    "QuodSchemes.RepeatedRound.Published.complete_bytes",
    "QuodSchemes.RepeatedRound.Published.sound_bytes"] := by decide

/-- The published theorems of the repeated round. -/
meta def rounds : List Published :=
  published.filter (·.name.startsWith "QuodSchemes.RepeatedRound.")

/-! ## Which releases there can be

A line starts from the purpose of its deployment, and the tag follows
(`QuodLibrary.Transport.Wrapper`). In a run the tag is a digest of the digest of the instance, and
tells the lines of two schemes at one purpose apart. In the games the player chooses the tag, so a
published theorem speaks of lines at every tag, and there two schemes at one purpose can have a line
in common. So a purpose is that of one release, and every published theorem is in a release
(`everyTheorem`). -/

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

/-! ## The items of a release -/

/-- The items of a release of the repeated round at some naturals, where the published theorems are
the given ones. -/
meta def itemsOf (naturals : List (List Nat)) (theorems : List Published) : List String :=
  match (⟨"", RepeatedRound.Rounds.scheme, naturals⟩ : Release).files theorems with
  | .error reason => [reason]
  | .ok (_, items) => items

/-- A theorem of soundness about the instance of the repeated round with one round and the top value
two, as it would be listed. None is published. -/
meta def smaller : List Published :=
  match RepeatedRound.Rounds.scheme.made [1, 2] QuodLibrary.catalogue QuodLibrary.provers with
  | some (whole, _) => [⟨"smaller", whole.digest.val, none⟩]
  | none => []

-- A release of one text at two lists of naturals: the items of its instances stand in the order of
-- the theorems, whatever that of the naturals is, and each once: the two have items in common. What
-- a theorem of soundness alone leads to stands first in the items of an instance, and is not all of
-- them.
#guard
  let whole := itemsOf [[2, 255]] rounds
  let less := itemsOf [[1, 2]] smaller
  let sound := itemsOf [[2, 255]] (rounds.filter (·.prover.isNone))
  itemsOf [[1, 2], [2, 255]] (rounds ++ smaller) == (whole ++ less).eraseDups &&
    itemsOf [[2, 255], [1, 2]] (smaller ++ rounds) == (less ++ whole).eraseDups &&
    less.any (whole.contains ·) && !less.all (whole.contains ·) &&
    sound.isPrefixOf whole && sound.length < whole.length

/-! ## Releases that are refused -/

-- The releases as they are: each instance has its theorems, and each theorem is in one release.
#guard (do everyTheorem published (← releases.mapM (·.files published)) : Except String Unit).toBool

-- An instance that a record makes at the library's catalogue has its items: the library has every
-- unit of it.
example {text : Scheme} {naturals : List Nat} {whole : Instance} {prover : Resolved}
    (made : text.made naturals QuodLibrary.catalogue QuodLibrary.provers = some (whole, prover)) :
    (whole.items QuodLibrary.records).isSome := by
  have formed := (Scheme.of_made made).1
  simp only [Instance.wellFormed, Bool.and_eq_true] at formed
  obtain ⟨items, here, -⟩ := ClosedDeployment.items_of_closed formed.1.1.2
  rw [Instance.items, show whole.deployment.items QuodLibrary.records = some items from here]
  rfl

/-- What is wrong with a release of the repeated round at some naturals and at choices of the
deployment, where the published theorems are the given ones and the release stands there a number
of times. -/
meta def wrong (naturals : List (List Nat))
    (choices : DeploymentChoices := RepeatedRound.Rounds.choices)
    (theorems : List Published := rounds) (times : Nat := 1) : String :=
  let release : Release := ⟨"", { RepeatedRound.Rounds.scheme with choices }, naturals⟩
  match release.files theorems with
  | .error reason => reason
  | .ok files => match everyTheorem theorems (List.replicate times files) with
    | .error reason => reason
    | .ok () => "nothing"

/--
info: nothing
no published theorem names the instance at the naturals [1, 2]
the record makes no instance at the naturals [2]
no published theorem names the instance at the naturals [2, 255]
the record makes no instance at the naturals [2, 255]
QuodSchemes.RepeatedRound.Published.complete_bytes names another prover than the one generated from the text
another is in 0 releases
QuodSchemes.RepeatedRound.Published.complete_bytes is in 2 releases
-/
#guard_msgs in
#eval show IO Unit from do
  let choices := RepeatedRound.Rounds.choices
  let here := [[2, 255]]
  -- The release as it is; with an instance beside it that no theorem is about; and with naturals
  -- that are too few, where the record makes no instance.
  IO.println (wrong here)
  IO.println (wrong (here ++ [[1, 2]]))
  IO.println (wrong (here ++ [[2]]))
  -- Over a line at another purpose, where the record makes another instance, and at an unknown
  -- profile of formats, where it makes none.
  IO.println (wrong here { choices with carrier := .line [3] RepeatedRound.lineUse })
  IO.println (wrong here { choices with format := 1 })
  -- A theorem about another prover, one about another instance, and the release twice.
  IO.println (wrong here (theorems := rounds.map fun stated =>
    { stated with prover := stated.prover.map (· + 1) }))
  IO.println (wrong here (theorems := rounds ++ [⟨"another", 5, none⟩]))
  IO.println (wrong here (times := 2))

end QuodSchemesTests.Support.Releases
