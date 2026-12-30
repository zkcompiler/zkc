module

public meta import DemonstrandumTests.Support.Published
public meta import QuodSchemes.EqualLogarithm.Published
public meta import QuodSchemes.EqualRatioLine.Published
public meta import QuodSchemes.OpenedEntry.Published
public meta import QuodSchemes.RepeatedRound.Published
public meta import QuodSchemesTests.Support.Releases
public meta import QuodTests.Support.NativeCommand
import QuodSchemesTests.EqualRatioLine.Published
import QuodSchemesTests.RepeatedRound.Unlisted
import QuodSchemesTests.RepeatedRound.Unreleased

/-!
# The theorems of a release, and what they lead to

`Release.files` makes `theorems.txt` and `items.txt` of a release from its row
(`QuodSchemesTests.Support.Releases`) and from the theorems of the library alone: the record makes
the instance at each of the naturals and its prover (`Quod.Datum.Scheme.made`), and the theorems are
those whose digest is the one of that instance. It fails where the record makes no instance, where
an instance has no published theorem, and where a theorem names another prover than the generated
one. `everyTheorem` fails where a published theorem of the modules that this one imports is in no
release. The audit lists the theorems of every module, and `scripts/check_digests.py` compares the
releases with its list.
-/

namespace QuodSchemesTests.Support.Releases

open Demonstrandum Quod.Datum QuodSchemes
open DemonstrandumTests.Support (Published)
open QuodTests.NativeCommand (itemLines)

public meta section

/-- The published theorems of the schemes. -/
def published : List Published := published_theorems% QuodSchemes at QuodLibrary.catalogue

/-- The theorems about the instance of a text at static naturals, each with the lines of what is
hashed for the instance and for the prover that it names. -/
def about (theorems : List Published) (text : Scheme) (naturals : List Nat) :
    Except String (List (Published × List String)) := do
  let some (whole, prover) := text.made naturals QuodLibrary.catalogue QuodLibrary.provers
    | throw s!"the record makes no instance at the naturals {naturals}"
  let own := theorems.filter (·.whole == whole.digest.val)
  if own.isEmpty then
    throw s!"no published theorem names the instance at the naturals {naturals}"
  for stated in own do
    if stated.prover.any (· != prover.number.val) then
      throw s!"{stated.name} names another prover than the one generated from the text"
  own.mapM fun stated => do
    let provers := if stated.prover.isSome then [prover] else []
    return (stated, ← itemLines QuodLibrary.records whole provers)

/-- The lines of `theorems.txt` and those of `items.txt` of a release: the theorems in the order of
their names, and the sequences of bytes that they lead to in that order, each once. -/
def Release.files (theorems : List Published) (release : Release) :
    Except String (List String × List String) := do
  let parts ← release.naturals.mapM (about theorems release.text)
  let own := theorems.filterMap fun stated => parts.flatten.find? (·.1.name == stated.name)
  return (own.map (·.1.line), (own.flatMap (·.2)).eraseDups)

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
