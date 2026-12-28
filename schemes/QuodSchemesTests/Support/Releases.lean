module

public meta import Demonstrandum.Statement.Published.Scheme
public meta import DemonstrandumTests.Support.Published
public meta import QuodLibrary.Provers
public meta import QuodSchemes.EqualLogarithm.Published
public meta import QuodSchemes.EqualRatioLine.Published
public meta import QuodSchemes.OpenedEntry.Published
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

`releases` says which schemes are released, each at which naturals and at which choices of the
deployment. `Release.files` makes the files from that and from the theorems of the library alone:
the instance and the prover are generated from the scheme (`CheckedScheme.deployed`), and the
theorems are those whose digest is the one of that instance. It fails where a scheme has no instance
at its choices, where a scheme that is released has no published theorem, and where a theorem names
another prover than the generated one. `everyTheorem` fails where a published theorem of the modules
that this one imports is in no release. The audit lists the theorems of every module, and
`scripts/check_digests.py` compares the releases with its list.

**What it does not say.** The files are for programs and carry no authority: a reader starts from
the digest that a theorem names, which Lean has checked, and takes what hashes to it.
-/

namespace QuodSchemesTests.Support.Releases

open Demonstrandum Quod.Datum QuodSchemes
open DemonstrandumTests.Support (Published)
open QuodLibrary.Arithmetic (Primes.p25519)

public meta section

/-- A scheme that is released: the name of its folder, and the scheme with its deployment at each of
the naturals that it is released at. -/
structure Release where
  name : String
  schemes : List (CheckedScheme × DeploymentChoices)

/-- The releases, in the order of their names. -/
def releases : List Release :=
  [⟨"equal-logarithm", [(EqualLogarithm.Line.scheme.checkedAt [], EqualLogarithm.Line.choices)]⟩,
    ⟨"equal-ratio-line", [(EqualRatioLine.scheme 64 Primes.p25519,
      EqualRatioLine.choices 64 Primes.p25519 32)]⟩,
    ⟨"opened-entry", [(OpenedEntry.scheme, OpenedEntry.choices)]⟩,
    ⟨"repeated-round", [(RepeatedRound.scheme 2 255, RepeatedRound.Rounds.choices)]⟩]

/-- The purposes of the lines of a release, each once. -/
def Release.purposes (release : Release) : List (List UInt8) :=
  (release.schemes.filterMap fun (_, choices) => match choices.carrier with
    | .line purpose _ => some purpose
    | _ => none).eraseDups

/-- The published theorems of the schemes. -/
def published : List Published := published_theorems% QuodSchemes at QuodLibrary.catalogue

/-- The theorems about a scheme, each with the items of its instance and what is hashed for the
prover that it names. -/
def about (theorems : List Published) (scheme : CheckedScheme) (choices : DeploymentChoices) :
    Except String (List (Published × List (List UInt8))) := do
  let some (whole, prover) := scheme.deployed QuodLibrary.catalogue QuodLibrary.provers choices
    | throw "a scheme has no instance at the choices of its deployment"
  let own := theorems.filter (·.whole == whole.digest.val)
  if own.isEmpty then
    throw s!"no published theorem names the instance at the naturals {scheme.naturals}"
  for stated in own do
    if stated.prover.any (· != prover.number.val) then
      throw s!"{stated.name} names another prover than the one generated from the scheme"
  let some items := whole.items QuodLibrary.records
    | throw "the library does not have a unit of the instance"
  return own.map fun stated =>
    (stated, items ++ if stated.prover.isSome then prover.inputs else [])

/-- The lines of `theorems.txt` and those of `items.txt` of a release: the theorems in the order of
their names, and the sequences of bytes that they lead to in that order, each once, in
hexadecimal. -/
def Release.files (theorems : List Published) (release : Release) :
    Except String (List String × List String) := do
  let parts ← release.schemes.mapM fun (scheme, choices) => about theorems scheme choices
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

/-! ## The purposes of the lines

A deployment over the line starts its line from its purpose alone, so two schemes with one purpose
would share every input of the hash. No purpose is that of two releases, and every published theorem
is in a release (`everyTheorem`). -/

example : (releases.flatMap (·.purposes)).Nodup := by decide

-- The control: with another scheme at the line of the repeated round, a purpose is that of two.
example :
    let choices := { EqualRatioLine.choices 64 Primes.p25519 32 with
      carrier := RepeatedRound.Rounds.choices.carrier }
    let another : Release := ⟨"another", [(EqualRatioLine.scheme 64 Primes.p25519, choices)]⟩
    ¬ ((releases ++ [another]).flatMap (·.purposes)).Nodup := by decide

/-! ## The items of a release -/

/-- The items of a release of some schemes, where the published theorems are the given ones. -/
meta def itemsOf (schemes : List (CheckedScheme × DeploymentChoices)) (theorems : List Published) :
    List String :=
  match (⟨"", schemes⟩ : Release).files theorems with
  | .error reason => [reason]
  | .ok (_, items) => items

-- The items of the schemes stand in the order of their theorems, and not in that of the schemes.
-- What a theorem of soundness alone leads to stands first in the items of its release, and is not
-- all of them: at the repeated round, the last of the schemes.
#guard
  let schemes := releases.flatMap (·.schemes)
  let whole := itemsOf (schemes.drop 3) rounds
  let sound := itemsOf (schemes.drop 3) (rounds.filter (·.prover.isNone))
  itemsOf schemes.reverse published ==
      (schemes.flatMap (itemsOf [·] published)).eraseDups &&
    sound.isPrefixOf whole && sound.length < whole.length

/-! ## Releases that are refused -/

/-- What is wrong with a release of the repeated round at a count of rounds, a top value and choices
of the deployment, where the published theorems are the given ones. -/
meta def wrong (count top : Nat) (choices : DeploymentChoices)
    (theorems : List Published := rounds) : String :=
  let release : Release := ⟨"", [(QuodSchemes.RepeatedRound.scheme count top, choices)]⟩
  match release.files theorems with
  | .error reason => reason
  | .ok files => match everyTheorem theorems [files] with
    | .error reason => reason
    | .ok () => "nothing"

/--
info: nothing
no published theorem names the instance at the naturals [1, 2]
no published theorem names the instance at the naturals [2, 255]
a scheme has no instance at the choices of its deployment
QuodSchemes.RepeatedRound.Published.complete_bytes names another prover than the one generated from the scheme
another is in 0 releases
-/
#guard_msgs in
#eval show IO Unit from do
  let choices := QuodSchemes.RepeatedRound.Rounds.choices
  -- The release as it is; at other naturals and over a line at another purpose, where the scheme
  -- has another instance; and at an unknown profile of formats, where it has none.
  IO.println (wrong 2 255 choices)
  IO.println (wrong 1 2 choices)
  IO.println (wrong 2 255
    { choices with carrier := .line [3] QuodSchemes.RepeatedRound.lineUse })
  IO.println (wrong 2 255 { choices with format := 1 })
  -- A theorem about another prover, and one about another instance.
  IO.println (wrong 2 255 choices (rounds.map fun stated =>
    { stated with prover := stated.prover.map (· + 1) }))
  IO.println (wrong 2 255 choices (rounds ++ [⟨"another", 5, none⟩]))

end QuodSchemesTests.Support.Releases
