module

public meta import QuodLibrary.Provers
public meta import QuodSchemes.EqualLogarithm.Datum
public meta import QuodSchemes.EqualRatioLine.Datum
public meta import QuodSchemes.OpenedEntry.Datum
public meta import QuodSchemes.Record
public meta import QuodSchemes.RepeatedRound.Spec
public meta import QuodSchemes.SumCheck.Datum

/-!
# What is released of the schemes

A release of a scheme is what someone needs to run it: the published theorems, and the sequences of
bytes that are hashed for the digests that the theorems name and for those that these lead to
(`Quod.Datum.Instance.items`). Whoever has a digest from a theorem finds the record of the instance
in it, in the record the verifier by its digest and what each unit declares by its pin, and in the
programs every part that they use. Beside them stand examples, to try a verifier on.

**A release is of one text.** `releases` has for each the record of every scheme of the text that is
released (`Quod.Datum.Scheme`), with the static naturals of each instance. What is chosen of the
deployment stands in the record, so the instances of a scheme have one purpose (`purpose?`), and no
two schemes have the same, in one text or in two (`wellFormed`). A text with other numbers in its
deployment is another text and another release, and its theorems stand in a namespace of their own,
since `scripts/check_digests.py` takes the folder of a theorem from its name.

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

/-- A text that is released: the name of the folder, and the record of each scheme that is released
with the static naturals of its instances. -/
structure Release where
  name : String
  schemes : List (Scheme × List (List Nat))

/-- The releases, in the order of their names. -/
def releases : List Release :=
  [⟨"equal-logarithm", [(EqualLogarithm.Line.scheme, [[]])]⟩,
    ⟨"equal-ratio-line", [(EqualRatioLine.Line.scheme, [[]])]⟩,
    ⟨"opened-entry", [(OpenedEntry.Entry.scheme, [[]])]⟩,
    ⟨"repeated-round", [(RepeatedRound.Rounds.scheme, [[2, 255]])]⟩,
    ⟨"sum-check", [(SumCheck.Table.scheme, [[2, 3]]), (SumCheck.Tree.scheme, [[3]]),
      (SumCheck.CircuitAt.scheme, [[1, 1]]), (SumCheck.Circuit.scheme, [[1, 2]])]⟩]

/-- **The purpose of the line of a scheme**, where its text deploys it over one. It is that of every
instance of the scheme. -/
def purpose? (scheme : Scheme) : Option (List UInt8) :=
  match scheme.choices.carrier with
  | .line purpose _ => some purpose
  | _ => none

/-- **Whether these can be the releases**: no two have one name, and each has a scheme. Each scheme
is over a line, no two of them are at one purpose, and each is at some lists of static naturals,
none of them twice. That the schemes of a release are of one text is not asked here, since no record
says its text: `scripts/check_digests.py` refuses a release with a theorem of another folder. -/
def wellFormed (releases : List Release) : Bool :=
  let schemes := releases.flatMap (·.schemes)
  (releases.map (·.name)).Nodup && releases.all (!·.schemes.isEmpty) &&
    schemes.all (fun one => (purpose? one.1).isSome) && (schemes.map (purpose? ·.1)).Nodup &&
    schemes.all fun one => !one.2.isEmpty && one.2.Nodup

end

/-! ## Which releases there can be

A line starts from the purpose of its deployment, and the tag follows
(`QuodLibrary.Transport.Wrapper`). In a run the tag is a digest of the digest of the instance, and
tells the lines of two schemes at one purpose apart. In the games the player chooses the tag, so a
published theorem speaks of lines at every tag, and there two schemes at one purpose can have a line
in common. So a purpose is that of one scheme, and every published theorem is in a release
(`everyTheorem`, in `QuodSchemesTests.Support.ReleaseFiles`). -/

-- The releases as they are.
example : wellFormed releases = true := by decide

/-- The scheme of the equality of two logarithms, over a line at a purpose that no released scheme
has. An argument takes the place of what it is deployed over, or of its naturals. -/
meta def other (carrier : Option Carrier := none) (naturals : List (List Nat) := [[]]) :
    Scheme × List (List Nat) :=
  let choices := EqualLogarithm.Line.choices
  let own := choices.carrier.transport?.elim .transcript (.line [255])
  ({ EqualLogarithm.Line.scheme with choices := { choices with carrier := carrier.getD own } },
    naturals)

/-- Whether a release with these schemes can stand beside those. -/
meta def beside (schemes : List (Scheme × List (List Nat))) (name : String := "another") : Bool :=
  wellFormed (releases ++ [⟨name, schemes⟩])

-- A release of this scheme can. With one thing else it cannot: with a name that is taken; with no
-- scheme; over the line of the text, whose purpose is taken; over no line; at no list of naturals;
-- and at one list of them twice.
example : beside [other] = true := by decide
example : beside [other] (name := "sum-check") = false := by decide
example : beside [] = false := by decide
example : beside [other (carrier := EqualLogarithm.Line.choices.carrier)] = false := by decide
example : beside [other (carrier := some .transcript)] = false := by decide
example : beside [other (naturals := [])] = false := by decide
example : beside [other (naturals := [[], []])] = false := by decide

-- The schemes of one release have a purpose each, as those of two have.
example : purpose? SumCheck.Table.scheme ≠ purpose? SumCheck.Tree.scheme ∧
    beside [other, other] = false := by decide

/-- Sum-check of a table over a line at a purpose, at a slot of a byte more. -/
meta def wider (purpose : List UInt8) : Scheme :=
  let choices := SumCheck.Table.choices
  { SumCheck.Table.scheme with choices := { choices with
    carrier := choices.carrier.transport?.elim .transcript fun use =>
      .line purpose { use with arguments := [65] } } }

-- With another slot sum-check is the scheme of another text, which has an instance at the same
-- naturals. Beside sum-check it is refused at the purpose of that one, and not at one of its own.
example : (SumCheck.Table.choices.carrier.transport?.map (·.arguments)) = some [64] ∧
    purpose? (wider [6]) = purpose? SumCheck.Table.scheme ∧
    beside [(wider [6], [[2, 3]])] = false ∧ beside [(wider [255], [[2, 3]])] = true := by decide
#guard ((wider [6]).made [2, 3] QuodLibrary.catalogue QuodLibrary.provers).isSome

end QuodSchemesTests.Support.Releases
