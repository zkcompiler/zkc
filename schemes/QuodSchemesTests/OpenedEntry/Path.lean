module

import DemonstrandumTests.Support.KernelRfl
import QuodSchemesTests.Support.Bound
import QuodSchemesTests.Support.Path
import QuodTests.Support.SourceText
meta import QuodSchemesTests.Support.Path
meta import QuodSchemesTests.Support.RunPath

/-!
# The opened entry from its text to its theorems

What `just path` decides without the native tool, at the text of the opened entry, whose deployment
has a tree of hashes as the commitment to its message. The text gives the instance and the prover of
the published theorems, and each of its goals has a theorem. With a smaller bound or another
relation its instance is the same, and it is not proved. With another commitment to the message, a
flat hash or a tree with shorter digests, it has another instance, of which nothing is published.

A text has no instance where its deployment has no commitment to the message, or names no function
for the hash of the tree. A commitment to a message that the protocol does not send is no text of a
scheme.

The lines of the command on the goals are compared as they are printed. The bound of each of the two
goals is another one, and that of soundness reads two classes of queries.
-/

namespace QuodSchemesTests.OpenedEntry.Path

open Demonstrandum Quod.Datum QuodSchemesTests.Support.Bound QuodSchemesTests.Support.Path
open QuodSchemes.OpenedEntry (scheme deployed proverCode)

/-- The text of the scheme. -/
local macro "text%" : term =>
  `(file_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod")

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod" $old $new)

/-- The scheme, the instance and the prover that the published theorems are about. -/
def released : Placed := ⟨scheme, deployed, proverCode⟩

/-- **The text gives the released scheme, instance and prover.** -/
theorem placed_text : placed text% [] = [some released] := by kernel_rfl

theorem released_proved : released.proved = true := by kernel_rfl

/-- So **each goal that the text states is published of the instance that the text gives**. -/
example (goal : Goal Resolved) (stated : goal ∈ released.scheme.goals) :
    GoalPublished QuodLibrary.catalogue released.whole released.prover released.scheme.relation
      goal :=
  (published_of_proved released_proved).2 goal stated

/-! ## The bound of its soundness

It reads the queries of the line and those of the tree's hash. -/

example : released.scheme.goals.map (classes ·.error) =
    [[key% "line.queries", key% "entries.queries"], []] := by kernel_rfl

/-- How large it is, and the bound of completeness, where a player asks at most 2^64, and where it
asks at most 2^80, queries of both. -/
example : [64, 80].map (fun bits => released.scheme.goals.map (boundOf released.whole · bits)) =
    [[some (.power 639), some .zero], [some (.power 479), some .zero]] := by kernel_rfl

/-- How large it is at 2^80 queries of both, at as many of the line and none of the tree's hash, and
at as many of this one and none of the line. -/
example : [(2 ^ 80, 2 ^ 80), (2 ^ 80, 0), (0, 2 ^ 80)].map (fun (line, entries) =>
      released.scheme.goals.head?.bind fun goal => magnitudeAt []
        (fun key => if key = key% "line.queries" then line else entries) goal.error) =
    [some (.power 479), some (.power 479), some (.power 944)] := by kernel_rfl

/-! ## Schemes that are not proved -/

/-- A bound with one guess fewer, and one that forgets the queries of the tree's hash in its
loss. -/
example : compared released (changed% "line::queries + 4" "line::queries + 3") [] =
    [some (true, true, false)] := by kernel_rfl

example : compared released (changed% "(3 * hashes + roots)" "roots") [] =
    [some (true, true, false)] := by kernel_rfl

/-- A relation that asks nothing of the entries. -/
example : compared released (changed% "if claim then zeros else false" "claim") [] =
    [some (true, true, false)] := by kernel_rfl

/-- Another commitment to the message: a tree with digests of 16 bytes, and the flat hash. -/
example : compared released (changed% "digest = 32" "digest = 16") [] =
    [some (false, false, false)] := by kernel_rfl

example : compared released (changed% "entries = tree 1" "entries = flat 1") [] =
    [some (false, false, false)] := by kernel_rfl

/-! ## Commitments that give no instance -/

/-- What the command says of a text at the true claim and four zeros. -/
meta def answer (text : List Nat) : String :=
  let characters := fun (text : String) => Handed.written (text.toList.map (·.toNat))
  match prepare text "Entry" [] (characters "true") (characters "[0, 0, 0, 0]") with
  | .error why => why
  | .ok made => s!"runs at {made.claim.data} and {made.witness.data}"

/-- The text itself. -/
meta def whole : List Nat := text%

/-- A tree with no name for its hash. -/
meta def nameless : List Nat :=
  changed% "digest = 32, hash = \"sha2-256.mgf1\"" "digest = 32"

/-- No commitment to the message, in a text whose bound does not read the queries of its hash. -/
meta def without : List Nat := changed%
  "        entries = tree 1 (digest = 32, hash = \"sha2-256.mgf1\")
    lines = line::queries + 4
    // One in the size of the natural, times the bias of a block of three slots.
    guess = (2 ^ 128 + 1) ^ 3 / 2 ^ 384 * (1 / 2 ^ 128)
    // The hashes of the tree that the player asks, and twice the three of an opening.
    hashes = entries::queries + 6"
  "    lines = line::queries + 4
    guess = (2 ^ 128 + 1) ^ 3 / 2 ^ 384 * (1 / 2 ^ 128)
    hashes = 6"

/-- A commitment to a message that the protocol does not send. -/
meta def elsewhere : List Nat := changed% "        entries = tree 1" "        others = tree 1"

/--
info: runs at #[1] and #[0, 0, 0, 0]
the library does not close the deployment of Entry, with 3 as the most coins of a block
Entry has no instance: its deployment does not have entries as the text has it, and each unit that
its protocol, its relation or what they call mentions needs a line there, as does each kind of
messages
the text:42:9: scheme: the protocol of the scheme has no oracle message of a kind of this name
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  for text in [whole, nameless, without, elsewhere] do IO.println (answer text)

/-! ## What the command says of the goals

Under each theorem stands the bound of its own goal, at every class of queries that this bound
reads. -/

/--
info: soundness: QuodSchemes.OpenedEntry.Published.sound_opening_goal
  bound: at most 2^-63.9 at `line::queries` = `entries::queries` = 2^64, at most 2^-47.9 at 2^80
completeness: QuodSchemes.OpenedEntry.Published.complete_opening_goal
  bound: 0
-/
#guard_msgs in
#eval show IO Unit from do
  match placeIn whole "Entry" [] with
  | .error why => throw (.userError why)
  | .ok (_, _, placed) => for line in (Support.RunPath.goalLines placed).1 do IO.println line

end QuodSchemesTests.OpenedEntry.Path
