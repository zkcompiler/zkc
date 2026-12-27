module

public import QuodSchemes.OpenedEntry.Generated

/-!
# The generated programs of the opened entry

The programs whose digests `QuodSchemesTests.OpenedEntry.Digest` pins and whose sequences of bytes
`scripts/check_digests.py --write` writes. This module pins nothing, so it builds where a program
is another than the one whose digest is pinned.

Where the tests change the scheme, its vocabulary has more declarations, or its protocol has a kind
more. The deployment of such a scheme is made in its vocabulary, with a tree for each of its kinds
(`over`).
-/

namespace QuodSchemesTests.OpenedEntry.Programs

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry

@[expose] public section

/-- The generated verifier and prover. -/
def verifier : Resolved := verifierCode
def prover : Resolved := proverCode

/-- A tree as the commitment to a kind whose payload is a vector as long as that of the entries,
with what a prover runs of it. -/
def tree (kind : KindDecl) : CommittingUse :=
  ⟨⟨kind, QuodLibrary.HashTree.code kind.key 0 digest [] kind layout⟩,
    QuodLibrary.HashTree.committing kind.key 0 digest [] kind layout⟩

/-- The deployment over the line of the scheme in a vocabulary, with a tree for each of some kinds.
In the scheme's own vocabulary and with a tree for its kind it is the deployment that the goals are
stated at. -/
def over (whole : Vocabulary) (kinds : List KindDecl := [entries]) : Deployment :=
  QuodLibrary.Transport.committedDeployment whole (kinds.map tree) purpose 0 slot 3
    library.interpretation.ranks.sizes

example : over vocabulary = overLine := rfl

end

end QuodSchemesTests.OpenedEntry.Programs
