module

public import Demonstrandum.Statement.Scheme
public import Quod.Datum.Check.Least
public import Quod.Datum.Equality

/-! What the tests of the headers of the schemes share (`QuodSchemesTests.<scheme>.Least`). -/

@[expose] public section

namespace QuodSchemesTests

open Quod.Datum Demonstrandum

/-- Whether the hearer, the decision and the program of the prover of a scheme are generated, and
each is its own least form: it declares what it mentions and nothing else. -/
def narrow (scheme : CheckedScheme) (vocabulary : Vocabulary) : Bool :=
  [scheme.hearer vocabulary, scheme.decision vocabulary, scheme.speaker vocabulary].all
    (·.any fun code => decide (code.least = code))

/-- Code without one declaration in each of its headers. -/
def without (mention : Mention) (code : Resolved) : Resolved :=
  code.mapVocabulary (·.vocabulary.without mention) (·.vocabulary.without mention)

end QuodSchemesTests
