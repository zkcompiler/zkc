module

public import QuodTests.Description.Folding
public import Demonstrandum.Source.Decides
public import Demonstrandum.Semantics.Function
public import DemonstrandumTests.Support.Unwritten
import Demonstrandum.Semantics.Kind

/-!
The test of degree by folding (`QuodTests.Description.Folding`) on the formal side: an
interpretation of its vocabulary, the interaction at names that its source gives, and queries
answered from the messages sent.

The interaction at names is made from the source: the hearing of its public verifier over
universal values, read at names as the hearing of a program is (`Demonstrandum.heardValue`),
and the decision fold, read as deciding (`Demonstrandum.decidingOf`). Its claim is a value of
the type of the description's claim, as the claim of the interaction of code is.
-/

namespace DemonstrandumTests.Folding

open Demonstrandum Demonstrandum.Source Quod.Datum

@[expose] public section

/-- The vocabulary of the description: two functions of positions and the kind `codeword`. -/
abbrev vocabulary : Vocabulary := QuodTests.Description.Folding.vocabulary

/-- An interpretation of the vocabulary: it has no primitive type, so its carriers are never
read; a position of the vector of two is the same position, or the position two further, of
the vector of four. -/
def interpretation : Interpretation vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions :=
    ((.total fun _ arguments => ⟨arguments.1.val, by
          have below : arguments.1.val < 2 := arguments.1.isLt
          change _ < 4
          omega⟩ :
        FunctionMeaning (fun _ => Unit) QuodTests.Description.Folding.lower),
      (.total fun _ arguments => ⟨arguments.1.val + 2, by
          have below : arguments.1.val < 2 := arguments.1.isLt
          change _ < 4
          omega⟩ :
        FunctionMeaning (fun _ => Unit) QuodTests.Description.Folding.upper), ())
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

/-! ## The interaction at names of a source -/

section Source

variable {v : Vocabulary} (I : Interpretation v)

/-- The ground type of the claim of a linked description at its naturals (the instance's,
then the description's own). -/
def claimType : ResolvedDescription → List Nat → GroundTy
  | .mk d n families _ _ _ _, sizes =>
    d.signature.claim.eval (sizes.drop n) (families.map (Ty.family (sizes.take n) [] [])) []

/-- The interaction at names that the source of a linked description gives at naturals: the
hearing of its hearer over universal values, each message heard at names read as the value
that the hearer hears; and its decision fold, read as deciding, whose queries are asked at the
label and the name of their handle. -/
def sourceInteraction (root : ResolvedDescription) (sizes : List Nat) :
    NamedInteraction (Val I.carrier) OracleLabel (CoinTypeOf v) (CoinOf I) (QueryPosition I)
      (AnswerOf I) (El I.carrier (claimType root sizes)) (Val I.carrier) (Val I.carrier) where
  hearing := fun claim =>
    (publicHearing I (decode I.carrier) root sizes (encode I.carrier _ claim)).reading
      (heardValue I)
  decision := fun claim transcript =>
    decidingOf I (linkedDecision I root sizes (encode I.carrier _ claim) transcript)

/-! ## Queries answered from the messages sent -/

/-- The answer of an admitted query has a value: the query of its kind is admitted at the
label, so its reply type has one. -/
theorem answer_hasValue {label : OracleLabel} (admitted : label.admitted v = true) :
    (label.answer v).hasValue = true := by
  unfold OracleLabel.admitted at admitted
  unfold OracleLabel.answer typeAt
  cases found : v.kind? label.kind with
  | none => rw [found] at admitted; cases admitted
  | some kind =>
    rw [found] at admitted
    exact (readable_of_admits admitted).has

/-- Some answer at an admitted label. -/
noncomputable def someAnswer {label : OracleLabel} (admitted : label.admitted v = true) :
    AnswerOf I label :=
  Classical.choice (nonempty_of_hasValue I _ (answer_hasValue admitted))

/-- The queries of a decision answered from the messages sent, as the store answers them
(`Sent.answer`): the read of the kind of the payload sent at the query's name, where that
payload is of the query's label. A query is answered whatever it asks, so where the store has
no answer (no message at the name, or one of another label) some answer stands in. -/
noncomputable def answersFrom (sent : List (Sent I)) : QueryImpl (Asks I) Id :=
  ⟨fun asked =>
    ((Sent.answer I sent asked).bind (decode I.carrier _)).getD (someAnswer I asked.2.2.property)⟩

end Source

/-! ## The description -/

/-- The interpretation of the tests. -/
abbrev I := interpretation

/-- The description linked with its check and its fold. -/
abbrev linked : ResolvedDescription := QuodTests.Description.Folding.linked

/-- The label of a codeword of Booleans of a length. -/
abbrev labelOf (length : Nat) : OracleLabel := ⟨key% "codeword", [length], [.bool]⟩

/-- The interaction at names of the description, at no naturals. -/
def named :
    NamedInteraction (Val I.carrier) OracleLabel (CoinTypeOf vocabulary) (CoinOf I)
      (QueryPosition I) (AnswerOf I) (El I.carrier (claimType linked [])) (Val I.carrier)
      (Val I.carrier) :=
  sourceInteraction I linked []

/-- The fold of a vector of four at a challenge: item `i` is
`first[i] xor (challenge and first[i + 2])`. -/
def folded (first : Fin 4 → Bool) (challenge : Bool) : Fin 2 → Bool :=
  fun index => xor (first ⟨index.val, by omega⟩) (challenge && first ⟨index.val + 2, by omega⟩)

/-- The messages sent: the vector of four, then a vector of two. -/
def sentOf (first : Fin 4 → Bool) (second : Fin 2 → Bool) : List (Sent I) :=
  [⟨labelOf 4, first⟩, ⟨labelOf 2, second⟩]

/-- The transcript at names: the first message's handle of name zero, the challenge, the
second message's handle of name one, the plain value and the position. -/
def transcriptOf (challenge final : Bool) (position : Fin 2) : Val I.carrier :=
  .tuple [.handle key% "codeword" [4] [.bool] 0, .bool challenge,
    .handle key% "codeword" [2] [.bool] 1, .bool final, .nat position.val]

end

end DemonstrandumTests.Folding
