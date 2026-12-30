module

public import Demonstrandum.Semantics.Unsized.Decides
public import Demonstrandum.Source.Round
public import Demonstrandum.Source.Supported
import Demonstrandum.Semantics.Checked.Larger
import Demonstrandum.Source.Decision.Tree
import Demonstrandum.Source.Round.Code
import Demonstrandum.Source.Round.Steps
import Demonstrandum.Source.Unsized.Larger

/-!
# The decision of a round as typed code

Projection gives the decision of a linked description as code, and what that code means is the
decision of the description (`Demonstrandum.Source.decision_code`). So where a decision as typed
code is that code (`Judgement.decides`), it is what the description decides (`Judgement.judged_eq`),
and for a round it is what the round gives at a claim and the values of its wire
(`Judgement.gives_eq`).
-/

namespace Demonstrandum.Unsized

open Quod.Datum Demonstrandum.Source

@[expose] public section

variable {table : List Primitive}

/-- Whether a decision as typed code is the decision that projection gives for a linked description,
at the types that the description declares. -/
def Judgement.decides (judgement : Judgement table) (vocabulary : Vocabulary)
    (root : ResolvedDescription) : Bool :=
  match root.program? vocabulary .decide with
  | some code => judgement.is code && decide (code.signature.naturals = naturalsOf root ∧
      code.signature.parameters =
        [root.source.signature.claim, root.source.signature.transcript] ∧
      code.signature.result = root.source.signature.output)
  | none => false

/-- Whether also the description is a round whose types are checked. -/
def Judgement.decidesRound (judgement : Judgement table) (vocabulary : Vocabulary)
    (root : ResolvedDescription) : Bool :=
  typedTree vocabulary root && Round.isRound root && judgement.decides vocabulary root

/-- **What a round gives at types that equal its own**: those of the claim, of the wire and of the
output claim as an author writes them. -/
def givesAt {vocabulary : Vocabulary} {I : Interpretation vocabulary} {At : OracleLabel → Type}
    (behind : Round.Behind I At) {root : ResolvedDescription} {sizes : List Nat}
    {claim output : GroundTy} {wire : List Round.Entry}
    (sameClaim : Round.claimType root sizes = claim) (sameWire : Round.wire root sizes = wire)
    (sameOutput : Round.outputType root sizes = output) (stated : El I.carrier claim)
    (values : Round.Values I At wire) : Option (El I.carrier output) :=
  sameOutput ▸ Round.gives behind root sizes (sameClaim ▸ stated) (sameWire ▸ values)

end

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {table : List Primitive}
  {functions : Primitive.Values I.carrier table}

theorem judgedBy_orReject (known : Known I) {α : Type} (found : Option α) :
    judgedBy I known (orReject found : Process I α) = OptionT.mk (some found) := by
  cases found with
  | none => exact judgedBy_exit _
  | some value => exact judgedBy_pure value

/-- **What a linked description decides is the value of its decision as typed code.** Where that has
none the description rejects. A decision as typed code asks no query, so what would answer one is
free. -/
theorem Judgement.judged_eq {part : Vocabulary} (holds : vocabulary.holds part = true)
    (agree : Interprets I table functions) (missing : (key : Key) → I.carrier key)
    {judgement : Judgement table} {root : ResolvedDescription}
    (is : judgement.decides part root = true) (known : Known I)
    {sizes : List Nat} (counted : sizes.length = naturalsOf root)
    (claim : El I.carrier (root.source.signature.claim.tidy sizes [] []))
    (transcript : El I.carrier (root.source.signature.transcript.tidy sizes [] []))
    {found : Option (judgement.result.Value I.carrier)}
    (valued : judgement.value functions I.equal sizes
      (Shape.loosenAll missing judgement.parameters
        (Ty.tidyAll sizes [] [] [root.source.signature.claim, root.source.signature.transcript])
        (claim, transcript, ())) = found) :
    judgedBy I known (linkedDecision I root sizes (encode I.carrier _ claim)
        (encode I.carrier _ transcript)) =
      OptionT.mk (some (found.map
        (judgement.result.write (root.source.signature.output.tidy sizes [] [])))) := by
  subst valued
  unfold Judgement.decides at is
  split at is
  · rename_i code found
    have projected := ResolvedDescription.program?_of_holds holds found
    obtain ⟨is, same⟩ := Bool.and_eq_true_iff.mp is
    obtain ⟨naturals, parameters, result⟩ := of_decide_eq_true same
    have law := Judgement.meaning_eq holds agree missing is
      (ResolvedDescription.program_spec.mp found).2 sizes (counted.trans naturals.symm)
    rw [parameters, result] at law
    have here := law (claim, transcript, ())
    unfold judgedBy
    rw [← decision_code projected]
    refine Eq.trans ?_ (judgedBy_orReject known _)
    unfold judgedBy
    rw [← here]
    rfl
  · cases is

/-- What a round gives at types that equal those of the description, from the value of its
decision. -/
private theorem gives_of_valued {part : Vocabulary} (holds : vocabulary.holds part = true)
    (agree : Interprets I table functions) (missing : (key : Key) → I.carrier key)
    {judgement : Judgement table} {root : ResolvedDescription}
    (is : judgement.decidesRound part root = true) {At : OracleLabel → Type}
    (behind : Round.Behind I At) {sizes : List Nat} (counted : sizes.length = naturalsOf root)
    {claim output : GroundTy} {wire : List Round.Entry}
    (sameClaim : Round.claimType root sizes = claim) (sameWire : Round.wire root sizes = wire)
    (sameOutput : Round.outputType root sizes = output) (stated : El I.carrier claim)
    (values : Round.Values I At wire)
    (given : El I.carrier (root.source.signature.claim.tidy sizes [] []))
    (transcript : El I.carrier (root.source.signature.transcript.tidy sizes [] []))
    (isClaim : encode I.carrier _ given = encode I.carrier claim stated)
    (isWire : encode I.carrier _ transcript = .tuple (Round.fields behind.name wire [] values))
    {found : Option (judgement.result.Value I.carrier)}
    (valued : judgement.value functions I.equal sizes
      (Shape.loosenAll missing judgement.parameters
        (Ty.tidyAll sizes [] [] [root.source.signature.claim, root.source.signature.transcript])
        (given, transcript, ())) = found)
    (result : Option (El I.carrier output))
    (written : found.map
        (judgement.result.write (root.source.signature.output.tidy sizes [] [])) =
      result.map (encode I.carrier output)) :
    givesAt behind sameClaim sameWire sameOutput stated values = result := by
  subst sameClaim sameWire sameOutput
  change Round.gives behind root sizes stated values = result
  obtain ⟨both, decides⟩ := Bool.and_eq_true_iff.mp is
  obtain ⟨typed, inClass⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨named, same⟩ := Round.fields_byName behind.name _ [] values []
  unfold Round.gives
  rw [same, ← Round.decides_of_steps (typedTree_of_holds holds root typed) counted inClass, ← same,
    ← isWire, ← isClaim, Judgement.judged_eq holds agree missing decides _ counted given transcript
    valued, written]
  cases result with
  | none => rfl
  | some value => exact decode_encode _ _ value

/-- **What a round gives is the value of its decision as typed code**, at the types of the claim, of
the wire and of the output claim as an author writes them. It gives none just where the decision
has none, and there it rejects. A value of the decision has no lengths and no bounds, and `tight`
gives it those of its type: that this is the same value is asked of the one that the decision
gives, since a value past a bound has no other. -/
theorem Judgement.gives_eq {part : Vocabulary} (holds : vocabulary.holds part = true)
    (agree : Interprets I table functions) (missing : (key : Key) → I.carrier key)
    {judgement : Judgement table} {root : ResolvedDescription}
    (is : judgement.decidesRound part root = true) {At : OracleLabel → Type}
    (behind : Round.Behind I At) {sizes : List Nat} (counted : sizes.length = naturalsOf root)
    {wire : List Round.Entry}
    (sameClaim : Round.claimType root sizes = root.source.signature.claim.tidy sizes [] [])
    (sameWire : Round.wire root sizes = wire)
    (sameOutput : Round.outputType root sizes = root.source.signature.output.tidy sizes [] [])
    (claim : El I.carrier (root.source.signature.claim.tidy sizes [] []))
    (values : Round.Values I At wire)
    (transcript : El I.carrier (root.source.signature.transcript.tidy sizes [] []))
    (isWire : encode I.carrier _ transcript = .tuple (Round.fields behind.name wire [] values))
    {found : Option (judgement.result.Value I.carrier)}
    (valued : judgement.value functions I.equal sizes
      (Shape.loosenAll missing judgement.parameters
        (Ty.tidyAll sizes [] [] [root.source.signature.claim, root.source.signature.transcript])
        (claim, transcript, ())) = found)
    (tight : judgement.result.Value I.carrier →
      El I.carrier (root.source.signature.output.tidy sizes [] []))
    (written : ∀ output, found = some output →
      judgement.result.write (root.source.signature.output.tidy sizes [] []) output =
        encode I.carrier _ (tight output)) :
    givesAt behind sameClaim sameWire sameOutput claim values = found.map tight :=
  gives_of_valued holds agree missing is behind counted sameClaim sameWire sameOutput claim values
    claim transcript rfl isWire valued _ (by
      cases found with
      | none => rfl
      | some output => exact congrArg some (written output rfl))

/-! ## The types of a round as an author writes them -/

/-- What a round says and what it draws, in the order of its wire: whether it is said, and its type
as the description writes it. Nothing where it commits to a message or draws a row. -/
@[expose] def wireWritten : List Local → Option (List (Bool × Ty))
  | [] => some []
  | .hear type :: rest => (wireWritten rest).map ((true, type) :: ·)
  | .given type :: rest => (wireWritten rest).map ((false, type) :: ·)
  | .hearHandle _ _ :: _ | .loop _ _ _ _ :: _ => none
  | _ :: rest => wireWritten rest

/-- The entry of a wire at a scale, with its type as an author writes it. -/
@[expose] def entryRead (scale : Round.Scale) : Bool × Ty → Round.Entry
  | (true, type) => .said (type.tidy scale.naturals scale.families [])
  | (false, type) => .drawn (type.tidy scale.naturals scale.families [])

private theorem wireOf_written (scale : Round.Scale) (steps : List Local) :
    ∀ entries, wireWritten steps = some entries →
      Round.wireOf scale steps = entries.map (entryRead scale) := by
  induction steps with
  | nil =>
    intro entries written
    cases written
    rfl
  | cons step rest next =>
    intro entries written
    cases step with
    | hear type | given type =>
      obtain ⟨others, found, rfl⟩ := Option.map_eq_some_iff.mp written
      simp only [Round.wireOf, List.map_cons, entryRead, Round.Scale.type, Ty.tidy_eq,
        next others found]
    | hearHandle | loop => cases written
    | _ => exact next entries written

/-- **The wire of a round at sizes**, with the types of what is said and drawn as an author writes
them. -/
theorem wire_written {root : ResolvedDescription} {entries : List (Bool × Ty)}
    (written : wireWritten (Round.publicView root).body.steps = some entries) (sizes : List Nat) :
    Round.wire root sizes = entries.map (entryRead (Round.scaleOf root sizes)) :=
  wireOf_written _ _ _ written

end

end Demonstrandum.Unsized
