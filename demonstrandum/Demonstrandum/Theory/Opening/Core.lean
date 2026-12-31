module

public import Demonstrandum.Theory.Oracle

/-!
# Commitments opened during the decision

The rules of the commitments of a decision that asks for openings (`Rules`) say how a payload
reads at a position (`Rules.read`), how a commitment of each label holds its payload
(`Rules.holding`, a `Holding`: extracted from the log of the
primitive, or bound only), and how a list of occurrences is checked over the primitive
(`Rules.check`). An occurrence (`Assertion`) is a label, a commitment, a position, a reply and
its evidence; two occurrences may have the same label, commitment and position. A check gives a
report (`Report`): a pass, which accepts every occurrence offered, or a failure with the
occurrences verified on their own (`Report.passed`, `Report.accepted`). Checks of each
occurrence apart, none reading the result of another, are one such check (`checkEach`).

A query of the decision is answered on the wire by one plain value, which a format (`Format`) reads
at the query's label as a reply and its evidence; the format writes each pair as a value that reads
back as it (`Format.roundtrip`). The value names neither a commitment nor a position: the query
gives both. The decision driven by the format (`driveDecision`) is a hearing process: at each query
it hears one value, rejects a handle or a value that the format does not read, gives the reply to
the decision and records the occurrence, and it ends at the decision's output with the occurrences
in the order heard (`Result`). That list is what the referee reads; no later query is answered from
it.

The compiled interaction (`Rules.compile`) hears the interaction at names positioned at
commitments (`NamedInteraction.over`, of `Demonstrandum.Theory.Oracle`) and then the decision
driven at the view and the commitments heard (`openingHearing`); its transcript (`Transcript`) holds
both. Its decision checks the recorded occurrences and gives the output where the check passes.
The compilation counts neither queries nor handles. A query budget is apart from it: a query
is charged one question and the tariff of its label (`charge`), and a program stays within a
count and a work by the probability library's charge bound (`PFunctor.FreeM.IsChargeBound`) at
that charge: along every branch of answers, inconsistent answers to one query included, it asks
at most the count of queries and the tariffs of their labels add up to at most the work; a
tariff of zero counts queries only. An interaction at names is bounded (`Bounded`) where its
decision stays within the two at every claim and view, and the cost of a list of occurrences
(`cost`) is the sum of their tariffs, so that what is said and the work of the check are counted
apart.
-/

namespace Demonstrandum

open OracleSpec

@[expose] public section

/-- How a commitment of one label holds a payload. -/
inductive Holding {ι : Type} (prim : OracleSpec.{0, 0} ι) (Com Payload : Type) : Type where
  /-- The payload is extracted from what has been asked of the primitive when the commitment
  was declared: a hash, or a group under an idealization that logs representations. -/
  | extracts (extract : Com → QueryLog prim → Payload)
  /-- The commitment binds only: no function of the commitment and the log gives its payload,
  as for a commitment of a pairing in the standard model. -/
  | binds

end

end Demonstrandum

namespace Demonstrandum.Opening

open OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

/-- One occurrence. Different occurrences can have identical first three components. -/
abbrev Assertion (Com Position Reply Evidence : Label → Type) :=
  (label : Label) × Com label × Position label × Reply label × Evidence label

/-- A plain chunk interpreted at the queried label, including its static parameters.
A position can affect the value of the evidence but cannot change its type. -/
structure Format (Plain : Type) (Reply Evidence : Label → Type) where
  read : (l : Label) → Plain → Option (Reply l × Evidence l)
  write : (l : Label) → Reply l × Evidence l → Plain
  roundtrip : ∀ l pair, read l (write l pair) = some pair

/-- A successful batch certifies every occurrence. After a failure the provider's
own game still credits individually verified occurrences. -/
inductive Report (α : Type) where
  | pass
  | fail (verified : List α)

/-- Whether a report is a pass. -/
def Report.passed {α : Type} : Report α → Bool
  | .pass => true
  | .fail _ => false

/-- The occurrences that a report accepts: every one offered at a pass, those verified at a
failure. -/
def Report.accepted {α : Type} (offered : List α) : Report α → List α
  | .pass => offered
  | .fail kept => kept

/-- The check can ask any primitive. A single joint check can return
`.pass` or `.fail []`. Public setup may parameterize this record. -/
structure Rules (prim : OracleSpec.{0, 0} ι)
    (Com Payload Position Reply Evidence : Label → Type) where
  read : ∀ l, Payload l → Position l → Reply l
  holding : ∀ l, Holding prim (Com l) (Payload l)
  check : List (Assertion Com Position Reply Evidence) →
    OracleComp prim (Report (Assertion Com Position Reply Evidence))

/-- Separate checks, with no dependence on the result of an earlier check. -/
def checkEach {α : Type} (test : α → OptionT (OracleComp prim) PUnit.{1}) :
    List α → OracleComp prim (Report α)
  | [] => pure .pass
  | a :: rest => do
    let ok ← (test a).run
    let later ← checkEach test rest
    match ok, later with
    | some _, .pass => pure .pass
    | some _, .fail kept => pure (.fail (a :: kept))
    | none, r => pure (.fail (r.accepted rest))

/-- The output is retained, even when the protocol returns more than a verdict. -/
abbrev Result (Com Position Reply Evidence : Label → Type) (Output : Type) :=
  Output × List (Assertion Com Position Reply Evidence)

/-- A transcript of the compiled interaction: the view and the commitments heard, with the
result of the driven decision. -/
abbrev Transcript (Com Position Reply Evidence : Label → Type) (View Output : Type) :=
  (View × Handles Label Com) × Result Com Position Reply Evidence Output

/-- The decision, each query interpreted by one plain hearing. -/
def driveDecision (format : Format Plain Reply Evidence)
    (decision : OracleComp (Queries Label Com Position Reply) (Option Output)) :
    Hearing (Heard Plain Label Com) CoinType Coin (Result Com Position Reply Evidence Output) :=
  OracleComp.construct
    (C := fun _ => Hearing (Heard Plain Label Com) CoinType Coin
      (Result Com Position Reply Evidence Output))
    (fun output => match output with
      | none => .reject
      | some value => .done (value, []))
    (fun query _ rest => .hear fun message =>
      match message with
      | .oracle _ _ => .reject
      | .plain chunk =>
        match format.read query.1 chunk with
        | none => .reject
        | some pair => (rest pair.1).map fun result =>
          (result.1, ⟨query.1, query.2.1, query.2.2, pair⟩ :: result.2))
    decision

variable [DecidableEq Label]
  (P : Rules prim Com Payload Position Reply Evidence) (format : Format Plain Reply Evidence)
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)

/-- The positioned interaction resolves each name against the commitments just heard.
There are no query or handle counts in the compilation. -/
def openingHearing (claim : Claim) (initial : View × Handles Label Com) :
    Hearing (Heard Plain Label Com) CoinType Coin
      (Transcript Com Position Reply Evidence View Output) :=
  (driveDecision format ((names.over Com).decision claim initial).run).map (initial, ·)

/-- The compiled interaction: the interaction at names positioned at commitments, then the driven
decision (`openingHearing`); its decision checks the recorded occurrences and gives the output where
the check passes. -/
def Rules.compile :
    AskingInteraction (Heard Plain Label Com) CoinType Coin prim Claim
      (Transcript Com Position Reply Evidence View Output) Output where
  hearing claim := ((names.over Com).hearing claim).bind (openingHearing format names claim)
  decision _ t := OptionT.mk do
    let report ← P.check t.2.2
    pure (if report.passed then some t.2.1 else none)

/-- The charge of a query at a tariff: one question, and the tariff of the query's label. A
tariff of zero counts just occurrences. -/
abbrev charge {Handle : Label → Type} (tariff : Label → Nat)
    (query : (label : Label) × Handle label × Position label) : Nat × Nat :=
  (1, tariff query.1)

/-- An interaction at names whose decision stays within the count and the work at every claim
and view. Every reply branch is covered, including inconsistent replies to the same question. -/
def Bounded (tariff : Label → Nat) (count work : Nat) : Prop :=
  ∀ claim view,
    PFunctor.FreeM.IsChargeBound (names.decision claim view).run (charge tariff) (count, work)

/-- The argument of the provider game accounts separately for communication and
the total verification work. This admits unbounded families of labels. -/
def cost (tariff : Label → Nat) (items : List (Assertion Com Position Reply Evidence)) : Nat :=
  (items.map fun a => tariff a.1).sum

end

end Demonstrandum.Opening
