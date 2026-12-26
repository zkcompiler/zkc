module

public import Demonstrandum.Theory.Provider.Compile
public import Demonstrandum.Theory.Interaction.Positional

/-!
# The kinds that an interaction at names hears, by place

**What a reader by position needs of an interaction.** A reader by position reads a wire
message at a place, the wire messages heard before it; it cannot see the coins. So what the
interaction hears at a place must be fixed by the messages heard before it, not by a coin: a plain
value, a commitment of one label, or nothing more, where the interaction has ended and the
opening phase begins (`NamedInteraction.KindsByPlace`). An interaction may hear any number of
commitments with coins between them and keep this: what turns on a coin is the values heard, not
their kinds. An interaction that hears a commitment on one coin and a plain value on another,
at the same place, does not. So it is a hypothesis that a scheme discharges. The hearing of a
description (`Demonstrandum.Source.Hearing`) does not give it in general: a branch
follows the arm that its subject selects, the subject may be a coin drawn before it, and two arms
may hear different kinds, or different numbers of values, from one place; and a call hears a
child at a claim that may be such a coin. A loop keeps it, since its count of rounds is a size
of the naturals. So the hearing gives it where no branch on a coin has arms that hear differently
and no call passes a coin to a child whose kinds depend on its claim.

**The count of commitments.** Code that keeps a bounded number of handles rejects past the
bound. That a named hearing hears at most so many commitments, with as many plain values as it
likes (`Hearing.HandlesAtMost`), is what makes the code's rejection a rejection of the compiled
hearing.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

section Wire

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply : Label → Type}
  {Claim View Output : Type}

@[expose] public section

/-- The kind of a heard value: none for a plain value, its label for a commitment. -/
def Heard.kind {Plain Label : Type} {Handle : Label → Type} :
    Heard Plain Label Handle → Option Label
  | .plain _ => none
  | .oracle label _ => some label

/-- **What a hearing hears at a place is fixed by the values heard before it.** At every node
reached after the values `before`: a node that hears is at a place of some kind and rejects a
value of another kind; an end is at a place of no kind. Coins keep the place. -/
def Hearing.KindsByPlace {Message Kind CoinType : Type} {Coin : CoinType → Type}
    {Transcript : Type} (kindOf : Message → Kind) (kindAt : List Message → Option Kind) :
    List Message → Hearing Message CoinType Coin Transcript → Prop
  | before, .done _ => kindAt before = none
  | _, .reject => True
  | before, .hear next => ∃ kind, kindAt before = some kind ∧ ∀ message,
      (kindOf message ≠ kind → next message = .reject) ∧
        Hearing.KindsByPlace kindOf kindAt (before ++ [message]) (next message)
  | before, .coin _ next => ∀ value, Hearing.KindsByPlace kindOf kindAt before (next value)

/-- **An interaction at names whose kinds are fixed by place**: at every claim, what its hearing
hears at a place, a plain value, a commitment of a label or nothing more, is the kind that
`kindAt` gives at the values heard before it. -/
def NamedInteraction.KindsByPlace
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (kindAt : Claim → List (Heard Plain Label (Name Label)) → Option (Option Label)) : Prop :=
  ∀ claim, Hearing.KindsByPlace Heard.kind (kindAt claim) [] (names.hearing claim)

/-- **A hearing hears at most a count of commitments**, and any number of plain values: a
commitment heard past the count is a rejection. -/
def Hearing.HandlesAtMost {Handle : Label → Type} {Transcript : Type} :
    Nat → Hearing (Heard Plain Label Handle) CoinType Coin Transcript → Prop
  | _, .done _ => True
  | _, .reject => True
  | count, .hear next => (∀ value, Hearing.HandlesAtMost count (next (.plain value))) ∧
      ∀ label handle, (count = 0 → next (.oracle label handle) = .reject) ∧
        Hearing.HandlesAtMost (count - 1) (next (.oracle label handle))
  | count, .coin _ next => ∀ value, Hearing.HandlesAtMost count (next value)

end

end Wire

end Demonstrandum
