module

public import Demonstrandum.Security.Spec.Interaction
public import Demonstrandum.Security.Spec.World

/-!
# The hearing process of a verifier's program

The theory speaks of a hearing process and reads no value. A protocol enters it by one
function: the program of the public verifier roles, a process, is read as a hearing process.
Where the program hears what a role outside says, a universal value is heard and read at the
type of the program's own node, and a value that does not read there is a rejection, as in a
run. Where it draws a coin and says it, a coin of the node's type is said. Any other node is
a rejection, and so is an exit: a verifier that takes part in a public-coin interaction does
nothing else before its decision.

So a step of a path of a program is a universal value that was heard, or a coin with its
ground type, and a path compares no node with another: following a program along a path
reads each heard value at the program's node. The types of coins are compared, which a
statement does classically; no game evaluates that comparison.

SKELETON: real. Owed: the interaction of a description, with its decision, once the
interpreter gives the meaning of the two programs; a uniform draw of every coin type as an
instance, from the model's sampling.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- A coin type of a vocabulary. -/
abbrev CoinTypeOf (vocabulary : Vocabulary) :=
  { type : GroundTy // isCoin (coinType vocabulary) type = true }

/-- The values of a coin type. -/
abbrev CoinOf (I : Interpretation vocabulary) (type : CoinTypeOf vocabulary) : Type :=
  El I.carrier type.val

/-- Whether an operation hears what a role outside says in public: a value, or the handle of
an oracle message. -/
def hearsValue : OperationKey → Bool
  | .ofKind _ .receive => true
  | key => key == Core.receive.key

/-- The hearing process at one node of a verifier's program, given the hearing process after
each reply. -/
def hearingAt (I : Interpretation vocabulary) {α : Type} (operation : Operation I)
    (after : El I.carrier operation.reply →
      Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) α) :
    Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) α :=
  if hearsValue operation.declaration.key then
    .hear fun message =>
      match decode I.carrier operation.reply message with
      | some value => after value
      | none => .reject
  else if coin : [Core.coin.key].contains operation.declaration.key = true then by
    obtain ⟨declaration, naturals, types, admitted, _⟩ := operation
    have same := declaration_of_key Core.coin declaration naturals types admitted rfl coin
    subst same
    exact .coin ⟨coinOf types, isCoin_coinOf Core.coin naturals types rfl admitted⟩ after
  else .reject

/-- The hearing process of a verifier's program. -/
def hearingOf (I : Interpretation vocabulary) {α : Type} :
    Process I α → Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) α :=
  OracleComp.construct
    (C := fun _ => Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) α)
    Hearing.done
    fun asked _ after =>
      match asked, after with
      | .inl operation, after => hearingAt I operation after
      | .inr _, _ => .reject

end

end Demonstrandum
