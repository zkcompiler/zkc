module

public import Demonstrandum.Security.Spec.Interaction
public import Demonstrandum.Security.Spec.World

/-!
# The hearing process of a verifier's program

The theory speaks of a hearing process and reads no value. A protocol enters it by one
function: the program of the public verifier roles, a process, is read as a hearing process.
Where the program hears what a role outside says, a universal value is heard and read at the
type of the program's own node, and a value that does not read there is a rejection, as in a
run. Where it draws a coin and says it, a coin of the node's type is said. The program's
rejection is a rejection.

The process ends with the program's result, or with none. It has none where the program
stops, and where the program does what a public-coin verifier does not: any other operation
before its decision. A game reads an end with no result as it reads a stop: for the
adversary where the adversary wins by an acceptance, and as a failure where the honest code
must accept. So no statement about a program holds by a rejection that the program did not
make.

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
      Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Option α)) :
    Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Option α) :=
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
  else .done none

/-- The hearing process of a verifier's program: it ends with the program's result, or with
none where the program stops or is no public-coin verifier. -/
def hearingOf (I : Interpretation vocabulary) {α : Type} :
    Process I α → Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Option α) :=
  OracleComp.construct
    (C := fun _ => Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Option α))
    (fun result => .done (some result))
    fun asked _ after =>
      match asked, after with
      | .inl operation, after => hearingAt I operation after
      | .inr .reject, _ => .reject
      | .inr .stop, _ => .done none

end

end Demonstrandum
