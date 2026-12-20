module

public import Demonstrandum.Theory.Provider.Compile
public import DemonstrandumTests.Theory.Commitment
public import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod

/-!
Compiling at the trivial provider and at the provider of a commitment package.

The first shape of protocol: a message read whole and one challenge. A plain element of a
field is heard and a coin of the field is said; the decision accepts where the element is the
first element of the claim plus the coin times the difference of the two. It has no oracle
message, so it is deployed by the trivial provider, whose compiled interaction is the
interaction itself: the same hearing with nothing opened after it, and the same acceptance.

The commitment package of the tests of commitments, as a provider, compiles an interaction as
the package does.

The compiled decision reads the checked table within the handles heard. A provider whose check
answers every name at every label (`everyName`) gives a table that answers a name past the
handles heard and a name of a handle at another label than its own; the compiled decision
accepts where the decision asks the name of a handle at its label, and refuses where it asks
either of the other two.
-/

namespace DemonstrandumTests.Theory.Provider.Compile

open Demonstrandum OracleSpec OracleComp

@[expose] public section

/-! ## A message read whole and one challenge -/

variable (F : Type) [Field F] [DecidableEq F]

/-- A plain element is heard and a coin is said; the decision accepts where the element is the
first element of the claim plus the coin times the difference of the two. No label. -/
def whole : NamedInteraction F Empty Unit (fun _ => F) Empty.elim Empty.elim (F × F) (F × F)
    Unit where
  hearing := fun _ => .hear fun
    | .plain value => .coin () fun coin => .done (value, coin)
    | .oracle label _ => label.elim
  decision := fun claim view =>
    if view.1 = claim.1 + view.2 * (claim.1 - claim.2) then pure () else failure

/-- No query of the decision: there is no label. -/
def noQuery {ι : Type} (prim : OracleSpec.{0, 0} ι) :
    QueryImpl (Queries Empty Empty.elim Empty.elim Empty.elim) (OptionT (OracleComp prim)) :=
  ⟨fun asked => asked.1.elim⟩

/-- A primitive for the examples: a hash of a bit to a bit. -/
abbrev BitHash : OracleSpec.{0, 0} Bool := Bool →ₒ Bool

/-- The hash that answers each bit by itself. -/
def itself : QueryImpl BitHash Id := ⟨fun bit => bit⟩

-- The trivial provider compiles the hearing of the whole shape to itself, with nothing opened.
example (claim : F × F) :
    ((Provider.trivial BitHash F Unit fun _ => F).compile (fun label => label.elim)
        (whole F)).hearing claim =
      (((whole F).over Empty.elim).hearing claim).map fun transcript => (transcript, ()) :=
  Provider.trivial_hearing _ _ claim

-- After the element and the coin, the compiled hearing ends with them and nothing opened.
example (claim : F × F) (value coin : F) :
    (((Provider.trivial BitHash F Unit fun _ => F).compile (fun label => label.elim)
        (whole F)).hearing claim).advance [.heard (.plain value), .coin () coin] =
      some (.done (((value, coin), []), ())) := by
  rw [Provider.trivial_hearing]
  rfl

/-- Five is prime, so its integers modulo it are a field. -/
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

-- At the claim `(1, 2)`, the element 3 passes at the coin 3, as `1 + 3 * (1 - 2) = 3`: the
-- compiled interaction accepts exactly where the interaction does, and it does here.
example : (((Provider.trivial BitHash (ZMod 5) Unit fun _ => ZMod 5).compile
    (fun label => label.elim) (whole (ZMod 5))).answered itself).accepts (1, 2)
      (((3, 3), []), ()) () :=
  (Provider.trivial_accepts _ _ itself (1, 2) ((3, 3), []) ()).mpr rfl

-- At the coin 0 it does not pass, and the compiled interaction rejects.
example : ¬ (((Provider.trivial BitHash (ZMod 5) Unit fun _ => ZMod 5).compile
    (fun label => label.elim) (whole (ZMod 5))).answered itself).accepts (1, 2)
      (((3, 0), []), ()) () := by
  rw [Provider.trivial_accepts _ _ itself]
  show ¬ (none : Option Unit) = some ()
  decide

-- The decision of the compiled interaction is the interaction's, with any handler of its
-- queries, of which there are none.
example (claim : ZMod 5 × ZMod 5) (view : ZMod 5 × ZMod 5) :
    ((Provider.trivial BitHash (ZMod 5) Unit fun _ => ZMod 5).compile (fun label => label.elim)
        (whole (ZMod 5))).decision claim ((view, []), ()) =
      decideWith (noQuery BitHash) (((whole (ZMod 5)).over Empty.elim).decision claim
        (view, [])) :=
  Provider.trivial_decision _ _ claim _ _

-- The trivial provider's prover passes its check: there is nothing to open.
example : (Provider.trivial BitHash (ZMod 5) Unit fun _ => ZMod 5).Opens :=
  Provider.trivial_opens

/-! ## The provider of a commitment package -/

open DemonstrandumTests.Theory.Commitment in
/-- The package of the tests of commitments as a provider: the prover commits to a list of
items by its hash and opens with the list of the one commitment. -/
def packageProvider : Provider toyHash (List Nat) Nat Unit (fun _ => Bool) Fin (fun _ => Nat)
    Byte Items :=
  Provider.ofPackage package read (fun _ => Unit)
    (fun _ items => (fun digest => (digest, ())) <$> liftM (toyHash.query items))
    fun committed _ =>
      match committed with
      | [⟨_, _, items, _⟩] => items
      | _ => []

open DemonstrandumTests.Theory.Commitment in
-- The provider compiles the interaction of the tests of commitments as the package does.
example : (packageProvider.compile (fun _ => 1) names).hearing =
    (package.compile names).hearing :=
  Provider.ofPackage_hearing package read _ _ _ _ names

open DemonstrandumTests.Theory.Commitment in
example (claim : Nat) (transcript : ((Nat × Bool) × Handles Nat Byte) × List Nat) :
    (packageProvider.compile (fun _ => 1) names).decision claim transcript =
      (package.compile names).decision claim transcript :=
  Provider.ofPackage_decision package read _ _ _ _ names claim transcript

-- Each label of the package's provider extracts its payload.
example (label : Nat) : ∃ extract, packageProvider.holding label = .extracts extract :=
  ⟨_, rfl⟩

/-! ## The table read within the handles heard -/

/-- A provider whose check answers every name, at every label and position, with true: nothing
is opened, and a commitment is the bit committed. -/
def everyName : Provider BitHash Bool (Fin 2) Unit (fun _ => Bool) (fun _ => Unit)
    (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) where
  Opened := Unit
  opening := fun _ _ => .done ()
  check := fun _ _ => pure fun _ _ _ => some true
  read := fun _ bit _ => bit
  holding := fun _ => .binds
  Kept := fun _ => Unit
  commit := fun _ bit => pure (bit, ())
  respond := fun _ _ _ => pure ()

/-- One oracle message of the label zero; the decision asks a label at the name of the message
plus an offset, and accepts where the answer is true. -/
def askAt (label : Fin 2) (offset : Nat) : NamedInteraction Bool (Fin 2) Unit (fun _ => Bool)
    (fun _ => Unit) (fun _ => Bool) Unit Nat Unit where
  hearing := fun _ => .hear fun
    | .oracle heard name => if heard = 0 then .done name else .reject
    | .plain _ => .reject
  decision := fun _ name => do
    let bit ← OptionT.lift (liftM ((Queries (Fin 2) (Name (Fin 2)) (fun _ => Unit)
      fun _ => Bool).query ⟨label, name + offset, ()⟩))
    if bit then pure () else failure

-- The compiled hearing hears one commitment of the label zero, at the name zero, and opens
-- nothing.
example (label : Fin 2) (offset : Nat) :
    ((everyName.compile (fun _ => 1) (askAt label offset)).hearing ()).advance
      [.heard (.oracle 0 true)] = some (.done ((0, [⟨0, true⟩]), ())) := rfl

-- The table that the check gives answers the name one, past the one handle heard, and the name
-- zero at the label one, which is not the label of the handle there.
example : (simulateQ itself (everyName.check [⟨0, true⟩] ()).run).run.map
    (fun table => (table 0 1 (), table 1 0 ())) = some (some true, some true) := rfl

-- Read within the handles heard, it answers neither.
example : AnswerTable.within (Com := fun _ => Bool) [⟨0, true⟩]
      (fun _ _ _ => some true : AnswerTable (Fin 2) (Name (Fin 2)) (fun _ => Unit) fun _ => Bool)
      0 1 () = none ∧
    AnswerTable.within (Com := fun _ => Bool) [⟨0, true⟩]
      (fun _ _ _ => some true : AnswerTable (Fin 2) (Name (Fin 2)) (fun _ => Unit) fun _ => Bool)
      1 0 () = none := ⟨rfl, rfl⟩

-- The decision that asks the name of the handle at its label is accepted.
example : ((everyName.compile (fun _ => 1) (askAt 0 0)).answered itself).accepts ()
    ((0, [⟨0, true⟩]), ()) () := rfl

-- The decision that asks the name past the handles heard is refused, where the table answers.
example : ¬ ((everyName.compile (fun _ => 1) (askAt 0 1)).answered itself).accepts ()
    ((0, [⟨0, true⟩]), ()) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- The decision that asks the name of the handle at the other label is refused, where the table
-- answers.
example : ¬ ((everyName.compile (fun _ => 1) (askAt 1 0)).answered itself).accepts ()
    ((0, [⟨0, true⟩]), ()) () := by
  show ¬ (none : Option Unit) = some ()
  decide

end

end DemonstrandumTests.Theory.Provider.Compile
