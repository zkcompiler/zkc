module

public import Zkc.Core.Program.Dialects

@[expose] public section

/-!
No instruction of a protocol makes a value of a sealed type.

A sealed type (`Ty.sealed`) has the values of its representation, and what seals it is what a
program cannot write. No literal reads at one (`Ty.scan`). The core's own operations on tuples,
records, sequences and variants carry a sealed value in and out and give only what their operands
held. What is left is decided here, of each instruction of a protocol's body:

- a row or a function that a computation applies has no sealed type in its signature, so what
  it gives holds none;
- a coin is not drawn at a type that holds one;
- a flow of a type that holds a sealed type is a flow of that sealed type itself, whose
  representation holds none, so that a role gets a sealed value as a message of its own or not
  at all.

A request may give one. Who may own such a request is a rule of the scheme that deploys the
program, where the service that answers it is known.

It is defined by its decision, as the count of uses is: the first instruction that could make
one.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- One of the types holds a sealed type. -/
def anyHoldsSealed (types : List V.Ty) : Bool :=
  types.any Ty.holdsSealed

/-- The type holds no sealed type, or is one whose representation holds none. -/
def Ty.sealedWhole {K : Type} : Ty K → Bool
  | .sealed _ representation => !representation.holdsSealed
  | τ => !τ.holdsSealed

/-- The operation has a signature of its own with a sealed type in it: a row's, a function's. -/
def LocalOp.signedSealed {fns : List (FnHeader V)} {ins outs : List V.Ty} :
    LocalOp V fns ins outs → Bool
  | .row _ signature _ => anyHoldsSealed signature.ins || anyHoldsSealed signature.outs
  | .call (hdr := hdr) _ => anyHoldsSealed hdr.ins || anyHoldsSealed hdr.outs
  | .owned _ => false
  | .literal .. => false

variable {hs : Headers V}

/-- The operation could make a value of a sealed type, or pass one inside another value. -/
def ProtocolOp.unseals {ins outs : List (LTy V)} : ProtocolOp V hs ins outs → Bool
  | .compute _ o _ _ _ _ => o.signedSealed
  | .flow (τ := τ) .. => !τ.sealedWhole
  | .given (.coin _) _ _ _ τ _ _ _ => τ.holdsSealed
  | .given (.request _) .. => false
  | .narrow .. => false
  | .apply .. => false

mutual
  /-- The first instruction of a region that could make a value of a sealed type, with the
  blocks around it. -/
  def Term.unsealedAt (blocks : List (Key × Nat)) : {Γ : Ctx (LTy V)} → {outs : List (LTy V)} →
      Term (protocolDialect V hs) Γ outs → Option (List (Key × Nat) × Key)
    | _, _, .ret _ => none
    | _, _, .op key o _ _ rest =>
        cond o.unseals (some (blocks, key)) (Term.unsealedAt blocks rest)
    | _, _, .guard _ _ _ _ _ rest => Term.unsealedAt blocks rest
    | _, _, .choose _ _ _ _ _ onTrue onFalse _ rest =>
        match Term.unsealedAt blocks onTrue with
        | some found => some found
        | none =>
            match Term.unsealedAt blocks onFalse with
            | some found => some found
            | none => Term.unsealedAt blocks rest
    | _, _, .cases _ _ _ _ _ arms _ rest =>
        match Arms.unsealedAt blocks arms with
        | some found => some found
        | none => Term.unsealedAt blocks rest
    | _, _, .loop _ _ _ _ _ _ body _ rest =>
        match Term.unsealedAt blocks body with
        | some found => some found
        | none => Term.unsealedAt blocks rest
    | _, _, .block key number body _ rest =>
        match Term.unsealedAt (blocks ++ [(key, number)]) body with
        | some found => some found
        | none => Term.unsealedAt blocks rest
    | _, _, .attempt _ _ _ _ body _ rest =>
        match Term.unsealedAt blocks body with
        | some found => some found
        | none => Term.unsealedAt blocks rest
  /-- The same, for the arms of a case analysis. -/
  def Arms.unsealedAt (blocks : List (Key × Nat)) : {Γ : Ctx (LTy V)} →
      {mid payloads : List (LTy V)} → Arms (protocolDialect V hs) Γ mid payloads →
        Option (List (Key × Nat) × Key)
    | _, _, _, .nil => none
    | _, _, _, .cons _ arm rest =>
        match Term.unsealedAt blocks arm with
        | some found => some found
        | none => Arms.unsealedAt blocks rest
end

/-- No instruction of the body makes a value of a sealed type: no row, function or coin gives
one, and one flows as itself. -/
def Term.KeepsSeals {Γ : Ctx (LTy V)} {outs : List (LTy V)}
    (body : Term (protocolDialect V hs) Γ outs) : Prop :=
  Term.unsealedAt [] body = none

instance Term.decideKeepsSeals {Γ : Ctx (LTy V)} {outs : List (LTy V)}
    (body : Term (protocolDialect V hs) Γ outs) : Decidable body.KeepsSeals :=
  inferInstanceAs (Decidable (Term.unsealedAt [] body = none))

end

end Zkc.Core
