module

public import Zkc.Core.Program.Dialects

@[expose] public section

/-!
A value of a linear type is used at all of its holders.

A value that several roles hold is one value with a copy at each of them. The count of uses
(`Term.UsedOnce`) is by name: it says that one instruction uses the value, and not at which of
its holders. An instruction that used it at some of them only would leave the others with a copy
that nothing uses, and the role that acted could not know that the others still had theirs. So
each holder of an operand of linear type either acts in the instruction that uses it or holds
what the instruction gives in its place:

- a computation by `R`, a narrowing to `R` and a case analysis by `R` use it at `R`;
- what the world gives to an owner uses its operand at the owner;
- an application uses it at the holders of the callee's port, which the callee's body then
  answers for;
- a flow gives a value that every holder of its operand still holds.

With the typing of these instructions, which asks that those who act hold the operand, the
holders of a linear operand are exactly those who use it.

It is defined by its decision, as the count of uses is: the first place where a holder is left
out, with the located type of the value.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- Whether each of the first roles is one of the second. -/
def Holders.allAmong (held among : List Role) : Bool :=
  held.all fun r => among.any (Nat.beq r)

/-- The first of the located types that is linear and has a holder outside `users`. -/
def heldBeyond (users : List Role) : List (LTy V) → Option (LTy V)
  | [] => none
  | a :: rest =>
      cond (Ty.isLinear V a.ty && !Holders.allAmong a.holders users) (some a)
        (heldBeyond users rest)

/-- The first operand that is linear and has a holder that does not hold its port. -/
def heldBeyondPorts : List (LTy V) → List (LTy V) → Option (LTy V)
  | a :: operands, b :: ports =>
      cond (Ty.isLinear V a.ty && !Holders.allAmong a.holders b.holders) (some a)
        (heldBeyondPorts operands ports)
  | _, _ => none

variable {hs : Headers V}

/-- The first operand of linear type that the operation uses at some of its holders only. -/
def ProtocolOp.usedApart {ins outs : List (LTy V)} : ProtocolOp V hs ins outs → Option (LTy V)
  | .compute R _ operands _ _ _ => heldBeyond R operands
  | .flow .. => none
  | .given _ owner _ operands _ _ _ _ => heldBeyond [owner] operands
  | .narrow (τ := τ) (H := H) R _ => heldBeyond R [⟨τ, H⟩]
  | .apply (hdr := hdr) _ roles _ _ operands _ =>
      heldBeyondPorts operands (hdr.ins.map (LTy.map (RoleMap.ofRoles roles).to))

mutual
  /-- The first instruction of a region that uses a value of a linear type at some of its holders
  only, with the blocks around it and the located type of the value. -/
  def Term.usedApart (blocks : List (Key × Nat)) : {Γ : Ctx (LTy V)} → {outs : List (LTy V)} →
      Term (protocolDialect V hs) Γ outs → Option (List (Key × Nat) × Key × LTy V)
    | _, _, .ret _ => none
    | _, _, .op key o _ _ rest =>
        match o.usedApart with
        | some found => some (blocks, key, found)
        | none => Term.usedApart blocks rest
    | _, _, .guard _ _ _ _ _ rest => Term.usedApart blocks rest
    | _, _, .choose _ _ _ _ _ onTrue onFalse _ rest =>
        match Term.usedApart blocks onTrue with
        | some found => some found
        | none =>
            match Term.usedApart blocks onFalse with
            | some found => some found
            | none => Term.usedApart blocks rest
    | _, _, .cases (t := t) key ps _ _ _ arms _ rest =>
        match heldBeyond ps [t] with
        | some found => some (blocks, key, found)
        | none =>
            match Arms.usedApart blocks arms with
            | some found => some found
            | none => Term.usedApart blocks rest
    | _, _, .loop _ _ _ _ _ _ body _ rest =>
        match Term.usedApart blocks body with
        | some found => some found
        | none => Term.usedApart blocks rest
    | _, _, .block key number body _ rest =>
        match Term.usedApart (blocks ++ [(key, number)]) body with
        | some found => some found
        | none => Term.usedApart blocks rest
    | _, _, .attempt _ _ _ _ body _ rest =>
        match Term.usedApart blocks body with
        | some found => some found
        | none => Term.usedApart blocks rest
  /-- The same, for the arms of a case analysis. -/
  def Arms.usedApart (blocks : List (Key × Nat)) : {Γ : Ctx (LTy V)} →
      {mid payloads : List (LTy V)} → Arms (protocolDialect V hs) Γ mid payloads →
        Option (List (Key × Nat) × Key × LTy V)
    | _, _, _, .nil => none
    | _, _, _, .cons _ arm rest =>
        match Term.usedApart blocks arm with
        | some found => some found
        | none => Arms.usedApart blocks rest
end

/-- Every value of a linear type is used at all of its holders, in every instruction of the
body. -/
def Term.UsedJointly {Γ : Ctx (LTy V)} {outs : List (LTy V)}
    (body : Term (protocolDialect V hs) Γ outs) : Prop :=
  Term.usedApart [] body = none

instance Term.decideUsedJointly {Γ : Ctx (LTy V)} {outs : List (LTy V)}
    (body : Term (protocolDialect V hs) Γ outs) : Decidable body.UsedJointly :=
  inferInstanceAs (Decidable (Term.usedApart [] body = none))

end

end Zkc.Core
