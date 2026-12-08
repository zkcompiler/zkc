module

public import Zkc.Core.Service.Ideal
public import Zkc.Core.Meaning.SealedValues

@[expose] public section

/-!
A process that holds no sealed value but those that it was given or got checks known tokens.

`CommitmentTables.Tokens.ChecksKnown` asks that every check of a reader is on a token that the
reader was given or got. It is what a sealed type gives: a program makes no value of one, so a
sealed value that a role holds came in an input or in a message.

Stated here for any process, with no program in sight. A sealed value is among a set of tokens
(`Tokens.Among`) where its token is one of the set, if its type has a configuration. The
commitment's openings are on tokens that their payloads hold (`Tokens.OpensHeld`): whatever
set every sealed value of a check's payload is among, the opening's token is in it. Then a
process is `ChecksKnown` from a list of tokens (`Tokens.checksKnown_of_each`) where, for every
set that has the list's tokens, against replies whose sealed values are among the set:

- every value that it sends in a request has only sealed values among the set;
- a message that it gets has a type that holds no sealed type or is one, and a coin has a type
  that holds none (`ROp.Kept` at `sealedFlow` and `sealedGiven`);
- no request brings a sealed value to it (`ROp.NoSealedReply`).

The set is any: at a check it is the list, and after an effect it is whatever has the list and
the token that the reply brought.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V} {Ins InsW A : Type}

/-- No request brings a sealed value to the role: the result of a request that it owns or
hears has a type that holds no sealed type. -/
def ROp.NoSealedReply : ROp M → Prop
  | .own (.request _) _ _ _ _ τ => τ.holdsSealed = false
  | .hear (.request _) _ _ τ => τ.holdsSealed = false
  | _ => True

namespace CommitmentTables.Tokens

variable {S : CommitmentTables M} (I : S.Tokens Ins InsW)

/-- **A sealed value is among a set of tokens**: where its type has a configuration, its
token is one of the set. -/
def Among (K : S.Cfg × S.Digest → Prop) (name : Key) (representation : V.Ty)
    (x : M.Val representation) : Prop :=
  ∀ cfg, I.config (.sealed name representation) = some cfg →
    K (cfg, I.digest (.sealed name representation) x)

/-- **The openings are on tokens that their payloads hold**: whatever set every sealed value
of a check's payload is among, the opening's token is in it. -/
def OpensHeld : Prop :=
  ∀ (service : Key) (ins : List V.Ty) (payload : HList M.Val ins) (opening : S.Opening),
    S.opened service ins payload = some opening →
    ∀ K : S.Cfg × S.Digest → Prop, payload.All (M.EverySealed (I.Among K)) → K (S.names opening)

/-- A reply at a type that holds no sealed type, or is one whose token is in the set, has
only sealed values among the set. -/
theorem among_of_whole (K : S.Cfg × S.Digest → Prop) (τ : V.Ty) (x : M.Val τ)
    (whole : sealedFlow τ)
    (got : ∀ cfg, I.config τ = some cfg → K (cfg, I.digest τ x)) :
    M.EverySealed (I.Among K) τ x := by
  cases τ with
  | «sealed» name representation => exact got
  | _ => exact Ty.everySealed_of_plain _ x (by simpa [sealedFlow, Ty.sealedWhole] using whole)

/-- **A process that holds no sealed value but those that it was given or got checks known
tokens.** -/
theorem checksKnown_of_each (opens : I.OpensHeld) :
    ∀ (p : Program M A) (known : List (S.Cfg × S.Digest)),
      (∀ K : S.Cfg × S.Digest → Prop, (∀ token ∈ known, K token) →
        p.Each (ROp.Answered M (M.EverySealed (I.Among K)))
          (fun op => ROp.Kept M (M.EverySealed (I.Among K)) sealedFlow sealedGiven op ∧
            ROp.NoSealedReply op)
          (fun _ => True) (fun _ => True)) →
      I.ChecksKnown known p
  | .done a, known, _ => .done known a
  | .halt why, known, _ => .halt known why
  | .call op k, known, each =>
      .call known op k
        (fun opening isCheck => by
          have here := (each (· ∈ known) (fun _ found => found)).1.1
          cases op with
          | own kind hearers at_ ins payload τ =>
              cases kind with
              | coin law => cases isCheck
              | request service => exact opens service ins payload opening isCheck _ here.2
          | _ => cases isCheck)
        (fun reply =>
          checksKnown_of_each opens (k reply) (known ++ I.gotToken op reply) fun K has => by
            have here := each K fun token found => has token (List.mem_append_left _ found)
            refine here.2 reply ?_
            cases op with
            | get kind giver at_ τ =>
                refine I.among_of_whole K τ reply here.1.1 fun cfg found => ?_
                refine has _ (List.mem_append_right _ ?_)
                simp [gotToken, found]
            | own kind hearers at_ ins payload τ =>
                cases kind with
                | coin law => exact Ty.everySealed_of_plain _ reply here.1.1.1
                | request service => exact Ty.everySealed_of_plain _ reply here.1.2
            | hear kind owner at_ τ =>
                cases kind with
                | coin law => exact Ty.everySealed_of_plain _ reply here.1.1
                | request service => exact Ty.everySealed_of_plain _ reply here.1.2
            | give kind getters at_ τ x => trivial
            | «begin» w => trivial
            | settle w => trivial)

end CommitmentTables.Tokens

end

end Zkc.Core
