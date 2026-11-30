module

public import Zkc.Core.Process.Channel
public import Zkc.Core.Meaning.Events

@[expose] public section

/-!
The transport of a scheme's proof, as a channel on each of the two roles.

The prover's channel writes: a message to the verifier is written into the proof and is not
sent, and a coin that the transcript tells is written where the layout carries its site. The
verifier's channel reads: a message from the prover is read from the proof, and a carried coin
is read and compared with the one that the verifier's own transcript tells. Both read a told
coin as told by its occurrence, under the key of the line that tells it
(`Occurrence.addedBy`); a told coin goes no further than the transport.

The transport changes no event of the protocol, and the verifier's cells are no function of
the protocol's state, so it is no pair of channels with a law at one effect: what it keeps is
stated about runs.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- What a transport does, at a model: the sites of the coins that the proof carries; how a
value is written after what is written (`W`); how a value is read from what is left (`R`); and
how a carried value is compared with a derived one. Each may stop. -/
structure Transport (W R : Type) where
  carries : Site → Bool
  write : W → (τ : V.Ty) → M.Val τ → Except Stop W
  read : R → (τ : V.Ty) → Except Stop (M.Val τ × R)
  equal : (τ : V.Ty) → M.Val τ → M.Val τ → Except Stop Bool

variable {M} {W R : Type}

/-- **The prover's transport**: a message to the verifier is written and not sent; a coin that
the line `teller` tells is written where the proof carries its site, and goes no further. -/
def Transport.writer (p : Transport M W R) (verifier : Role) (teller : Key) :
    Channel (RSig M) (RSig M) Stop W where
  clause
    | .give kind getters at_ τ x, w =>
        if verifier ∈ getters ∨ (at_.addedBy teller = true ∧ p.carries at_.site = true) then
          match p.write w τ x with
          | .ok next => .done ((), next)
          | .error why => .halt why
        else if at_.addedBy teller = true then .done ((), w)
        else .call (.give kind getters at_ τ x) fun u => .done (u, w)
    | .get kind giver at_ τ, w => .call (.get kind giver at_ τ) fun x => .done (x, w)
    | .own kind hearers at_ ins payload τ, w =>
        .call (.own kind hearers at_ ins payload τ) fun v => .done (v, w)
    | .hear kind owner at_ τ, w => .call (.hear kind owner at_ τ) fun v => .done (v, w)
    | .begin at_, w => .call (.begin at_) fun n => .done (n, w)
    | .settle at_, w => .call (.settle at_) fun u => .done (u, w)

/-- **The verifier's transport**: a message from the prover is read from the proof; a coin that
the line `teller` tells is, where the proof carries its site, compared with the one read, and a
difference is a rejection at the coin's occurrence under the transport's own key. -/
def Transport.reader (p : Transport M W R) (prover : Role) (teller own : Key) :
    Channel (RSig M) (RSig M) Stop R where
  clause
    | .get kind giver at_ τ, r =>
        if giver = prover then
          match p.read r τ with
          | .ok out => .done out
          | .error why => .halt why
        else .call (.get kind giver at_ τ) fun x => .done (x, r)
    | .give kind getters at_ τ x, r =>
        if at_.addedBy teller = true then
          if p.carries at_.site = true then
            match p.read r τ with
            | .error why => .halt why
            | .ok out =>
                match p.equal τ x out.1 with
                | .error why => .halt why
                | .ok true => .done ((), out.2)
                | .ok false => .halt (.declared .reject (at_.under (.line own)))
          else .done ((), r)
        else .call (.give kind getters at_ τ x) fun u => .done (u, r)
    | .own kind hearers at_ ins payload τ, r =>
        .call (.own kind hearers at_ ins payload τ) fun v => .done (v, r)
    | .hear kind owner at_ τ, r => .call (.hear kind owner at_ τ) fun v => .done (v, r)
    | .begin at_, r => .call (.begin at_) fun n => .done (n, r)
    | .settle at_, r => .call (.settle at_) fun u => .done (u, r)

end

end Zkc.Core
