module

public import Zkc.Core.Projection.Channels

@[expose] public section

/-!
The samples of a role's private coins, as a channel on the role.

A scheme that derives its samples asks the world for no private coin: a coin of the role that
nobody hears is answered by a function of its occurrence, and nothing is asked below. The
channel has no state, so a retry above it or below it changes nothing of it; it sees the
frame of an attempt on a coin's occurrence only below the retry, which is where a scheme puts
it (`Lines.proves`). What the function is, for a declaration, is `Lines.Derived.sample`: the
coin's plan read from the units of the declared definition, which is applied once and gives
the units of the coin's reach at the role's inputs, the session, the bytes of the coin's place
(`encodePlace`) and the number of its attempt.

On the protocol the samples are answers of the world: a run of the role under this channel
against a source is a run of the role against the source with the samples laid over it. No
statement here says so.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- What samples a private coin, at a model: its value at an occurrence, for a law and a type,
or a stop. -/
abbrev Samples : Type := Occurrence → V.LawKey → (τ : V.Ty) → Except Stop (M.Val τ)

variable {M}

/-- **The sampler**: a coin of the role that nobody hears is the sample at its occurrence, and
nothing is asked below. Every other effect is asked below as it is. -/
def Samples.onRole (sample : Samples M) : Channel (RSig M) (RSig M) Stop Unit where
  clause
    | .own (.coin law) [] at_ _ _ τ, u =>
        match sample at_ law τ with
        | .ok v => .done (v, u)
        | .error why => .halt why
    | .own (.coin law) (hearer :: hearers) at_ ins payload τ, u =>
        .call (.own (.coin law) (hearer :: hearers) at_ ins payload τ) fun v => .done (v, u)
    | .own (.request service) hearers at_ ins payload τ, u =>
        .call (.own (.request service) hearers at_ ins payload τ) fun v => .done (v, u)
    | .give kind getters at_ τ x, u => .call (.give kind getters at_ τ x) fun r => .done (r, u)
    | .get kind giver at_ τ, u => .call (.get kind giver at_ τ) fun x => .done (x, u)
    | .hear kind owner at_ τ, u => .call (.hear kind owner at_ τ) fun v => .done (v, u)
    | .begin at_, u => .call (.begin at_) fun n => .done (n, u)
    | .settle at_, u => .call (.settle at_) fun r => .done (r, u)

/-- The sampler asks the marks of an attempt below as they are. -/
theorem Samples.onRole_marks (sample : Samples M) : (Samples.onRole sample).PassesMarks :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end

end Zkc.Core
