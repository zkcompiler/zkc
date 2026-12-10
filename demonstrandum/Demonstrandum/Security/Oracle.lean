module

public import Demonstrandum.Security.Spec.Oracle

/-!
# The salt of a payload

A lemma about a protocol with oracle messages is stated at payloads, with no salt. A game
hears a payload beside a salt, which the decision does not read. The round-by-round record
of the lemma is one at every salt: its predicate, its backward maps and its error read a
path with the salts left out.

SKELETON: the statement is real; the record is a hole.
-/

namespace Demonstrandum

open OracleSpec OracleComp

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply Payload : Label → Type}
  {Claim View Output Witness OutputWitness Candidate : Type}
  [DecidableEq Label] [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]

@[expose] public section

set_option warn.sorry false in
/-- A round-by-round record of the ideal interaction with no salt is one at every salt, with
the backward maps and the error at the path without its salts.

HOLE(security.salt): the body. -/
@[no_expose] def RoundByRound.salted
    {names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output}
    {read : (label : Label) → Payload label → Position label → Reply label}
    {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
    {back : Backward (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin Claim Output
      Witness OutputWitness Candidate}
    {error : Claim → Path (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin →
      ENNReal}
    (sound : RoundByRound (names.ideal (fun _ => Unit) read) relationIn relationOut back error)
    (Salt : Label → Type) :
    RoundByRound (names.ideal Salt read) relationIn relationOut (back.comap Heard.unsalted)
      fun claim path => error claim (path.map (Step.map Heard.unsalted)) :=
  sorry

end

end Demonstrandum
