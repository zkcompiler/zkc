module

public import QuodLibraryTests.Transport.Opening.Bounds
public import Demonstrandum.Theory.Compose.Decided
public import QuodLibrary.Commitment.Reader
public import QuodLibraryTests.Clear.At
public import QuodLibrary.Transport.Line
public import DemonstrandumTests.Support.KernelRfl

/-! The interaction at names of the stage at tagged claims, and its routes from bytes on the line. A
tagged claim is the bytes of a tag beside a claim (`Tagged`), `tagged` is `names` at the claim, and
the line `written` writes a tagged claim and the chunks heard one to one. At any rules, the ideal
interaction of `tagged` that says only whether it accepts has a round-by-round record with no error
(`sound`), and its hearing has at most one block (`idealBlocks`). At the tree and at the payload in
the clear, the compiled hearing heard through the reader of a place (`taggedWire`) reads it by
position (`reading`); the game over the line (`start`) has a route to the ideal game (`ideal`) and
the provider's game (`transfer`), the ideal game has a route with no target (`idealEvidence`), and
so the game over the line has a route with no target (`Tree.closed`, `Clear.closed`). -/

@[expose] public section

/-! ## The typed stage and its two transfer routes on framed bytes -/

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

/-- A tagged claim: the bytes of a tag and a claim of the stage. -/
abbrev Tagged := List UInt8 × El J.carrier claim

/-- The interaction at names of the stage at tagged claims: `names` at the claim of each. -/
noncomputable def tagged : NamedInteraction (List UInt8) OracleLabel (CoinTypeOf (jointAt 3))
    (CoinOf J) (QueryPosition J) (AnswerOf J) Tagged (Val J.carrier) (Val J.carrier) where
  hearing x := names.hearing x.2
  decision x := names.decision x.2

/-- The line of a tagged claim and the chunks heard, at the root of `Run`, the profile 0 and no
naturals, written one to one. -/
noncomputable def written : Line Tagged (List UInt8) ByteArray :=
  Line.ofInjective (taggedLine J Run.root 0 [] claim)
    (taggedLine_injective J Run.root 0 [] claim fun _ _ _ =>
      Subsingleton.elim (α := Unit) _ _)

/-- Every tagged claim is valid. -/
abbrev ok (_ : Tagged) : Prop := True
/-- What is read of a tag, a claim of the stage and the bytes of a proof: the tag with the claim,
and the chunks of the proof where it is chunks end to end. -/
abbrev read := taggedRead J claim
/-- What the hearer hears at a place, at the claim of a tagged claim: `kindAt`. -/
abbrev atTag (x : Tagged) := kindAt x.2

section Ideal

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds}
  (P : Rules prim (ComOf J g) (SentOf J g) (QueryPosition J) (AnswerOf J) (EvidenceOf J g))

/-- The round-by-round record of the ideal interaction of `tagged` that says only whether it
accepts, at payloads with no salt and the read of the rules `P`, at the relation `ok`, with nothing
extracted and the error zero. -/
noncomputable def sound :
    RoundByRound (tagged.acceptance.ideal (fun _ => Unit) P.read)
      (fun x (_ : Unit) => ok x) (fun _ (_ : Unit) => True)
      (Backward.unit _ _ _ _) (fun _ _ => 0) := by
  let author : Export (tagged.acceptance.ideal (fun _ => Unit) P.read)
      (fun x (_ : Unit) => ok x) (fun _ (_ : Unit) => True) :=
    Export.ofAccepts (fun _ _ _ => ()) (fun _ _ _ _ _ _ _ _ => trivial)
  exact author.record

/-- At every tagged claim, the hearing of the ideal interaction of `tagged` at the commitments of
`g` and the read of `P` has at most one block. -/
theorem idealBlocks (x : Tagged) :
    ((tagged.ideal (ComOf J g) P.read).hearing x).blocksAtMost 1 := by
  apply (blocks_positioned (names.hearing x.2)
    ([] : Handles OracleLabel (Salted (ComOf J g) (SentOf J g)))).1
  rw [hearing]
  intro m
  unfold afterHandle
  cases acceptedHandle m with
  | none => trivial
  | some _ => intro; trivial

end Ideal

namespace Tree

/-- The format of an occurrence of the tree at the profile 0, by `Premises.Tree.exact`. -/
noncomputable abbrev format := occurrenceFormat J 0 g Premises.Tree.exact
/-- The hearing of the compiled interaction of `tagged` at `provider` and `format`. -/
noncomputable abbrev body := (provider.compile format tagged).hearing
/-- The hearing of chunks at a tagged claim: `body` heard through the reader of a place at the
kinds `atTag`, from no chunk. -/
noncomputable def taggedWire (x : Tagged) :=
  Hearing.through (stageReader J 0 g (atTag x)) [] (body x)
/-- `taggedWire` reads `body` by position, one to one. -/
noncomputable def reading : PositionalReading taggedWire body :=
  positional J 0 g canonical atTag body

/-- The game over the line `written`: the non-interactive game of `provider` at the hearing
`taggedWire`, the drawing of the line's slots, the world `world`, the empty start, the classes
`classes` and the validity `ok`. -/
noncomputable abbrev start := provider.overWire drawing world ∅ classes ok taggedWire written
/-- The ideal game of `tagged` at the commitments of the tree, the read of `provider`, the drawing
of the line's slots and the validity `ok`. -/
noncomputable abbrev ideal := tagged.idealGame Com provider.read drawing ok

/-- The route from `start` to `ideal` and the provider's game `game`, at the extraction `extract`,
the tariff `tariff`, one value heard, the count 2 and the work 6. -/
noncomputable def transfer : Route start [ideal, game] :=
  provider.transfer format tagged drawing world ∅ classes ok extract tariff
    1 2 6 taggedWire written reading extracts (fun x => heard x.2) (fun x => bounded x.2)

/-- The route from `ideal` with no target, from `sound` at one block on a path. -/
noncomputable def idealEvidence : Route ideal [] :=
  (sound provider).idealRoute Com drawing 1 (idealBlocks provider) 0 (fun _ _ => le_rfl)

/-- **The game over the line at the tree has a route with no target**: `transfer` joined with
`idealEvidence` and `certificate`. -/
noncomputable def closed : Route start [] := deploy transfer idealEvidence certificate

end Tree

namespace Clear

/-- The format of an occurrence of the payload in the clear at the profile 0, by
`Premises.Clear.exact`. -/
noncomputable abbrev format := occurrenceFormat J 0 g Premises.Clear.exact
/-- The hearing of the compiled interaction of `tagged` at `provider` and `format`. -/
noncomputable abbrev body := (provider.compile format tagged).hearing
/-- The hearing of chunks at a tagged claim: `body` heard through the reader of a place at the
kinds `atTag`, from no chunk. -/
noncomputable def taggedWire (x : Tagged) :=
  Hearing.through (stageReader J 0 g (atTag x)) [] (body x)
/-- `taggedWire` reads `body` by position, one to one. -/
noncomputable def reading : PositionalReading taggedWire body :=
  positional J 0 g canonical atTag body

/-- The game over the line `written`: the non-interactive game of `provider` at the hearing
`taggedWire`, the drawing of the line's slots, the world `world`, the empty start, the classes
`classes` and the validity `ok`. -/
noncomputable abbrev start := provider.overWire drawing world ∅ classes ok taggedWire written
/-- The ideal game of `tagged` at the commitments of the payload in the clear, the read of
`provider`, the drawing of the line's slots and the validity `ok`. -/
noncomputable abbrev ideal := tagged.idealGame Com provider.read drawing ok

/-- The route from `start` to `ideal` and the provider's game `game`, at the extraction of the
commitment as the committed payload, the tariff `tariff`, one value heard, the count 2 and the
work 2. -/
noncomputable def transfer : Route start [ideal, game] :=
  provider.transfer format tagged drawing world ∅ classes ok (fun l c _ => toSent l c) tariff
    1 2 2 taggedWire written reading extracts (fun x => heard x.2) (fun x => bounded x.2)

/-- The route from `ideal` with no target, from `sound` at one block on a path. -/
noncomputable def idealEvidence : Route ideal [] :=
  (sound provider).idealRoute Com drawing 1 (idealBlocks provider) 0 (fun _ _ => le_rfl)

/-- **The game over the line at the payload in the clear has a route with no target**: `transfer`
joined with `idealEvidence` and `certificate`. -/
noncomputable def closed : Route start [] := deploy transfer idealEvidence certificate

end Clear

end QuodLibraryTests.Commitment.Premises

end
