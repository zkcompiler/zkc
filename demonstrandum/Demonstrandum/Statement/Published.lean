module

public import Quod.Codec.Instance
public import Demonstrandum.Statement.Catalogue.Verifier
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Rule.Answer

/-!
# What is published of a scheme

What is published is an ordinary theorem: `Sound` or `Complete` at literals. It names a verifier by
the digest of its instance (`Quod.Datum.Instance.digest`), which is what a user of the verifier
holds, and it says in terms of Lean the type of a claim, the type of a witness, what the primitive
types that these name stand for, the relation between the two and the bound. No scheme, description
or generator is in it.

**What is asked of the instance** (`Instance.RunsAt`), so that the game is about what runs:

- its language is the one that has a meaning here; its deployment is closed at the catalogue, so
  each pin is that of a unit of the catalogue, and each use stands where its unit has its part; the
  functions that its deployment names answer every operation that its units declare
  (`HashRule.answerAll`), so each is known and gives as many bytes as a reply has; and its
  deployment carries its verifier (`Catalogue.carries`), which it makes of the programs in it at its
  purpose, in its format and with the checks of its commitments (`Instance.wellFormed`). A
  deployment over a transcript or a channel is refused: the verifiers there drop the tag of a run,
  so a proof is bound to nothing that the tag says;
- the catalogue gives the deployment a model (`meant`). This does not follow from the closing, nor
  the closing from it: two services that answer one operation close and make no model, and a model
  does not say in which part of the deployment a use stands. So a statement asks for both;
- the verifier is a program of that model that runs alone (`Model.IsProgram`), which takes a tag, a
  claim and the bytes of a proof and gives the empty tuple. The game counts every value as an
  acceptance, so a verifier that gives a Boolean would be complete where the Boolean is false;
- every run of the verifier ends with an acceptance or a rejection (`Model.total`). The game of
  soundness counts a run that stops, or that asks what nothing answers, for no one, so a verifier
  that stops before it looks at a proof would be sound with no error.

A stop, a fault or a wrong value of a prover is a failure of completeness, so of a prover it is
asked only that it is a program of the model that runs alone, from a tag, a claim and a witness to
bytes. A model also answers code that says something in public or draws a coin there, as a role of
an interaction does. Whoever runs a prover has no interaction to run it in, so code that may ask any
of that is no such program (`Resolved.alone`).

**The relation** is a proposition of Lean about a claim and a witness. A game reads a relation in
code, so the statement asks that some code computes the relation (`Computes`), and that the
primitive types that the claim and the witness name are to the model what the statement says that
they are. It does not matter which code: any two that compute one relation give one game
(`Computes.sound_eq`, in `Demonstrandum.Statement.Published.Laws`). Of a primitive type that
neither names a statement says nothing: for one relation of the values of the two it holds whatever
it gives such a type (`Instance.Sound.at_types`). A relation that speaks of such a type by itself
speaks of what the statement gives it, and not of the model's.

**What makes a statement empty** is refused. Soundness asks for a claim with no witness, and
completeness for a claim with one. Each asks that the bound is below one for a player that asks
nothing. So no verifier that accepts something of every claim is sound, at any relation and any
bound (`Instance.not_sound_of_accepts`).

**What is not said.** A statement at a digest is about some instance that has it. The digest stands
for the instance in hand as far as SHA-256 has no collision: the statement is of that instance, or
two of the sequences of bytes that are hashed have one hash (`Sound.holds_or_collides`), and that
nobody finds two is an assumption. The hash of a line and that of each commitment are random
functions in the game, independent of each other. That the functions named in the deployment serve
as such is an assumption of whoever runs the verifier. A deployment may name one function for
several hashes. These ask it at inputs of which none begins another (`HashRule.eq_of_prefix`), and
that it then serves as several is a part of the assumption. A player is bounded by its queries of
each class, and nothing is said of its time, nor of the time of the verifier and the prover. The tag
is the player's choice. What a proof reveals of its witness is not said, so not that a commitment
hides what it is to. Knowledge, unforgeability and an instance with a setup have no published form
here.

**How a statement is read.** A verifier that accepts nothing is sound, so soundness is read beside
completeness at the same digest. The bound is asked to be below one for a player that asks nothing,
and for no other: it may reach one at the first query, so it is read at the budget that a reader
cares for. The digest binds more than a statement shows: the naturals of a run, the purpose, what
commits to each kind of message and at which settings, and the names of the functions that run.
Whoever holds the instance reads them there. The catalogue is a part of the statement, as far as the
deployment names its units: what is said of an instance holds at every catalogue that has the same
units under these names (`Instance.Sound.at_units`), so it may be read at these units alone. Of a
primitive type the statement shows the type of Lean alone: which bytes are which value, and which
value a uniform rank gives a coin, the catalogue says (`Demonstrandum.SuppliedType`), and the laws
of a supplied type hold at any such reading. No theorem says that the digest of a meaning in a
unit's record is that of the meaning that the catalogue gives. So a statement is read at the
library's catalogue, of which an audit says it (`#meanings_recorded`).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {v : Vocabulary}

/-! ## The programs of an instance -/

/-- Whether code runs alone: none of the operations that it may ask is of an interaction, so it says
nothing to another role and hears nothing of one. It may ask services, and draw values of its
own. -/
def _root_.Quod.Datum.Resolved.alone (code : Resolved) : Bool :=
  code.signature.interface.keys.all (!Core.isInteraction ·)

/-- **A program of a model** that runs alone, at naturals: checked code that takes that many
naturals, of which the model answers every operation that it may ask, none of them of an
interaction, and which there takes values of the types `takes` and gives one of the type
`gives`. -/
def Model.IsProgram (model : Model v) (code : Resolved) (naturals : List Nat)
    (takes : List GroundTy) (gives : GroundTy) : Prop :=
  model.runsCode false naturals code = true ∧ code.alone = true ∧
    parametersAt code naturals = takes ∧ code.signature.result.eval naturals [] [] = gives

/-- The uses of a deployment, each with what the unit that the catalogue places there declares. -/
def Catalogue.owned (catalogue : Catalogue) (deployment : ClosedDeployment) :
    List (UnitUse × Vocabulary) :=
  deployment.choices.all.filterMap fun use =>
    (catalogue.place deployment.capacity use).map (use, ·.declarations.owned)

/-- Whether an instance is one that a statement can be about, at a catalogue: its language is the
one that has a meaning here, its deployment is closed, the functions that its deployment names
answer every operation that its units declare, and its deployment carries its verifier. -/
def _root_.Quod.Datum.Instance.wellFormed (catalogue : Catalogue) (deployed : Instance) : Bool :=
  deployed.language == languageVersion && deployed.deployment.closed catalogue.records &&
    HashRule.answerAll (catalogue.owned deployed.deployment) &&
    catalogue.carries deployed.deployment.choices deployed.deployment.capacity deployed.verifier

/-- **What is asked of an instance**, at the type of a claim and at the assembly that the catalogue
gives its deployment. -/
structure _root_.Quod.Datum.Instance.RunsAt (catalogue : Catalogue) (deployed : Instance)
    (claim : GroundTy) (a : Assembly v) : Prop where
  /-- The language has a meaning here, the deployment is closed, the functions that it names answer
  all that its units declare, and it carries the verifier. -/
  formed : deployed.wellFormed catalogue = true
  /-- The assembly is what the catalogue means by the deployment. -/
  meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity = some ⟨v, a⟩
  /-- The verifier takes a tag, a claim and the bytes of a proof, and its one value is an
  acceptance. -/
  verifies : a.model.IsProgram deployed.verifier deployed.naturals [.bytes, claim, .bytes]
    (.tuple [])
  /-- Every run of the verifier ends with an acceptance or a rejection. -/
  total : a.model.total deployed.verifier deployed.naturals claim .bytes

/-! ## The relation and the bound -/

/-- A relation as a reader reads it: a proposition about a claim and a witness of the types that a
statement names, where each primitive type is the type of Lean that `types` gives its key. -/
abbrev Relates (types : Carriers) (claim witness : GroundTy) :=
  El types claim → El types witness → Prop

mutual

/-- Two readings of the primitive types agree on a ground type: each one that it names stands for
the same type of Lean in both. A handle names the types that it is of, though its values have none
of them, as a written type does (`Quod.Datum.Ty.mentions`). Of the messages of its kind nothing is
asked, since a value of it is a name, which no relation opens. A sequence with no item names no
type. -/
def AgreeOn (types others : Carriers) : GroundTy → Prop
  | .primitive key => types key = others key
  | .sequence length item => ∀ position : Fin length, AgreeOn types others (item position)
  | .tuple items => AgreeOnAll types others items
  | .variant cases => AgreeOnAll types others cases
  | .handle _ _ held => AgreeOnAll types others held
  | .bool | .nat | .bounded _ | .bytes => True
termination_by structural type => type

/-- Two readings of the primitive types agree on each ground type of a list. -/
def AgreeOnAll (types others : Carriers) : List GroundTy → Prop
  | [] => True
  | type :: rest => AgreeOn types others type ∧ AgreeOnAll types others rest
termination_by structural types => types

end

mutual

/-- Where two readings agree on a ground type, its values are the same in both. -/
theorem AgreeOn.el_eq {types others : Carriers} :
    ∀ {type : GroundTy}, AgreeOn types others type → El types type = El others type
  | .bool, _ | .nat, _ | .bounded _, _ | .bytes, _ | .handle .., _ => rfl
  | .primitive _, same => same
  | .sequence _ _, same => pi_congr fun position => (same position).el_eq
  | .tuple _, same => AgreeOnAll.elAll_eq same
  | .variant _, same => AgreeOnAll.elAny_eq same
termination_by structural type => type

/-- The same of the values of a tuple. -/
theorem AgreeOnAll.elAll_eq {types others : Carriers} : ∀ {items : List GroundTy},
    AgreeOnAll types others items → ElAll types items = ElAll others items
  | [], _ => rfl
  | _ :: _, same => congrArg₂ Prod same.1.el_eq same.2.elAll_eq
termination_by structural items => items

/-- The same of the values of a variant. -/
theorem AgreeOnAll.elAny_eq {types others : Carriers} : ∀ {cases : List GroundTy},
    AgreeOnAll types others cases → ElAny types cases = ElAny others cases
  | [], _ => rfl
  | _ :: _, same => congrArg₂ Sum same.1.el_eq same.2.elAny_eq
termination_by structural cases => cases

end

/-- Code computes a relation: each primitive type that the claim or the witness names is to the
model what it is to the relation, and at the naturals the code gives the value true of a claim and
a witness, with no operation, exactly where the two are related. -/
def Computes (I : Interpretation v) (code : Resolved) (naturals : List Nat) {types : Carriers}
    {claim witness : GroundTy} (relation : Relates types claim witness) : Prop :=
  ∃ (stating : AgreeOn types I.carrier claim) (knowing : AgreeOn types I.carrier witness),
    ∀ stated known, inRelation I code naturals claim witness
      (cast stating.el_eq stated) (cast knowing.el_eq known) ↔ relation stated known

/-- Every player of a game within a budget has at most the advantage that a bound gives there. -/
def Game.boundedBy (game : Game) (bound : Budget → ENNReal) : Prop :=
  ∀ (budget : Budget) (player : game.Player),
    game.within budget player → game.advantage player ≤ bound budget

/-! ## The statements at an instance -/

/-- **Soundness of an instance.** A player asks the model's services, within a budget for each class
of queries, and gives a tag, a claim and the bytes of a proof. The chance that the verifier accepts
them and no witness is related to the claim is at most the bound at that budget. -/
structure _root_.Quod.Datum.Instance.Sound (catalogue : Catalogue) (deployed : Instance)
    (types : Carriers) (claim witness : GroundTy) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) : Prop where
  /-- Some claim has no witness. -/
  unrelated : ∃ stated, ∀ known, ¬ relation stated known
  /-- The bound is below one for a player that asks nothing. -/
  below : bound (fun _ => 0) < 1
  /-- The instance runs at a model, where the bound holds of every player. -/
  bounded : ∃ (v : Vocabulary) (a : Assembly v), deployed.RunsAt catalogue claim a ∧
    ∃ code, Computes a.model.interpretation code deployed.naturals relation ∧
      (a.model.sound deployed.verifier code deployed.naturals claim .bytes witness).boundedBy bound

/-- **Completeness of an instance and a prover.** A player asks the model's services, within a
budget for each class of queries, and gives a tag, a claim and a witness. The chance that the two
are related and the verifier does not accept the proof that the prover gives of them is at most the
bound at that budget. -/
structure _root_.Quod.Datum.Instance.Complete (catalogue : Catalogue) (deployed : Instance)
    (prover : Resolved) (types : Carriers) (claim witness : GroundTy)
    (relation : Relates types claim witness) (bound : Budget → ENNReal) : Prop where
  /-- Some claim has a witness. -/
  related : ∃ stated known, relation stated known
  /-- The bound is below one for a player that asks nothing. -/
  below : bound (fun _ => 0) < 1
  /-- The instance runs at a model, and the prover is a program of it, which takes a tag, a claim
  and a witness and gives the bytes of a proof. There the bound holds of every player. -/
  bounded : ∃ (v : Vocabulary) (a : Assembly v), deployed.RunsAt catalogue claim a ∧
    a.model.IsProgram prover deployed.naturals [.bytes, claim, witness] .bytes ∧
    ∃ code, Computes a.model.interpretation code deployed.naturals relation ∧
      (a.model.complete deployed.verifier prover code deployed.naturals claim .bytes
        witness).boundedBy bound

/-! ## The statements at a digest -/

/-- **Soundness, as it is published**: some instance with this digest is sound, where each primitive
type that the claim or the witness names is the one of `types`. -/
def Sound (catalogue : Catalogue) (digest : DigestNumber) (types : Carriers)
    (claim witness : GroundTy) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) : Prop :=
  ∃ deployed : Instance, deployed.digest = digest ∧
    deployed.Sound catalogue types claim witness relation bound

/-- **Completeness, as it is published**: some instance with the first digest is complete with some
prover with the second, where each primitive type that the claim or the witness names is the one of
`types`. -/
def Complete (catalogue : Catalogue) (digest prover : DigestNumber) (types : Carriers)
    (claim witness : GroundTy) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) : Prop :=
  ∃ (deployed : Instance) (code : Resolved), deployed.digest = digest ∧ code.digestNumber = prover ∧
    deployed.Complete catalogue code types claim witness relation bound

end

end Demonstrandum
