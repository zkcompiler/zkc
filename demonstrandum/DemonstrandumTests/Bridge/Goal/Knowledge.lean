module

import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.Goal.Knowledge
import Demonstrandum.Theory.Route.Carried
import Quod.Datum.Equality
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Support.Fixed
import DemonstrandumTests.Support.Generic

/-!
The game of knowledge over values of their types, at schemes of code written by hand, read by
the reader of the tests (`fixedReader`) in the registry of an assembly whose unit supplies it.

A scheme whose relation says true at a value outside the type of its witness, whose verifier
accepts every claim and whose extractor's code gives such a value: the code does not take the
port of an extractor, whose result is the witness type, so the template refuses it and no model
covers the goal. A scheme whose verifier accepts every claim, whose relation is the claim and
whose extractor gives the witness true: the goal is covered and its statement of knowledge at
error zero is refuted, since the claim false has no witness and the player that claims it wins
with certainty. The game at an extractor that gives
nothing, one that gives a value outside the witness type, and one that gives a witness of it:
the first two lose wherever the verifier accepts, a true claim too; at the third the referee
tests the relation at that witness. A scheme whose verifier accepts only a true claim and whose
extractor gives the witness: its statement of knowledge at error zero holds, and its statement
of soundness follows from it.
-/

namespace DemonstrandumTests.Bridge.Goal.Knowledge

open Demonstrandum Quod.Datum OracleSpec OracleComp

def vocabulary : Vocabulary := ⟨[], [], [], []⟩

/-- The library of the unit of the tests, which supplies the reader of the tests at a verifier
and a prover and declares nothing. -/
def libraryWith (verify prove : Resolved) : Library vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [fixedUnit _ verify prove]
  readers := ReadersAligned.empty rfl
  formats := DemonstrandumTests.unwritten _
  supplied := rfl

/-- The assembly whose unit supplies the reader of the tests at a verifier and a prover. -/
def installWith (verify prove : Resolved) : Assembly vocabulary :=
  ⟨libraryWith verify prove,
    ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?, vocabulary])⟩, []⟩

/-- The names of every assembly of the unit of the tests. -/
def request : ModelRequest := ⟨[fixedUnitName], [], []⟩

example (verify prove : Resolved) : (installWith verify prove).names = request := rfl

theorem distinct (verify prove : Resolved) : (installWith verify prove).names.units.Nodup :=
  List.nodup_singleton _

/-- Code of the vocabulary with no slot. -/
def code (args : List Ty) (result : Ty) (body : Body) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, args, result, ⟨[], []⟩⟩, body } 0 [] [] [] []

/-- The parameters of a verifier and of a straight-line extractor: a tag, a Boolean claim and
the empty tuple as the proof. -/
def given : List Ty := [.bytes, .bool, Core.unit]

def accept : Body := .mk [.compute Core.unit (.tuple [])] 0
def reject : Body := .mk [.exit .reject, .compute Core.unit (.tuple [])] 0

/-- A verifier that accepts every claim. -/
def acceptingAll : Resolved := code given Core.unit accept

/-- A verifier that accepts a true claim and rejects a false one by the exit. -/
def claimTrue : Resolved :=
  code given Core.unit (.mk [.branch Core.unit .boolean 1 [reject, accept]] 0)

/-- Code that gives the natural `value` on the extractor's parameters. -/
def natural (value : Nat) : Resolved :=
  code given .nat (.mk [.compute .nat (.natural (.literal value))] 0)

/-- The zero error. -/
def zero : Error := .ratio (.literal 0) (.literal 1)

/-- A goal of knowledge at a straight-line extractor around `extractor`, with no reduction and
the error zero. -/
def knowledgeGoal (extractor : Resolved) : Goal Resolved :=
  ⟨Property.knowledge, some ⟨GenericPart.straightLineKey, extractor, .natural (.literal 0),
    .natural (.literal 1)⟩, [], zero⟩

/-- A goal of soundness with no reduction and the error zero. -/
def soundnessGoal : Goal Resolved := ⟨Property.soundness, none, [], zero⟩

/-- A straight-line construction is within its counts at every budget. -/
theorem straight_within (extractor : Resolved) (budget : Budget) :
    ∀ algorithm ∈ (knowledgeGoal extractor).construction, algorithm.within [] budget := by
  intro algorithm member
  simp only [knowledgeGoal, Option.mem_def, Option.some.injEq] at member
  subst member
  exact ⟨.straightLine, Generic.genericParts_straightLine, ⟨0, rfl, le_rfl⟩, 1, rfl, le_rfl⟩

/-- A player that asks nothing and gives a tag, a claim and the empty proof. -/
noncomputable def claiming (stated : Bool) {Index : Type} {oracles : OracleSpec.{0, 0} Index}
    (carrier : Carriers) : Unit → OracleComp oracles (ElAll carrier [.bytes, .bool, .tuple []]) :=
  fun _ => pure (ByteArray.empty, stated, (), ())

/-- The model of the assemblies of the tests; it does not depend on the reader. -/
noncomputable abbrev model := (installWith acceptingAll acceptingAll).model

example (verify prove : Resolved) : (installWith verify prove).model = model := rfl

noncomputable abbrev I := model.interpretation

/-- The advantage, in the game of knowledge, of a player that asks nothing: the chance that the
referee says yes on what it gives, from the world's initial state. -/
theorem knows_claiming (verify relation : Resolved) (witness : GroundTy)
    (extract : (model.proverFace .bool (.tuple [])).Player →
      (model.extractorFace .bool (.tuple []) witness).Player) (stated : Bool) :
    (model.knows verify relation [] .bool (.tuple []) witness extract).advantage
        (claiming stated I.carrier) =
      Pr{let won ← (model.knowledgeReferee verify relation [] .bool (.tuple []) witness
        (extract (claiming stated I.carrier)) (ByteArray.empty, stated, (), ())).run'
          model.world.initial}[won = true] := by
  refine (Model.knows_advantage model extract (claiming stated I.carrier)).trans ?_
  refine (Game.search_advantage _ _ _ _ _ _).trans ?_
  erw [simulateQ_pure, StateT.run_pure, pure_bind]
  rfl

/-! ## An extractor that gives a value outside the witness type, refused -/

/-- A relation of a Boolean claim and a witness of the type with one value, zero: at zero it is
the claim, and at any other natural, which no witness of the type is, it says true. -/
def outsideTrue : Resolved :=
  code [.bool, .bounded (.literal 1)] .bool
    (.mk [.branch .bool .natural 0 [.mk [] 1, .mk [.compute .bool (.boolean true)] 0]] 0)

/-- The prover: the empty proof. -/
def emptyProof : Resolved := code [.bytes, .bool, .bounded (.literal 1)] Core.unit accept

/-- The scheme whose verifier accepts every claim, whose relation says true outside the witness
type, and whose goal of knowledge has an extractor whose code gives the natural one, outside
the witness type. -/
def outsideScheme : CheckedScheme :=
  fixedScheme vocabulary .bool outsideTrue [] [knowledgeGoal (natural 1)]

def outsideAt : Deployments := fixedDeployments acceptingAll emptyProof

example : (natural 1).checked vocabulary false = true := by decide +kernel
example : outsideScheme.admitted vocabulary outsideAt = true := by decide +kernel
example : outsideScheme.inputs vocabulary outsideAt = some ⟨.bool, .tuple [], .bounded 1⟩ := by
  decide +kernel
-- The code gives a natural, and the port of an extractor gives the witness type: the template
-- refuses the extractor, and no model covers the goal.
example : (knowledge (vocabulary := vocabulary)).prepare outsideAt outsideScheme
    (knowledgeGoal (natural 1)).construction = none := by decide +kernel
example : model.covers outsideAt outsideScheme ⟨0, by decide⟩ = false := by decide +kernel

-- The relation says true at the claim false and the natural one, which is no witness of the
-- type: tested at the raw value that the code gives, the claim false would have a witness. The
-- value does not read at the witness type.
example (stated : Bool) : relates I outsideTrue [] [.bool stated, .nat 1] := rfl
example : decode I.carrier (.bounded 1) (.nat 1) = none := rfl

/-- The claim false has no witness of the witness type. -/
theorem false_unrelated (witnessed : El I.carrier (.bounded 1)) :
    ¬ inRelation I outsideTrue [] .bool (.bounded 1) false witnessed := by
  obtain rfl : witnessed = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  intro related
  change (pure (.bool false) : Process I (Val I.carrier)) = pure (.bool true) at related
  cases related

/-- The verifier accepts every claim, from every state. -/
theorem accepts_all (tag : ByteArray) (stated : Bool) :
    model.runs acceptingAll [] [.bytes tag, .bool stated, .tuple []] = pure (.ok (.tuple [])) :=
  rfl

/-- The extractor that the straight-line part would build around code, at the witness type with
one value: the code called once and read at the witness type. -/
noncomputable def controlExtractor (code : Resolved) :
    (model.proverFace .bool (.tuple [])).Player →
      (model.extractorFace .bool (.tuple []) (.bounded 1)).Player :=
  fun _ => model.readExtractor .bool (.tuple []) (.bounded 1) fun values =>
    model.call code [] model.universalFace.oracles values

/-- The code gives the natural one, which does not read at the witness type, so the extractor
gives none. -/
theorem outside_none (player : (model.proverFace .bool (.tuple [])).Player) (tag : ByteArray)
    (stated : Bool) :
    controlExtractor (natural 1) player (tag, stated, (), ()) = pure none :=
  model.readExtractor_unread _ _ (.nat 1) rfl rfl

/-! ## A covered control that is false -/

/-- A relation of a Boolean claim and a Boolean witness: the claim. -/
def claimHolds : Resolved := code [.bool, .bool] .bool (.mk [] 1)

/-- The prover: the empty proof. -/
def proving : Resolved := code [.bytes, .bool, .bool] Core.unit accept

/-- Code on the extractor's parameters that gives the witness true. -/
def witnessing : Resolved := code given .bool (.mk [.compute .bool (.boolean true)] 0)

/-- The scheme whose verifier accepts every claim, whose relation is the claim and whose goal of
knowledge has an extractor that gives the witness true; and a goal of soundness. -/
def control : CheckedScheme :=
  fixedScheme vocabulary .bool claimHolds [] [knowledgeGoal witnessing, soundnessGoal]

def controlAt : Deployments := fixedDeployments acceptingAll proving

def knowing : Fin control.goals.length := ⟨0, by decide⟩
def sounding : Fin control.goals.length := ⟨1, by decide⟩

example : control.admitted vocabulary controlAt = true := by decide +kernel
example : model.covers controlAt control knowing = true := by decide +kernel
example : model.covers controlAt control sounding = true := by decide +kernel

theorem control_inputs : control.inputs vocabulary controlAt = some ⟨.bool, .tuple [], .bool⟩ :=
  by decide +kernel

theorem control_verifier : control.verifier vocabulary controlAt = some acceptingAll :=
  fixedScheme_verifier _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- The extractor that the straight-line part builds around the code that gives true: the code
called once and read at the Boolean witness type. -/
noncomputable def properExtractor : (model.proverFace .bool (.tuple [])).Player →
    (model.extractorFace .bool (.tuple []) .bool).Player :=
  fun _ => model.readExtractor .bool (.tuple []) .bool fun values =>
    model.call witnessing [] model.universalFace.oracles values

/-- The extractor gives the witness true on every claim. -/
theorem proper_extracts (player : (model.proverFace .bool (.tuple [])).Player) (tag : ByteArray)
    (stated : Bool) : properExtractor player (tag, stated, (), ()) = pure (some true) :=
  model.readExtractor_encode (witness := .bool) _ _ true rfl

/-- The template of knowledge at the control gives the game of knowledge over values of their
types, at the extractor around the code that gives true. -/
theorem control_game (budget : Budget) :
    knowledge.play controlAt model control control.goals[knowing].construction budget =
      some (model.knows acceptingAll claimHolds [] .bool (.tuple []) .bool properExtractor) := by
  rw [show control.goals[knowing].construction =
      some ⟨GenericPart.straightLineKey, witnessing, .natural (.literal 0), .natural (.literal 1)⟩
      from rfl,
    knowledge_of_generated model control control_verifier rfl control_inputs
      Generic.genericParts_straightLine rfl (by decide +kernel) budget,
    Generic.extractor_straightLine model]
  rfl

/-- No witness is in the relation with the claim false. -/
theorem claim_false_unrelated (witnessed : Bool) :
    ¬ inRelation I claimHolds [] .bool .bool false witnessed := by
  intro related
  change (pure (.bool false) : Process I (Val I.carrier)) = pure (.bool true) at related
  cases related

/-- The player that claims false wins the game of soundness with certainty: the verifier
accepts and no witness is in the relation with false. -/
theorem control_sound_one :
    (model.sound acceptingAll claimHolds [] .bool (.tuple []) .bool).advantage
      (claiming false I.carrier) = 1 := by
  refine (Game.search_advantage _ _ _ _ _ _).trans ?_
  erw [simulateQ_pure, StateT.run_pure, pure_bind, StateT.run'_eq, StateT.run_bind,
    accepts_all, StateT.run_pure, pure_bind, StateT.run_pure, map_pure]
  have unwitnessed : ∀ witnessed : El model.interpretation.carrier .bool,
      ¬ inRelation model.interpretation claimHolds [] .bool .bool false witnessed :=
    claim_false_unrelated
  simp [accepts, verdict, unwitnessed]

/-- **The control.** The player that asks nothing and claims false wins the game of knowledge
at the control's extractor with certainty: the witness true that the extractor gives is not in
the relation with the claim false. -/
theorem control_knows_one :
    (model.knows acceptingAll claimHolds [] .bool (.tuple []) .bool properExtractor).advantage
      (claiming false I.carrier) = 1 := by
  refine le_antisymm ?_ (control_sound_one.symm.le.trans (model.sound_le_knows _ _))
  rw [knows_claiming]
  exact prEvent_le_one (m := ProbComp) _

/-- **The statement of knowledge at error zero is refuted at the control**, a goal that the
model covers. -/
theorem control_unstated :
    ¬ (installWith acceptingAll proving).statement request control knowing := by
  rw [Assembly.statement_iff (a := installWith _ _) (distinct _ _)]
  rintro ⟨-, -, -, -, maker, known, claimed⟩
  obtain rfl : maker = knowledge := Option.some.inj (known.symm.trans property_knowledge)
  obtain ⟨game, plays, -, bounded⟩ := claimed (fun _ => 0)
  obtain rfl := Option.some.inj ((control_game _).symm.trans plays)
  obtain ⟨solved, built, -, bound, valued, below⟩ :=
    bounded (claiming false I.carrier) fun _ _ _ => isQueryBoundP_pure _ _ _
  obtain rfl : solved = [] := (Option.some.inj built).symm
  obtain rfl : bound = 0 := by
    simp [control, fixedScheme, knowledgeGoal, knowing, zero, errorAt, ratioTerms,
      NatExpr.eval?] at valued
    exact valued.symm
  have wins := control_knows_one
  rw [wins] at below
  exact absurd below (by simp)

/-! ## Three extractors -/

/-- Code on the extractor's parameters that ends with the exit `reject`, with no value. -/
def nothing : Resolved :=
  code given .nat (.mk [.exit .reject, .compute .nat (.natural (.literal 0))] 0)

/-- Code of two parameters: called on the three values of the tag, the claim and the proof, it
ends with a fault. -/
def twoParameters : Resolved :=
  code [.bool, .bool] .nat (.mk [.compute .nat (.natural (.literal 0))] 0)

-- The calls: nothing, nothing, the natural one, the natural zero.
example (tag : ByteArray) (stated : Bool) :
    model.call nothing [] model.universalFace.oracles [.bytes tag, .bool stated, .tuple []] =
      pure none := rfl
example (tag : ByteArray) (stated : Bool) :
    model.call twoParameters [] model.universalFace.oracles [.bytes tag, .bool stated, .tuple []] =
      pure none := rfl
example (tag : ByteArray) (stated : Bool) :
    model.call (natural 1) [] model.universalFace.oracles [.bytes tag, .bool stated, .tuple []] =
      pure (some (.nat 1)) := rfl
example (tag : ByteArray) (stated : Bool) :
    model.call (natural 0) [] model.universalFace.oracles [.bytes tag, .bool stated, .tuple []] =
      pure (some (.nat 0)) := rfl

/-- What the extractor at each code gives: none where the code gives nothing. -/
theorem nothing_none (player : (model.proverFace .bool (.tuple [])).Player) (tag : ByteArray)
    (stated : Bool) :
    controlExtractor nothing player (tag, stated, (), ()) = pure none :=
  model.readExtractor_missing _ _ rfl

/-- The witness zero where the code gives the natural zero. -/
theorem inside_zero (player : (model.proverFace .bool (.tuple [])).Player) (tag : ByteArray)
    (stated : Bool) :
    controlExtractor (natural 0) player (tag, stated, (), ()) = pure (some (0 : Fin 1)) :=
  model.readExtractor_encode (witness := .bounded 1) _ _ (0 : Fin 1) rfl

open Classical in
/-- At an extractor that gives none, the referee says yes exactly where the verifier accepts:
here on every claim, a true one too. -/
theorem referee_missing (code : Resolved)
    (missing : ∀ player tag stated, controlExtractor code player (tag, stated, (), ()) = pure none)
    (player : (model.proverFace .bool (.tuple [])).Player) (tag : ByteArray) (stated : Bool) :
    model.knowledgeReferee acceptingAll outsideTrue [] .bool (.tuple []) (.bounded 1)
        (controlExtractor code player) (tag, stated, (), ()) =
      pure true := by
  rw [model.knowledgeReferee_gives (controlExtractor code player) (tag, stated, (), ()) none
    (missing player tag stated)]
  erw [accepts_all]
  rfl

open Classical in
/-- At an extractor that gives the witness zero, the referee tests the relation at it: the
verifier accepts, and the player has won exactly where zero is not in the relation with the
claim. -/
theorem referee_inside (player : (model.proverFace .bool (.tuple [])).Player) (tag : ByteArray)
    (stated : Bool) :
    model.knowledgeReferee acceptingAll outsideTrue [] .bool (.tuple []) (.bounded 1)
        (controlExtractor (natural 0) player) (tag, stated, (), ()) =
      pure !decide (inRelation I outsideTrue [] .bool (.bounded 1) stated (0 : Fin 1)) := by
  rw [model.knowledgeReferee_gives (controlExtractor (natural 0) player) (tag, stated, (), ())
    (some (0 : Fin 1)) (inside_zero player tag stated)]
  erw [accepts_all]
  rfl

/-- Zero is in the relation with a claim exactly where the claim is true. -/
theorem zero_related (stated : Bool) :
    inRelation I outsideTrue [] .bool (.bounded 1) stated (0 : Fin 1) ↔ stated = true := by
  cases stated
  · exact ⟨fun related => (false_unrelated (0 : Fin 1) related).elim,
      fun impossible => by cases impossible⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- A referee that is `pure` of a Boolean is won with the chance one where it is true. -/
theorem referee_pure (won : Bool) :
    Pr{let said ← ((pure won : StateT model.world.State ProbComp Bool).run'
      model.world.initial)}[said = true] = if won then 1 else 0 := by
  cases won <;> simp

-- The first two lose wherever the verifier accepts: the player that claims true, which has a
-- witness, wins with certainty at an extractor that gives nothing and at one that gives a
-- value outside the witness type.
example : (model.knows acceptingAll outsideTrue [] .bool (.tuple []) (.bounded 1)
    (controlExtractor nothing)).advantage (claiming true I.carrier) = 1 := by
  rw [knows_claiming]
  erw [referee_missing _ nothing_none]
  rw [referee_pure]
  rfl
example : (model.knows acceptingAll outsideTrue [] .bool (.tuple []) (.bounded 1)
    (controlExtractor (natural 1))).advantage (claiming true I.carrier) = 1 := by
  rw [knows_claiming]
  erw [referee_missing _ outside_none]
  rw [referee_pure]
  rfl

-- At the third the referee is the relation at the witness: the player that claims true loses,
-- and the one that claims false wins.
open Classical in
example : (model.knows acceptingAll outsideTrue [] .bool (.tuple []) (.bounded 1)
    (controlExtractor (natural 0))).advantage (claiming true I.carrier) = 0 := by
  rw [knows_claiming]
  erw [referee_inside]
  rw [referee_pure]
  simp [(zero_related true).mpr rfl]
open Classical in
example : (model.knows acceptingAll outsideTrue [] .bool (.tuple []) (.bounded 1)
    (controlExtractor (natural 0))).advantage (claiming false I.carrier) = 1 := by
  rw [knows_claiming]
  erw [referee_inside]
  rw [referee_pure]
  simp [false_unrelated (0 : Fin 1)]

/-! ## A statement of knowledge and the statement of soundness from it -/

/-- The scheme whose verifier accepts only a true claim, whose relation is the claim and whose
goal of knowledge has an extractor that gives the witness true; and a goal of soundness. -/
def proper : CheckedScheme :=
  fixedScheme vocabulary .bool claimHolds [] [knowledgeGoal witnessing, soundnessGoal]

def properAt : Deployments := fixedDeployments claimTrue proving

def properKnowing : Fin proper.goals.length := ⟨0, by decide⟩
def properSounding : Fin proper.goals.length := ⟨1, by decide⟩

theorem proper_admitted : proper.admitted vocabulary properAt = true := by decide +kernel
theorem proper_covers_knowing : model.covers properAt proper properKnowing = true := by
  decide +kernel
theorem proper_covers_sounding : model.covers properAt proper properSounding = true := by
  decide +kernel

theorem proper_inputs : proper.inputs vocabulary properAt = some ⟨.bool, .tuple [], .bool⟩ := by
  decide +kernel

theorem proper_verifier : proper.verifier vocabulary properAt = some claimTrue :=
  fixedScheme_verifier _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem proper_game (budget : Budget) :
    knowledge.play properAt model proper proper.goals[properKnowing].construction budget =
      some (model.knows claimTrue claimHolds [] .bool (.tuple []) .bool properExtractor) := by
  rw [show proper.goals[properKnowing].construction =
      some ⟨GenericPart.straightLineKey, witnessing, .natural (.literal 0), .natural (.literal 1)⟩
      from rfl,
    knowledge_of_generated model proper proper_verifier rfl proper_inputs
      Generic.genericParts_straightLine rfl (by decide +kernel) budget,
    Generic.extractor_straightLine model]
  rfl

open Classical in
/-- The referee says no on every claim: a false claim is rejected, and on a true one the
extractor gives the witness true, which is in the relation with it. -/
theorem proper_referee (player : (model.proverFace .bool (.tuple [])).Player) (tag : ByteArray)
    (stated : Bool) :
    model.knowledgeReferee claimTrue claimHolds [] .bool (.tuple []) .bool (properExtractor player)
      (tag, stated, (), ()) = pure false := by
  rw [model.knowledgeReferee_gives (properExtractor player) (tag, stated, (), ()) (some true)
    (proper_extracts player tag stated)]
  cases stated
  · have rejected : model.runs claimTrue [] [.bytes tag, .bool false, .tuple []] =
        pure (.error .reject) := rfl
    erw [rejected]
    rfl
  · have accepted : model.runs claimTrue [] [.bytes tag, .bool true, .tuple []] =
        pure (.ok (.tuple [])) := rfl
    have related : inRelation I claimHolds [] .bool .bool true true := rfl
    have known : decide (inRelation model.interpretation claimHolds [] .bool .bool true true) =
        true := decide_eq_true related
    erw [accepted, map_pure, Option.any_some, known]
    rfl

/-- No player wins the game of knowledge at the scheme. -/
theorem proper_bounded :
    (model.knows claimTrue claimHolds [] .bool (.tuple []) .bool properExtractor).bounded
      fun _ => 0 := by
  intro budget player _
  refine le_of_eq ?_
  rw [Model.knows_advantage]
  refine (Game.search_advantage _ _ _ _ _ player).trans ?_
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun won member winning => ?_
  rw [mem_support_bind_iff] at member
  obtain ⟨⟨⟨tag, stated, ⟨⟩, ⟨⟩⟩, state⟩, -, member⟩ := member
  erw [proper_referee, StateT.run'_eq, StateT.run_pure, map_pure, support_pure,
    Set.mem_singleton_iff] at member
  rw [member] at winning
  cases winning

open Classical in
/-- **The statement of knowledge at error zero holds** at the scheme's assembly. -/
theorem proper_knows : (installWith claimTrue proving).statement request proper properKnowing :=
  (Assembly.statement_iff (a := installWith _ _) (distinct _ _)).mpr
    ⟨rfl, rfl, proper_admitted, proper_covers_knowing,
      goalStatement_of_route model proper properKnowing property_knowledge proper_game
        (straight_within witnessing) (Route.ofBounded proper_bounded) (fun _ _ => rfl)
        (fun _ => .nil) fun _ _ _ =>
          ⟨0, by simp [proper, fixedScheme, knowledgeGoal, properKnowing, zero, errorAt,
            ratioTerms, NatExpr.eval?], le_rfl⟩⟩

/-- **The statement of soundness** at the scheme's assembly, from the statement of knowledge. -/
theorem proper_sound : (installWith claimTrue proving).statement request proper properSounding :=
  (Assembly.statement_iff (a := installWith _ _) (distinct _ _)).mpr
    ⟨rfl, rfl, proper_admitted, proper_covers_sounding,
      goalStatement_soundness_of_knowledge model proper properKnowing properSounding rfl rfl rfl
        rfl rfl
        ((Assembly.statement_iff (a := installWith _ _) (distinct _ _)).mp proper_knows).2.2.2.2⟩

-- The same bound through the route from the game of soundness to the game of knowledge,
-- discharged by the bound of knowledge.
example : (model.sound claimTrue claimHolds [] .bool (.tuple []) .bool).bounded fun _ => 0 :=
  model.sound_bounded_of_knows properExtractor proper_bounded
example : (model.sound claimTrue claimHolds [] .bool (.tuple []) .bool).bounded fun _ => 0 :=
  fun budget player held =>
    (((model.knowledgeRoute properExtractor).discharge proper_bounded).bounded budget player
      held).trans_eq (by simp [Route.discharge, Route.substitute, Route.ofBounded,
        Model.knowledgeRoute, Route.added])

-- The two games have the same players, within the same budgets.
example : (model.knows claimTrue claimHolds [] .bool (.tuple []) .bool properExtractor).Player =
    (model.sound claimTrue claimHolds [] .bool (.tuple []) .bool).Player :=
  model.knows_player properExtractor
example (budget : Budget)
    (player : (model.sound claimTrue claimHolds [] .bool (.tuple []) .bool).Player) :
    (model.knows claimTrue claimHolds [] .bool (.tuple []) .bool properExtractor).within budget
        player ↔
      (model.sound claimTrue claimHolds [] .bool (.tuple []) .bool).within budget player :=
  model.knows_within properExtractor

end DemonstrandumTests.Bridge.Goal.Knowledge
