module

public import QuodLibrary.Tree.Compiled
public import Demonstrandum.Bridge.Goal.Deployed
public import Demonstrandum.Theory.Provider.Extracting
public import Demonstrandum.Theory.Provider.TreeBound

/-!
# The goal of soundness of a scheme deployed at the tree provider over the line

The chain from the game of soundness of the verifier that the tree's reader gives to the
statement of a goal of soundness, at the tree provider at chunks over the line
(`Provider.goal_of_deployed`). Its steps are the entry of the provider's verifier over the law
of the provider's code (`QuodLibrary.Provider.providerEntry`); the transfer of the tree provider
(`treeTransfer`): the route of the law's reading onto the committed game, and then the route of a
provider all of whose labels extract (`Provider.extractingRoute`), since the tree provider
extracts the leaves of each root from the log of the hash, to the ideal game and the provider's
game at one opening; the author's evidence at the ideal game; and the bound of the provider's
game (`Provider.treeTheorem`), at a bound of the openings of each label and of the depth of each
label's tree.

The game of soundness is at tagged claims: the line's claim is the tag with the claim, and the
relation of a tagged claim is the relation of its claim (`taggedValid`). The coins of a block are
drawn from the line's slots, within the ratio of a slot to the power of the capacity
(`lineSlots`, `slotsWithin`).

A scheme's verifier generated at a registry whose first reader of its deployment is the tree's
is the verifier in hand (`generated_providerInHand`), and the deployments of a table's assembly
are such a registry (`table_generated`); the prover that such a registry generates is the prover in
hand alike (`generated_proverInHand`, `table_proved`). The error of the deployed route at a budget
is computed (`treeDeployed_error`): the evidence's error at the counts of the player that the
extracting route builds, and the tree provider's loss at the counts of its game.

The goal (`treeGoal`) takes the law, the author's evidence and a value of the goal's error at
least that error; the bound of the provider's game, which it reads, is proved, so it rests on no
hole.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp
open QuodLibrary.Provider

public section

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}

/-- **The verifier that a registry generates at the tree provider is the verifier in hand.**
Where a scheme's deployment is over the line with the tree provider chosen for one kind, the first
of the registry's readers past the statement layer's that reads it is the tree's reader at the
line's sizes, the scheme has no setup stage, and the vocabulary of the projected decision declares
the kind as a kind of fixed vectors: the scheme's generated verifier is the verifier in hand at
the claim stage's signature, the projected hearer and decision, and the kind's item and length. -/
theorem generated_providerInHand {v : Vocabulary} (scheme : CheckedScheme)
    (readers : List DeploymentReader) {purpose : List UInt8}
    {profile handles openings : Nat} {kindKey : Key}
    (deployed :
      scheme.deployment = providerDeployment purpose profile lineWidth lineCapacity kindKey)
    (found : readers.find? (·.reads scheme.deployment) =
      some (providerReader lineWidth lineCapacity width handles openings))
    (bare : scheme.setupStage = none)
    {stage : ResolvedDescription} (last : scheme.claimStage = some stage)
    {hearer decision : Resolved} (heard : scheme.hearer v = some hearer)
    (decided : scheme.decision v = some decision)
    {kind : KindDecl} {item : Ty} {length : Nat}
    (declared : (Deployment.codeVocabulary decision).kind? kindKey = some kind)
    (shaped : vectorKind? kind = some (item, length)) :
    scheme.verifier v (.ofReaders readers) =
      providerInHand (treeCode profile width item length) purpose profile lineWidth lineCapacity
        handles openings stage.source.signature hearer decision kind item length := by
  have notDirect : scheme.deployment ≠ Deployment.direct := by
    rw [deployed]; simp [providerDeployment, Deployment.direct]
  have notChannel : scheme.deployment ≠ Deployment.channel := by
    rw [deployed]; simp [providerDeployment, Deployment.channel]
  have empty : scheme.context = [] := by simp [CheckedScheme.context, bare]
  simp only [CheckedScheme.verifier, last, heard, decided, Option.bind_eq_bind,
    Option.bind_some, Deployments.verifier,
    Deployments.reader?_ofReaders _ _ notDirect notChannel, found, empty]
  rw [deployed]
  simp [providerDeployment, providerReader, providerReads, declared, shaped]

/-- **The verifier generated at a table's registry**: the registry of a table's assembly is the
registry of its library's readers, so where the first of them that reads the scheme's deployment
is the tree's reader, the scheme's verifier generated there is the verifier in hand. -/
theorem table_generated {v : Vocabulary} {X Seed A D : Type} [DecidableEq X]
    [SampleableType Seed] [DecidableEq A] [SampleableType D] (a : ProviderTable v X Seed A D)
    (scheme : CheckedScheme) {purpose : List UInt8} {profile handles openings : Nat}
    {kindKey : Key}
    (deployed :
      scheme.deployment = providerDeployment purpose profile lineWidth lineCapacity kindKey)
    (found : a.library.deploymentReaders.find? (·.reads scheme.deployment) =
      some (providerReader lineWidth lineCapacity width handles openings))
    (bare : scheme.setupStage = none)
    {stage : ResolvedDescription} (last : scheme.claimStage = some stage)
    {hearer decision : Resolved} (heard : scheme.hearer v = some hearer)
    (decided : scheme.decision v = some decision)
    {kind : KindDecl} {item : Ty} {length : Nat}
    (declared : (Deployment.codeVocabulary decision).kind? kindKey = some kind)
    (shaped : vectorKind? kind = some (item, length)) :
    scheme.verifier v a.assembly.deployments =
      providerInHand (treeCode profile width item length) purpose profile lineWidth lineCapacity
        handles openings stage.source.signature hearer decision kind item length :=
  generated_providerInHand scheme a.library.deploymentReaders deployed found bare last heard
    decided declared shaped

/-- **The prover that a registry generates at the tree provider is the prover in hand.** Where a
scheme's deployment is over the line with the tree provider chosen for one kind, the first of the
registry's readers past the statement layer's that reads it is the tree's reader at the line's
sizes, the scheme has no setup stage, and the vocabulary of the projected decision declares the
kind as a kind of fixed vectors: the scheme's generated prover is the prover in hand at the claim
stage's signature, the projected hearer, decision and speaking group, and the kind's item and
length. -/
theorem generated_proverInHand {v : Vocabulary} (scheme : CheckedScheme)
    (readers : List DeploymentReader) {purpose : List UInt8}
    {profile handles openings : Nat} {kindKey : Key}
    (deployed :
      scheme.deployment = providerDeployment purpose profile lineWidth lineCapacity kindKey)
    (found : readers.find? (·.reads scheme.deployment) =
      some (providerReader lineWidth lineCapacity width handles openings))
    (bare : scheme.setupStage = none)
    {stage : ResolvedDescription} (last : scheme.claimStage = some stage)
    {hearer decision speaker : Resolved} (heard : scheme.hearer v = some hearer)
    (decided : scheme.decision v = some decision) (spoke : scheme.speaker v = some speaker)
    {kind : KindDecl} {item : Ty} {length : Nat}
    (declared : (Deployment.codeVocabulary decision).kind? kindKey = some kind)
    (shaped : vectorKind? kind = some (item, length)) :
    scheme.prover v (.ofReaders readers) =
      proverInHand purpose profile lineWidth lineCapacity width handles openings
        stage.source.signature hearer decision speaker kind item length := by
  have notDirect : scheme.deployment ≠ Deployment.direct := by
    rw [deployed]; simp [providerDeployment, Deployment.direct]
  have notChannel : scheme.deployment ≠ Deployment.channel := by
    rw [deployed]; simp [providerDeployment, Deployment.channel]
  have empty : scheme.context = [] := by simp [CheckedScheme.context, bare]
  simp only [CheckedScheme.prover, last, heard, decided, spoke, Option.bind_eq_bind,
    Option.bind_some, Deployments.prover,
    Deployments.reader?_ofReaders _ _ notDirect notChannel, found, empty]
  rw [deployed]
  simp [providerDeployment, providerReader, declared, shaped]

/-- **The prover generated at a table's registry**: where the first of its library's readers that
reads the scheme's deployment is the tree's reader, the scheme's prover generated there is the
prover in hand. -/
theorem table_proved {v : Vocabulary} {X Seed A D : Type} [DecidableEq X]
    [SampleableType Seed] [DecidableEq A] [SampleableType D] (a : ProviderTable v X Seed A D)
    (scheme : CheckedScheme) {purpose : List UInt8} {profile handles openings : Nat}
    {kindKey : Key}
    (deployed :
      scheme.deployment = providerDeployment purpose profile lineWidth lineCapacity kindKey)
    (found : a.library.deploymentReaders.find? (·.reads scheme.deployment) =
      some (providerReader lineWidth lineCapacity width handles openings))
    (bare : scheme.setupStage = none)
    {stage : ResolvedDescription} (last : scheme.claimStage = some stage)
    {hearer decision speaker : Resolved} (heard : scheme.hearer v = some hearer)
    (decided : scheme.decision v = some decision) (spoke : scheme.speaker v = some speaker)
    {kind : KindDecl} {item : Ty} {length : Nat}
    (declared : (Deployment.codeVocabulary decision).kind? kindKey = some kind)
    (shaped : vectorKind? kind = some (item, length)) :
    scheme.prover v a.assembly.deployments =
      proverInHand purpose profile lineWidth lineCapacity width handles openings
        stage.source.signature hearer decision speaker kind item length :=
  generated_proverInHand scheme a.library.deploymentReaders deployed found bare last heard
    decided spoke declared shaped

/-- The context of the game of the tree provider at one opening: a tagged claim and the values
heard. -/
abbrev TreeContext (I : Interpretation v) (width : Nat) (claim : GroundTy) : Type :=
  (List UInt8 × El I.carrier claim) ×
    List (Heard (List UInt8) OracleLabel fun _ => Digest width)

/-- **The transfer of the tree provider at chunks**, from its non-interactive game over the
hearing of wire messages at tagged claims to its ideal game and its game at one opening: the route
of the law's reading (`Provider.wireRoute`) onto the committed game, and then the route of a
provider all of whose labels extract (`Provider.extractingRoute`), where the compiled hearing hears
at most a count of values. -/
noncomputable def treeTransfer
    {a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity)
      (Asked width) (Digest width)}
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    {profile : Nat} {item : GroundTy} {label : OracleLabel} {openings : Nat}
    {hearer decision hearing verdict verify : Resolved} {naturals : List Nat} {claim : GroundTy}
    [DecidableEq (El a.library.interpretation.carrier claim)]
    {line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray}
    (law : ProviderCodeLaw a (treeProvider a.library.interpretation profile width)
      (heardBack a.library.interpretation profile item label width) (openingsAt label openings)
      profile hearer decision hearing verdict verify naturals claim line)
    (ratio : ENNReal) (within : SlotsWithin a ratio) (relation : Resolved) (witness : GroundTy)
    (messages : Nat)
    (atMost : ∀ tagged, (((treeProvider a.library.interpretation profile width).compile
      (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)).hearing
        tagged).heardAtMost messages) :
    Route ((treeProvider a.library.interpretation profile width).nonInteractiveOver
        (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)
        (taggedWire a (treeProvider a.library.interpretation profile width)
        (heardBack a.library.interpretation profile item label width) profile hearing verdict
        naturals claim) line
        (lineSlots a ratio within) (TreeHash ByteArray (Digest width)).randomOracle ∅
        (treeClasses ByteArray (Digest width))
        (taggedValid a.library.interpretation relation naturals claim witness))
      [(treeProvider a.library.interpretation profile width).ideal
        (taggedNames a profile hearer decision naturals claim) (lineSlots a ratio within)
        (taggedValid a.library.interpretation relation naturals claim witness),
        (treeProvider a.library.interpretation profile width).game
          (TreeContext a.library.interpretation width claim) (openingsAt label openings)
          messages 1 (lineSlots a ratio within) (TreeHash ByteArray (Digest width)).randomOracle
          ∅ (treeClasses ByteArray (Digest width))] :=
  ((treeProvider a.library.interpretation profile width).wireRoute (openingsAt label openings)
      (taggedNames a profile hearer decision naturals claim)
      (taggedWire a (treeProvider a.library.interpretation profile width)
        (heardBack a.library.interpretation profile item label width) profile hearing verdict
        naturals claim)
      (law.reading.comap Prod.snd) line (lineSlots a ratio within)
      (TreeHash ByteArray (Digest width)).randomOracle ∅ (treeClasses ByteArray (Digest width))
      (taggedValid a.library.interpretation relation naturals claim witness)).substitute
    ((treeProvider a.library.interpretation profile width).extractingRoute
      (fun label root log =>
        extractLeaves log ((treeLayout a.library.interpretation profile).depth label) root)
      (fun _ => rfl) (taggedNames a profile hearer decision naturals claim)
      (openingsAt label openings) messages atMost
      (fun handles => Provider.tree_hearsFirst _ _ handles _) (lineSlots a ratio within)
      (TreeHash ByteArray (Digest width)).randomOracle ∅ (treeClasses ByteArray (Digest width))
      (taggedValid a.library.interpretation relation naturals claim witness))

/-- **The error of the deployed route at the tree provider**: the evidence's error at the budget
of the ideal game, and the tree provider's loss at the budget of its game at one opening, each
the player's budget carried by the entry and the transfer. -/
theorem treeDeployed_error
    {a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity)
      (Asked width) (Digest width)}
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (installed : a.assembly.valid = true)
    {profile : Nat} {item : GroundTy} {label : OracleLabel} {openings : Nat}
    {hearer decision hearing verdict verify : Resolved} {naturals : List Nat} {claim : GroundTy}
    [DecidableEq (El a.library.interpretation.carrier claim)]
    {line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray}
    (law : ProviderCodeLaw a (treeProvider a.library.interpretation profile width)
      (heardBack a.library.interpretation profile item label width) (openingsAt label openings)
      profile hearer decision hearing verdict verify naturals claim line)
    (ratio : ENNReal) (within : SlotsWithin a ratio) (relation : Resolved) (witness : GroundTy)
    (messages : Nat)
    (atMost : ∀ tagged, (((treeProvider a.library.interpretation profile width).compile
      (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)).hearing
        tagged).heardAtMost messages)
    (most height : Nat) (narrow : ∀ other, openingsAt label openings other ≤ most)
    (shallow : ∀ other, 0 < openingsAt label openings other →
      (treeLayout a.library.interpretation profile).depth other ≤ height)
    (evidence : Route ((treeProvider a.library.interpretation profile width).ideal
      (taggedNames a profile hearer decision naturals claim) (lineSlots a ratio within)
      (taggedValid a.library.interpretation relation naturals claim witness)) [])
    (budget : Budget) :
    ((treeProvider a.library.interpretation profile width).deployedFrom
        (openingsAt label openings)
        (taggedNames a profile hearer decision naturals claim) line
        (lineSlots a ratio within) (TreeHash ByteArray (Digest width)).randomOracle ∅
        (treeClasses ByteArray (Digest width))
        (taggedValid a.library.interpretation relation naturals claim witness)
        (TreeContext a.library.interpretation width claim) messages 1
        (providerEntry installed law treeHashed (by decide) ratio within relation witness)
        (treeTransfer law ratio within relation witness messages atMost) evidence
        (Provider.treeTheorem (chunkOpenings width) (treeLayout a.library.interpretation profile)
          (TreeContext a.library.interpretation width claim) (openingsAt label openings)
          messages (lineSlots a ratio within) most height narrow shallow).route).error
        budget [] =
      evidence.error (extractingIdealCounts messages (a.counts treeHashed budget)) [] +
        treeLoss (Digest width) messages most height
          (CommitmentPackage.extractionCounts messages (a.counts treeHashed budget)) := by
  simp [Provider.deployedFrom, Provider.deployed, Route.substitute, Route.substituteSecond,
    providerEntry, treeTransfer, Provider.treeTheorem, Route.ofBounded, Provider.extractingRoute,
    Provider.wireRoute, ProviderTable.providerEntry, PositionalReading.lineRoute, Line.route,
    PositionalReading.route, Route.added, Constructions.after, Constructions.append,
    Construction.andThen]
  rfl

/-- **The goal of soundness of a scheme deployed at the tree provider over the line**, from the
law of the provider's code at its generated verifier. At a view of an installed assembly of the
line's hash and the tree's hash, where the scheme's goal at a position is of soundness, alone and
not constructed, its verifier is generated with no setup stage and its proof is bytes
(`Demonstrandum.CheckedScheme.GeneratedVerifier`): from the law,
the author's evidence at the ideal game of the tree provider at tagged claims, a bound of the
openings of each label and of the depth of each label's tree, and the value of the goal's error
over the deployed route (`treeDeployed_error`), the goal is stated. -/
theorem treeGoal
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity)
      (Asked width) (Digest width))
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (installed : a.assembly.valid = true)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify : Resolved} {claim witness : GroundTy}
    (programs : scheme.GeneratedVerifier v a.assembly.deployments verify
      ⟨claim, .bytes, witness⟩)
    [DecidableEq (El a.library.interpretation.carrier claim)]
    {profile : Nat} {item : GroundTy} {label : OracleLabel} {openings : Nat}
    {hearer decision hearing verdict : Resolved}
    {line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray}
    (law : ProviderCodeLaw a (treeProvider a.library.interpretation profile width)
      (heardBack a.library.interpretation profile item label width) (openingsAt label openings)
      profile hearer decision hearing verdict verify scheme.naturals claim line)
    (messages : Nat)
    (atMost : ∀ tagged, (((treeProvider a.library.interpretation profile width).compile
      (openingsAt label openings) (taggedNames a profile hearer decision scheme.naturals
        claim)).hearing tagged).heardAtMost messages)
    (most height : Nat) (narrow : ∀ other, openingsAt label openings other ≤ most)
    (shallow : ∀ other, 0 < openingsAt label openings other →
      (treeLayout a.library.interpretation profile).depth other ≤ height)
    (evidence : Route ((treeProvider a.library.interpretation profile width).ideal
      (taggedNames a profile hearer decision scheme.naturals claim) (lineSlots a _ (slotsWithin a))
      (taggedValid a.library.interpretation scheme.relation scheme.naturals claim witness)) [])
    (stated : ∀ budget, ∃ value,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some value ∧
        evidence.error (extractingIdealCounts messages (a.counts treeHashed budget)) [] +
          treeLoss (Digest width) messages most height
            (CommitmentPackage.extractionCounts messages (a.counts treeHashed budget)) ≤ value) :
    GoalStatement a.assembly.deployments a.model scheme position :=
  Provider.goal_of_deployed a.model scheme position property alone unconstructed programs
    (treeProvider a.library.interpretation profile width) (openingsAt label openings)
    (taggedNames a profile hearer decision scheme.naturals claim) line
    (lineSlots a _ (slotsWithin a))
    (TreeHash ByteArray (Digest width)).randomOracle ∅ (treeClasses ByteArray (Digest width))
    (taggedValid a.library.interpretation scheme.relation scheme.naturals claim witness)
    (TreeContext a.library.interpretation width claim) messages 1
    (providerEntry installed law treeHashed (by decide) _ (slotsWithin a) scheme.relation witness)
    (treeTransfer law _ (slotsWithin a) scheme.relation witness messages atMost) evidence
    (Provider.treeTheorem (chunkOpenings width) (treeLayout a.library.interpretation profile)
      (TreeContext a.library.interpretation width claim) (openingsAt label openings) messages
      (lineSlots a _ (slotsWithin a)) most height narrow shallow).route fun budget => by
      obtain ⟨value, written, below⟩ := stated budget
      exact ⟨value, written, by
        rw [treeDeployed_error installed law _ (slotsWithin a) scheme.relation witness messages
          atMost most height narrow shallow evidence budget]
        exact below⟩

end

end QuodLibrary.Tree
