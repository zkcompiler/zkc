module

public import QuodLibrary.Tree.Compiled
public import Demonstrandum.Bridge.Deployed
public import Demonstrandum.Theory.Provider.Extracting

/-!
# The goal of soundness of a scheme deployed at the tree provider over the line

The chain from the game of soundness of the verifier that the tree's reader gives to the
statement of a goal of soundness, at the tree provider at chunks over the line
(`Provider.goal_of_deployed`). Its steps are the entry of the tree's verifier over the law of the
tree's code (`treeEntry`); the transfer of the tree provider (`treeTransfer`): the route of the
law's reading onto the committed game, and then the route of a provider all of whose labels
extract (`Provider.extractingRoute`), since the tree provider extracts the leaves of each root
from the log of the hash, to the ideal game and the provider's game at one opening; the author's
evidence at the ideal game; and the bound of the provider's game (`Provider.treeTheorem`), at a
bound of the openings of each label and of the depth of each label's tree.

The game of soundness is at tagged claims: the line's claim is the tag with the claim, and the
relation of a tagged claim is the relation of its claim (`taggedValid`). The coins of a block are
drawn from the line's slots at a bound of their bias (`lineSlots`).

The goal (`treeGoal`) takes the law, the author's evidence and the value of the goal's error
over the deployed route; it rests on the step of the tree's hash at the table of two services
through the entry, and on the bound of the provider's game.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp

public section

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}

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
    (law : TreeCodeLaw a profile item label openings hearer decision hearing verdict verify
      naturals claim line)
    (ratio : ENNReal) (within : SlotsWithin a ratio) (relation : Resolved) (witness : GroundTy)
    (messages : Nat)
    (atMost : ∀ tagged, (((treeProvider a.library.interpretation profile width).compile
      (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)).hearing
        tagged).heardAtMost messages) :
    Route ((treeProvider a.library.interpretation profile width).nonInteractiveOver
        (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)
        (taggedWire a profile item label hearing verdict naturals claim) line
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
      (taggedWire a profile item label hearing verdict naturals claim)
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

/-- **The goal of soundness of a scheme deployed at the tree provider over the line**, from the
law of the tree's code at its generated verifier. At a view of an installed assembly of the line's
hash and the tree's hash, where the scheme's goal at a position is of soundness, alone and not
constructed, its verifier is generated with no setup stage and its proof is bytes: from the law,
the author's evidence at the ideal game of the tree provider at tagged claims, a bound of the
openings of each label and of the depth of each label's tree, and the value of the goal's error
over the deployed route, the goal is stated. -/
theorem treeGoal
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity)
      (Asked width) (Digest width))
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (installed : a.assembly.valid = true)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify : Resolved} (generated : scheme.verifier v a.assembly.deployments = some verify)
    (bare : scheme.setupStage = none)
    {claim witness : GroundTy}
    (inputs : scheme.inputs v a.assembly.deployments = some ⟨claim, .bytes, witness⟩)
    [DecidableEq (El a.library.interpretation.carrier claim)]
    {profile : Nat} {item : GroundTy} {label : OracleLabel} {openings : Nat}
    {hearer decision hearing verdict : Resolved}
    {line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray}
    (law : TreeCodeLaw a profile item label openings hearer decision hearing verdict verify
      scheme.naturals claim line)
    (ratio : ENNReal) (within : SlotsWithin a ratio) (messages : Nat)
    (atMost : ∀ tagged, (((treeProvider a.library.interpretation profile width).compile
      (openingsAt label openings) (taggedNames a profile hearer decision scheme.naturals
        claim)).hearing tagged).heardAtMost messages)
    (most height : Nat) (narrow : ∀ other, openingsAt label openings other ≤ most)
    (shallow : ∀ other, 0 < openingsAt label openings other →
      (treeLayout a.library.interpretation profile).depth other ≤ height)
    (evidence : Route ((treeProvider a.library.interpretation profile width).ideal
      (taggedNames a profile hearer decision scheme.naturals claim) (lineSlots a ratio within)
      (taggedValid a.library.interpretation scheme.relation scheme.naturals claim witness)) [])
    (stated : ∀ budget, ∃ value,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some value ∧
        ((treeProvider a.library.interpretation profile width).deployedFrom
          (openingsAt label openings)
          (taggedNames a profile hearer decision scheme.naturals claim) line
          (lineSlots a ratio within) (TreeHash ByteArray (Digest width)).randomOracle ∅
          (treeClasses ByteArray (Digest width))
          (taggedValid a.library.interpretation scheme.relation scheme.naturals claim witness)
          (TreeContext a.library.interpretation width claim) messages 1
          (treeEntry installed law ratio within scheme.relation witness)
          (treeTransfer law ratio within scheme.relation witness messages atMost) evidence
          (Provider.treeTheorem (chunkOpenings width) (treeLayout a.library.interpretation profile)
            (TreeContext a.library.interpretation width claim) (openingsAt label openings)
            messages (lineSlots a ratio within) most height narrow shallow).route).error
          budget [] ≤ value) :
    GoalStatement a.assembly.deployments a.model scheme position :=
  Provider.goal_of_deployed a.model scheme position property alone unconstructed generated bare
    inputs (treeProvider a.library.interpretation profile width) (openingsAt label openings)
    (taggedNames a profile hearer decision scheme.naturals claim) line (lineSlots a ratio within)
    (TreeHash ByteArray (Digest width)).randomOracle ∅ (treeClasses ByteArray (Digest width))
    (taggedValid a.library.interpretation scheme.relation scheme.naturals claim witness)
    (TreeContext a.library.interpretation width claim) messages 1
    (treeEntry installed law ratio within scheme.relation witness)
    (treeTransfer law ratio within scheme.relation witness messages atMost) evidence
    (Provider.treeTheorem (chunkOpenings width) (treeLayout a.library.interpretation profile)
      (TreeContext a.library.interpretation width claim) (openingsAt label openings) messages
      (lineSlots a ratio within) most height narrow shallow).route stated

end

end QuodLibrary.Tree
