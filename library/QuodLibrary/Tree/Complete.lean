module

public import QuodLibrary.Tree.Speaks
public import Demonstrandum.Bridge.ProviderSearch
public import Demonstrandum.Bridge.Goal
public import Demonstrandum.Theory.Provider.Blocks

/-!
# The goal of completeness at the tree provider, with no error

A game of completeness is won where the honest run of a related claim does not accept. At a view
of an assembly of two services, the line's hash and the tree's hash, the law of the prover's code
(`TreeProverLaw`) and a bound with no error of the speaking group's program at the wire at names
(`namesSpeaking`) against the hearing at leaf payloads say what an outcome of the honest run
leaves (`tree_outcome`). The bound's condition (`TreeCompiles`) is that the program gives first
the transcript at which the hearing ends, which is the law's condition, and that the transcript
compiles at every function of the tree's hash: the ideal decision accepts it, its payloads are
apart and its queries are within the openings of each label. A bound with no error passes at
every chooser of coins (`FailsAtMost.chosen`), so the caches that the outcome leaves complete to
a table of seeds and a function of the tree's hash at which the compiled prover returns with a
path along which the compiled interaction ends at a transcript that it accepts
(`Provider.speaking_ends`, at the tree provider's law of the prover's side,
`Provider.tree_opens`); the new cells of the line start blocks of that path, and the outcome
accepts where the slots draw every coin of it.

The coins of the compiled interaction are those of the hearing at leaf payloads: the opening
phase draws none, and the hearing at names draws the same coins at commitments
and at payloads (`treeCompiled_permits`). So where that hearing draws coins of types that every
slot decodes, at most as many in a block as the line's capacity, every coin of every end of the
compiled interaction is drawn by the slots at every seed (`treeCompiled_drawn`).

Where every coin of every end of the compiled interaction is drawn by the slots at every seed, no
outcome rejects, and the advantage of every player is zero where the referee never says the player
won from the state of any pair of caches (`ProviderTable.search_never`): `tree_never`. The goal of
a scheme with no error (`treeComplete`) is that, at the scheme's generated verifier and prover.
The goal where a slot can miss a coin is not stated: it will read what the law says of the new
cells of the line.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp

public section

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}

/-- **The compiled hearing draws the coins of the hearing at leaf payloads**: where the hearing at
leaf payloads draws coins of types that are ok, at most a width of them in a block, so does the
interaction compiled by the tree provider, whose opening phase draws no coin. -/
theorem treeCompiled_permits
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) (Asked width)
      (Digest width))
    (profile : Nat) (label : OracleLabel) (openings : Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy)
    (tagged : List UInt8 × El a.library.interpretation.carrier claim)
    {ok : CoinTypeOf v → Prop} {coins : Nat}
    (permits : (leafHearing a profile hearer decision naturals claim tagged).permitsWithin ok coins
      coins) :
    ((treeCompiled a profile label openings hearer decision naturals claim).hearing
      tagged).permitsWithin ok coins coins := by
  unfold treeCompiled Provider.compile
  dsimp only
  exact Hearing.permitsWithin_bind (fun _ => Hearing.permitsWithin_map _ _
      (Hearing.permitsWithin_of_blocksAtMost_zero _
        (Hearing.reading_blocksAtMost_zero _ _ (hearEach_blocksAtMost_zero _)))) _
    (Hearing.positioned_permitsWithin (First := Provider.Unsalted (TreePayload
      a.library.interpretation profile)) (Second := fun _ => Digest width) _ [] [] rfl permits)

/-- **Every coin of every end of the compiled interaction is drawn by the line's slots at every
seed**, where the hearing at leaf payloads draws coins of types that every slot decodes, at most
the line's capacity of them in a block. -/
theorem treeCompiled_drawn
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) (Asked width)
      (Digest width))
    (profile : Nat) (label : OracleLabel) (openings : Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy) {ok : CoinTypeOf v → Prop}
    (permits : ∀ tagged, (leafHearing a profile hearer decision naturals claim
      tagged).permitsWithin ok lineCapacity lineCapacity)
    (decodes : ∀ type, ok type → ∀ slot,
      (slotCoin a.library.interpretation lineWidth type slot).isSome) :
    ∀ tagged path transcript,
      ((treeCompiled a profile label openings hearer decision naturals claim).hearing
        tagged).advance path = some (.done transcript) →
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        ∀ seed, (slotsDraw a (Path.coinsSince before) type seed).isSome := by
  intro tagged path transcript reached before type value rest split seed
  subst split
  obtain ⟨fits, below⟩ := Hearing.permitsWithin_path
    (treeCompiled_permits a profile label openings hearer decision naturals claim tagged
      (permits tagged)) le_rfl reached
  show (slotDraw (Fin lineWidth → Fin 256) lineCapacity
    (slotCoin a.library.interpretation lineWidth) _ type seed).isSome
  rw [slotDraw_of_lt _ _ _ below]
  exact decodes type fits _

/-- **A transcript of the hearing at leaf payloads and a result of the speaking group compile at
the tree provider**: the result gives the transcript first, and at every function of the tree's
hash the transcript compiles (`Provider.Compiles`): the ideal decision accepts it, its payloads
have distinct handles, and the decision asks at each label at most the openings of the label.
This is the condition of the bound of a speaking group's program that the goals take. -/
@[expose] def TreeCompiles
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) (Asked width)
      (Digest width))
    (profile : Nat) (label : OracleLabel) (openings : Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy)
    (tagged : List UInt8 × El a.library.interpretation.carrier claim)
    (transcript : Val a.library.interpretation.carrier ×
      Handles OracleLabel (Provider.Unsalted (TreePayload a.library.interpretation profile)))
    (result : Val a.library.interpretation.carrier) : Prop :=
  (∃ rest, result = .tuple (transcript.1 :: rest)) ∧
    ∀ answers : QueryImpl (TreeHash ByteArray (Digest width)) Id,
      (treeProvider a.library.interpretation profile width).Compiles answers
        (openingsAt label openings) (taggedNames a profile hearer decision naturals claim) tagged
        transcript transcript.1

/-- **What an outcome of the honest run at a related tagged claim leaves**: the state of a later
pair of caches, and at their completion by a fallback seed and a fallback digest, the path with
which the compiled prover returns against the line's chooser at the cells of the line at the
root, along which the compiled interaction ends. Every cell of the line that the later cache
holds and the first did not is the cell of the chunks before a coin of that path that starts a
block, and the outcome accepts where the completion's seed at the cell of each coin of the path
draws that coin. -/
theorem tree_outcome
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) (Asked width)
      (Digest width))
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (root : ByteArray) (profile : Nat) (label : OracleLabel) (length openings roles : Nat)
    (hearer decision speaker verify prove relation : Resolved) (naturals : List Nat)
    (claim witness : GroundTy)
    (law : TreeProverLaw a root profile label length openings roles hearer decision speaker verify
      prove naturals claim witness)
    (passes : ∀ tagged known, relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
        (leafHearing a profile hearer decision naturals claim tagged)
        (namesSpeaking a.library.interpretation profile length label
          (meaning a.library.interpretation speaker (naturals ++ List.range roles)
            [encode a.library.interpretation.carrier claim tagged.2,
              encode a.library.interpretation.carrier witness known]))
        (TreeCompiles a profile label openings hearer decision naturals claim tagged) 0)
    (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, witness])
    (related : relates a.library.interpretation relation naturals
      [encode a.library.interpretation.carrier claim submitted.2.1,
        encode a.library.interpretation.carrier witness submitted.2.2.1])
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache)
    (hashCache : (Asked width →ₒ Digest width).QueryCache)
    (ended : Bool × a.model.world.State)
    (member : ended ∈ support ((a.model.honest verify prove naturals .bytes
        [encode a.model.interpretation.carrier .bytes submitted.1,
          encode a.model.interpretation.carrier claim submitted.2.1]
        (encode a.model.interpretation.carrier witness submitted.2.2.1)).run
          (a.state lineCache hashCache)))
    (fallback : QuodLibrary.Transport.Seed lineWidth lineCapacity) :
    ∃ lastLine lastHash, ended.2 = a.state lastLine lastHash ∧ ∃ path transcript,
      ((treeCompiled a profile label openings hearer decision naturals claim).hearing
        (submitted.1.data.toList, submitted.2.1)).advance path = some (.done transcript) ∧
      (∀ cell, lastLine cell ≠ none → lineCache cell = none →
        ∃ before type value rest, path = before ++ .coin type value :: rest ∧
          Path.coinsSince before = 0 ∧
          cell = taggedLine a.library.interpretation root profile naturals claim
            ((submitted.1.data.toList, submitted.2.1),
              compiledChunks a.library.interpretation profile width before)) ∧
      ((∀ before type value rest, path = before ++ .coin type value :: rest →
          (slotsDraw a (Path.coinsSince before) type
            ((lastLine (taggedLine a.library.interpretation root profile naturals claim
              ((submitted.1.data.toList, submitted.2.1),
                compiledChunks a.library.interpretation profile width before))).getD
                  fallback)).isSome) →
        ended.1 = true) := by
  classical
  have perfect := passes (submitted.1.data.toList, submitted.2.1) submitted.2.2.1 related
  have gives : ∀ (choose : LeafPath a.library.interpretation profile → (type : CoinTypeOf v) →
      CoinOf a.library.interpretation type) result path transcript,
      Speaking.said (m := Option) ⟨fun _ => none⟩ (fun before type => some (choose before type))
        (namesSpeaking a.library.interpretation profile length label
          (meaning a.library.interpretation speaker (naturals ++ List.range roles)
            [encode a.library.interpretation.carrier claim submitted.2.1,
              encode a.library.interpretation.carrier witness submitted.2.2.1])) [] =
        some (result, path) →
      (leafHearing a profile hearer decision naturals claim
        (submitted.1.data.toList, submitted.2.1)).advance path = some (.done transcript) →
      ∃ rest, result = .tuple (transcript.1 :: rest) := by
    intro choose result path transcript run reached
    obtain ⟨other, reachedOther, given, -⟩ := Ends.some_iff.mp (run ▸ perfect.chosen choose)
    have alike : other = transcript := by
      have both := reachedOther.symm.trans reached
      simpa using both
    exact alike ▸ given
  obtain ⟨lastLine, lastHash, same, holds⟩ := law.runs submitted gives lineCache hashCache ended
    member
  refine ⟨lastLine, lastHash, same, ?_⟩
  let otherwise : CompiledPath a.library.interpretation width → (type : CoinTypeOf v) →
      CoinOf a.library.interpretation type := fun _ _ => Classical.ofNonempty
  let seeds : ByteArray → QuodLibrary.Transport.Seed lineWidth lineCapacity :=
    fun cell => (lastLine cell).getD fallback
  let answers : QueryImpl (TreeHash ByteArray (Digest width)) Id :=
    ⟨fun asked => (lastHash asked).getD fun _ => 0⟩
  let chooser := treeChoose a.library.interpretation profile width (slotsDraw a)
    (fun chunks => seeds (taggedLine a.library.interpretation root profile naturals claim
      ((submitted.1.data.toList, submitted.2.1), chunks))) otherwise
  have viewed : Ends ((NamedInteraction.over (taggedNames a profile hearer decision naturals claim)
        (Provider.Unsalted (TreePayload a.library.interpretation profile))).hearing
          (submitted.1.data.toList, submitted.2.1))
      ((treeProvider a.library.interpretation profile width).Compiles answers
        (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)
        (submitted.1.data.toList, submitted.2.1))
      (Speaking.said (m := Option) ⟨fun _ => none⟩
        (fun path type => some (chooser (Path.mapHeard (Heard.mapHandle
          ((treeProvider a.library.interpretation profile width).commitHandle answers)) path)
          type))
        (givenView a.library.interpretation <$>
          namesSpeaking a.library.interpretation profile length label
            (meaning a.library.interpretation speaker (naturals ++ List.range roles)
              [encode a.library.interpretation.carrier claim submitted.2.1,
                encode a.library.interpretation.carrier witness submitted.2.2.1])) []) := by
    obtain ⟨result, path, transcript, run, reached, ⟨rest, given⟩, compiles⟩ :=
      (perfect.chosen fun path => chooser (Path.mapHeard (Heard.mapHandle
        ((treeProvider a.library.interpretation profile width).commitHandle answers))
        path))
    rw [map_eq_bind_pure_comp, Speaking.said_bind, run]
    subst given
    exact Ends.some_iff.mpr ⟨transcript, reached, compiles answers⟩
  obtain ⟨⟨⟩, path, transcript, run, reached, output, accepted⟩ :=
    (Provider.speaking_ends (treeProvider a.library.interpretation profile width)
      (Provider.tree_opens _ _) answers (openingsAt label openings)
      (taggedNames a profile hearer decision naturals claim) _ ⟨fun _ => none⟩
      (submitted.1.data.toList, submitted.2.1) chooser viewed)
  obtain ⟨cells, accepting⟩ := holds seeds answers otherwise
    (fun cell seed held => by simp [seeds, held]) (fun asked digest held => by simp [answers, held])
    viewed path transcript run reached
  exact ⟨path, transcript, reached, cells, fun drawn => accepting drawn ⟨output, accepted⟩⟩

/-- **No player wins the game of completeness at the tree provider**, where every coin of every end
of the compiled interaction is drawn by the line's slots at every seed. -/
theorem tree_never
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) (Asked width)
      (Digest width))
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (valid : a.assembly.valid = true)
    (root : ByteArray) (profile : Nat) (label : OracleLabel) (length openings roles : Nat)
    (hearer decision speaker verify prove relation : Resolved) (naturals : List Nat)
    (claim witness : GroundTy)
    (law : TreeProverLaw a root profile label length openings roles hearer decision speaker verify
      prove naturals claim witness)
    (passes : ∀ tagged known, relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
        (leafHearing a profile hearer decision naturals claim tagged)
        (namesSpeaking a.library.interpretation profile length label
          (meaning a.library.interpretation speaker (naturals ++ List.range roles)
            [encode a.library.interpretation.carrier claim tagged.2,
              encode a.library.interpretation.carrier witness known]))
        (TreeCompiles a profile label openings hearer decision naturals claim tagged) 0)
    (drawn : ∀ tagged path transcript,
      ((treeCompiled a profile label openings hearer decision naturals claim).hearing
        tagged).advance path = some (.done transcript) →
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        ∀ seed, (slotsDraw a (Path.coinsSince before) type seed).isSome)
    (player : (a.model.complete verify prove relation naturals claim .bytes witness).Player) :
    (a.model.complete verify prove relation naturals claim .bytes witness).advantage player = 0 := by
  classical
  refine a.search_never valid _ ?_ player
  intro submitted lineCache hashCache won member
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure, support_bind,
    Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at member
  obtain ⟨⟨accepted, after⟩, inside, rfl⟩ := member
  by_cases related : relates a.library.interpretation relation naturals
    [encode a.library.interpretation.carrier claim submitted.2.1,
      encode a.library.interpretation.carrier witness submitted.2.2.1]
  · obtain ⟨lastLine, -, -, path, transcript, reached, -, accepting⟩ := tree_outcome a root profile label
      length openings roles hearer decision speaker verify prove relation naturals claim witness law
      passes submitted related lineCache hashCache _ inside (fun _ _ => 0)
    have yes : accepted = true := accepting fun before type value rest split =>
      drawn _ path transcript reached before type value rest split _
    simp [yes]
  · have unrelated : ¬ inRelation a.model.interpretation relation naturals claim witness
        submitted.2.1 submitted.2.2.1 := related
    simp [unrelated]

/-- **The goal of completeness of a scheme deployed at the tree provider over the line**, with
no error, from the law of the prover's code at the scheme's generated verifier and prover, a
bound with no error of the speaking group's program at the wire at names against the hearing at
leaf payloads of the claim's stage at tagged claims, at the claims and witnesses of the scheme's
relation, whose condition is that the program gives the transcript first and the transcript
compiles at every function of the tree's hash (`TreeCompiles`), and every coin of every end of
the compiled interaction drawn by the line's slots at every seed. The goal's error has a value
at every budget, and the advantage of every player is zero (`tree_never`). -/
theorem treeComplete
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) (Asked width)
      (Digest width))
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (valid : a.assembly.valid = true)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.completeness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    (bare : scheme.setupStage = none) (offline : scheme.deployment.coins ≠ .channel)
    {verify prove : Resolved} (generated : scheme.verifier v a.assembly.deployments = some verify)
    (proving : scheme.prover v a.assembly.deployments = some prove)
    {claim witness : GroundTy}
    (convention : scheme.proverInputs v a.assembly.deployments = some ⟨claim, .bytes, witness⟩)
    (root : ByteArray) (profile : Nat) (label : OracleLabel) (length openings roles : Nat)
    (hearer decision speaker : Resolved)
    (law : TreeProverLaw a root profile label length openings roles hearer decision speaker verify
      prove scheme.naturals claim witness)
    (passes : ∀ tagged known, relates a.library.interpretation scheme.relation scheme.naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
        (leafHearing a profile hearer decision scheme.naturals claim tagged)
        (namesSpeaking a.library.interpretation profile length label
          (meaning a.library.interpretation speaker (scheme.naturals ++ List.range roles)
            [encode a.library.interpretation.carrier claim tagged.2,
              encode a.library.interpretation.carrier witness known]))
        (TreeCompiles a profile label openings hearer decision scheme.naturals claim tagged) 0)
    (drawn : ∀ tagged path transcript,
      ((treeCompiled a profile label openings hearer decision scheme.naturals claim).hearing
        tagged).advance path = some (.done transcript) →
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        ∀ seed, (slotsDraw a (Path.coinsSince before) type seed).isSome)
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound) :
    GoalStatement a.assembly.deployments a.model scheme position := by
  refine ⟨completeness, by rw [property]; simp [Demonstrandum.property], fun budget =>
    ⟨_, by
      rw [unconstructed]
      exact completeness_of_generated a.model scheme generated proving bare offline convention
        budget,
      by rw [unconstructed]; simp, fun player _ => ⟨[], by rw [alone]; rfl,
        by rw [alone]; exact .nil, ?_⟩⟩⟩
  obtain ⟨bound, valued⟩ := stated budget
  refine ⟨bound, valued, ?_⟩
  show (a.model.complete verify prove scheme.relation scheme.naturals claim .bytes
    witness).advantage player ≤ bound
  rw [tree_never a valid root profile label length openings roles hearer decision speaker verify
    prove scheme.relation scheme.naturals claim witness law passes drawn player]
  exact zero_le

end

end QuodLibrary.Tree
