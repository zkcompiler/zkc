module

public import QuodLibrary.Tree.Speaks
public import Demonstrandum.Bridge.ProviderSearch
public import Demonstrandum.Bridge.Goal
public import Demonstrandum.Theory.Provider.Blocks

/-!
# The goal of completeness at the tree provider, with no error

A game of completeness is won where the honest run of a related claim does not accept. At a view
of an assembly of two services, the line's hash and the tree's hash, the law of the prover's code
(`TreeProverLaw`) and a record of perfect completeness at the ideal interaction of the stage at
tagged claims say what an outcome of the honest run leaves (`tree_outcome`): the caches that it
leaves complete to a table of seeds and a function of the tree's hash, at which, with the payloads
of each end of the record's prover apart and its queries within the openings of each label, the
compiled prover ends the compiled interaction with a path that it accepts
(`Provider.compile_spoken_passes`, at the tree provider's law of the prover's side,
`Provider.tree_opens`); the new cells of the line start blocks of that path, and the outcome
accepts where the slots draw every coin of it.

The coins of the compiled interaction are those of the hearing at leaf payloads, which a record
states: the opening phase draws none, and the hearing at names draws the same coins at commitments
and at payloads (`treeCompiled_permits`). So where that hearing draws coins of types that every
slot decodes, at most as many in a block as the line's capacity, every coin of every end of the
compiled interaction is drawn by the slots at every seed (`treeCompiled_drawn`).

Where every coin of every end of the compiled interaction is drawn by the slots at every seed, no
outcome rejects, and the advantage of every player is zero where the referee never says the player
won from the state of any pair of caches (`ProviderTable.search_never`): `tree_never`. The goal of
a scheme with no error (`treeComplete`) is that, at the scheme's generated verifier and prover.
The goal where a slot can miss a coin is not stated: it will read what the law says of the new
cells of the line.

The record is at the interaction at names, read with any output of the view and any relation of
outputs; the goal reads only that its decision accepts.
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

/-- **What an outcome of the honest run at a related tagged claim leaves**: the state of a later
pair of caches, and at their completion by a fallback seed and a fallback digest, the path with
which the compiled prover ends the compiled interaction against the line's chooser at the cells of
the line at the root. Every cell of the line that the later cache holds and the first did not is
the cell of the chunks before a coin of that path that starts a block, and the outcome accepts
where the completion's seed at the cell of each coin of the path draws that coin. -/
theorem tree_outcome
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) (Asked width)
      (Digest width))
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (root : ByteArray) (profile : Nat) (label : OracleLabel) (length openings roles : Nat)
    (hearer decision speaker verify prove relation : Resolved) (naturals : List Nat)
    (claim witness : GroundTy)
    (law : TreeProverLaw a root profile label length openings roles hearer decision speaker verify
      prove naturals claim witness)
    (output : List UInt8 × El a.library.interpretation.carrier claim →
      Val a.library.interpretation.carrier → Val a.library.interpretation.carrier)
    {OutputWitness : Type} (relationOut : Val a.library.interpretation.carrier → OutputWitness → Prop)
    (complete : Complete (NamedInteraction.ideal (taggedNames a profile hearer decision naturals claim)
        (fun _ => Unit) (treeProvider a.library.interpretation profile width).read)
      (fun tagged transcript => output tagged transcript.1)
      (fun tagged (known : El a.library.interpretation.carrier witness) =>
        relates a.library.interpretation relation naturals
          [encode a.library.interpretation.carrier claim tagged.2,
            encode a.library.interpretation.carrier witness known])
      relationOut 0)
    (tie : ∀ tagged known, relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      TreeSpeaksAs a.library.interpretation profile length label
        (meaning a.library.interpretation speaker (naturals ++ List.range roles)
          [encode a.library.interpretation.carrier claim tagged.2,
            encode a.library.interpretation.carrier witness known])
        (leafHearing a profile hearer decision naturals claim tagged) (complete.speak tagged known))
    (apart : ∀ (answers : QueryImpl (TreeHash ByteArray (Digest width)) Id) tagged known,
      relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      ∀ path transcript, Path.SaidFrom (complete.speak tagged known) [] path →
      ((NamedInteraction.over (taggedNames a profile hearer decision naturals claim)
        (Provider.Unsalted (TreePayload a.library.interpretation profile))).hearing tagged).advance
          path = some (.done transcript) →
      ∀ first ∈ Provider.payloadsOf transcript.2, ∀ second ∈ Provider.payloadsOf transcript.2,
        (treeProvider a.library.interpretation profile width).handleOf answers first =
          (treeProvider a.library.interpretation profile width).handleOf answers second →
        first = second)
    (within : ∀ tagged known,
      relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      ∀ path transcript, Path.SaidFrom (complete.speak tagged known) [] path →
      ((NamedInteraction.over (taggedNames a profile hearer decision naturals claim)
        (Provider.Unsalted (TreePayload a.library.interpretation profile))).hearing tagged).advance
          path = some (.done transcript) →
      ∀ other, ((treeProvider a.library.interpretation profile width).askedAt
        (taggedNames a profile hearer decision naturals claim) tagged transcript).countP
          (fun query => decide (query.1.1 = other)) ≤ openingsAt label openings other)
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
  obtain ⟨lastLine, lastHash, same, holds⟩ := law.runs submitted
    (complete.speak (submitted.1.data.toList, submitted.2.1) submitted.2.2.1)
    (tie (submitted.1.data.toList, submitted.2.1) submitted.2.2.1 related) lineCache hashCache
    ended member
  refine ⟨lastLine, lastHash, same, ?_⟩
  let otherwise : CompiledPath a.library.interpretation width → (type : CoinTypeOf v) →
      CoinOf a.library.interpretation type := fun _ _ => Classical.ofNonempty
  let seeds : ByteArray → QuodLibrary.Transport.Seed lineWidth lineCapacity :=
    fun cell => (lastLine cell).getD fallback
  let answers : QueryImpl (TreeHash ByteArray (Digest width)) Id :=
    ⟨fun asked => (lastHash asked).getD fun _ => 0⟩
  have passes := Provider.compile_spoken_passes
    (treeProvider a.library.interpretation profile width) (Provider.tree_opens _ _) answers
    (openingsAt label openings) (taggedNames a profile hearer decision naturals claim)
    (output := output)
    (relationIn := fun tagged (known : El a.library.interpretation.carrier witness) =>
      relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known])
    (relationOut := relationOut) complete (claim := (submitted.1.data.toList, submitted.2.1))
    (witness := submitted.2.2.1) related (apart answers _ _ related) (within _ _ related)
    (treeChoose a.library.interpretation profile width (slotsDraw a)
      (fun chunks => seeds (taggedLine a.library.interpretation root profile naturals claim
        ((submitted.1.data.toList, submitted.2.1), chunks))) otherwise)
  revert passes
  rcases spoken : Hearing.spokenPath _ _ _ [] with _ | ⟨path, transcript⟩
  · exact False.elim
  intro passed
  obtain ⟨own, along, reached, -, -⟩ := Hearing.spokenPath_reaches _ _ _ [] path transcript spoken
  rw [List.nil_append] at along
  subst along
  obtain ⟨cells, accepting⟩ := holds seeds answers otherwise
    (fun cell seed held => by simp [seeds, held]) (fun asked digest held => by simp [answers, held])
    path transcript spoken
  exact ⟨path, transcript, reached, cells, fun drawn => accepting drawn ⟨_, passed.1⟩⟩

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
    (output : List UInt8 × El a.library.interpretation.carrier claim →
      Val a.library.interpretation.carrier → Val a.library.interpretation.carrier)
    {OutputWitness : Type} (relationOut : Val a.library.interpretation.carrier → OutputWitness → Prop)
    (complete : Complete (NamedInteraction.ideal (taggedNames a profile hearer decision naturals claim)
        (fun _ => Unit) (treeProvider a.library.interpretation profile width).read)
      (fun tagged transcript => output tagged transcript.1)
      (fun tagged (known : El a.library.interpretation.carrier witness) =>
        relates a.library.interpretation relation naturals
          [encode a.library.interpretation.carrier claim tagged.2,
            encode a.library.interpretation.carrier witness known])
      relationOut 0)
    (tie : ∀ tagged known, relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      TreeSpeaksAs a.library.interpretation profile length label
        (meaning a.library.interpretation speaker (naturals ++ List.range roles)
          [encode a.library.interpretation.carrier claim tagged.2,
            encode a.library.interpretation.carrier witness known])
        (leafHearing a profile hearer decision naturals claim tagged) (complete.speak tagged known))
    (apart : ∀ (answers : QueryImpl (TreeHash ByteArray (Digest width)) Id) tagged known,
      relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      ∀ path transcript, Path.SaidFrom (complete.speak tagged known) [] path →
      ((NamedInteraction.over (taggedNames a profile hearer decision naturals claim)
        (Provider.Unsalted (TreePayload a.library.interpretation profile))).hearing tagged).advance
          path = some (.done transcript) →
      ∀ first ∈ Provider.payloadsOf transcript.2, ∀ second ∈ Provider.payloadsOf transcript.2,
        (treeProvider a.library.interpretation profile width).handleOf answers first =
          (treeProvider a.library.interpretation profile width).handleOf answers second →
        first = second)
    (within : ∀ tagged known,
      relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      ∀ path transcript, Path.SaidFrom (complete.speak tagged known) [] path →
      ((NamedInteraction.over (taggedNames a profile hearer decision naturals claim)
        (Provider.Unsalted (TreePayload a.library.interpretation profile))).hearing tagged).advance
          path = some (.done transcript) →
      ∀ other, ((treeProvider a.library.interpretation profile width).askedAt
        (taggedNames a profile hearer decision naturals claim) tagged transcript).countP
          (fun query => decide (query.1.1 = other)) ≤ openingsAt label openings other)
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
      output relationOut complete tie apart within submitted related lineCache hashCache _ inside
      (fun _ _ => 0)
    have yes : accepted = true := accepting fun before type value rest split =>
      drawn _ path transcript reached before type value rest split _
    simp [yes]
  · have unrelated : ¬ inRelation a.model.interpretation relation naturals claim witness
        submitted.2.1 submitted.2.2.1 := related
    simp [unrelated]

/-- **The goal of completeness of a scheme deployed at the tree provider over the line**, with
no error, from the law of the prover's code at the scheme's generated verifier and prover, a
record of perfect completeness at the ideal interaction of the claim's stage at tagged claims,
with the scheme's relation, the tie of its speaking group's program to the record's prover, the
payloads of each end apart at every function of the tree's hash, the queries of each end within
the openings of each label, and every coin of every end of the compiled interaction drawn by the
line's slots at every seed. The goal's error has a value at every budget, and the advantage of
every player is zero (`tree_never`). -/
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
    (output : List UInt8 × El a.library.interpretation.carrier claim →
      Val a.library.interpretation.carrier → Val a.library.interpretation.carrier)
    {OutputWitness : Type} (relationOut : Val a.library.interpretation.carrier → OutputWitness → Prop)
    (complete : Complete (NamedInteraction.ideal
        (taggedNames a profile hearer decision scheme.naturals claim) (fun _ => Unit)
        (treeProvider a.library.interpretation profile width).read)
      (fun tagged transcript => output tagged transcript.1)
      (fun tagged (known : El a.library.interpretation.carrier witness) =>
        relates a.library.interpretation scheme.relation scheme.naturals
          [encode a.library.interpretation.carrier claim tagged.2,
            encode a.library.interpretation.carrier witness known])
      relationOut 0)
    (tie : ∀ tagged known, relates a.library.interpretation scheme.relation scheme.naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      TreeSpeaksAs a.library.interpretation profile length label
        (meaning a.library.interpretation speaker (scheme.naturals ++ List.range roles)
          [encode a.library.interpretation.carrier claim tagged.2,
            encode a.library.interpretation.carrier witness known])
        (leafHearing a profile hearer decision scheme.naturals claim tagged)
        (complete.speak tagged known))
    (apart : ∀ (answers : QueryImpl (TreeHash ByteArray (Digest width)) Id) tagged known,
      relates a.library.interpretation scheme.relation scheme.naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      ∀ path transcript, Path.SaidFrom (complete.speak tagged known) [] path →
      ((NamedInteraction.over (taggedNames a profile hearer decision scheme.naturals claim)
        (Provider.Unsalted (TreePayload a.library.interpretation profile))).hearing tagged).advance
          path = some (.done transcript) →
      ∀ first ∈ Provider.payloadsOf transcript.2, ∀ second ∈ Provider.payloadsOf transcript.2,
        (treeProvider a.library.interpretation profile width).handleOf answers first =
          (treeProvider a.library.interpretation profile width).handleOf answers second →
        first = second)
    (within : ∀ tagged known,
      relates a.library.interpretation scheme.relation scheme.naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      ∀ path transcript, Path.SaidFrom (complete.speak tagged known) [] path →
      ((NamedInteraction.over (taggedNames a profile hearer decision scheme.naturals claim)
        (Provider.Unsalted (TreePayload a.library.interpretation profile))).hearing tagged).advance
          path = some (.done transcript) →
      ∀ other, ((treeProvider a.library.interpretation profile width).askedAt
        (taggedNames a profile hearer decision scheme.naturals claim) tagged transcript).countP
          (fun query => decide (query.1.1 = other)) ≤ openingsAt label openings other)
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
    prove scheme.relation scheme.naturals claim witness law output relationOut complete tie apart
    within drawn player]
  exact zero_le

end

end QuodLibrary.Tree
