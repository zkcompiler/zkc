module

public import QuodLibrary.Provider.Prover.Speaks
public import Demonstrandum.Bridge.Provider.Search
public import Demonstrandum.Bridge.Goal.Route
public import Demonstrandum.Theory.Provider.Blocks

/-!
# The completeness of a scheme deployed at a provider, from the law of acceptance

A scheme deployed over the line at the provider of a commitment over a hash meets its goal of
completeness with no error where its author has the ideal bound at names: the program of its
speaking group, read at the wire at names (`namesSpeaking`), passes the hearing at payloads at a
transcript that compiles. The proof is once for every commitment. It reads two facts of a
commitment: the law of its opener in the theory (`Hashed.Opener.Opens`, which gives the law of
the provider's prover by `Hashed.Checking.provider_opens`), and the law of acceptance of its
code (`ProverAccepts`).

At a related claim the compiled prover ends, at every function of the hash, at a transcript that
the compiled interaction accepts (`Provider.speaking_ends`); the line's slots draw every coin of
that end (`hashedCompiled_drawn`); so the law of acceptance gives every outcome of the honest
run (`proverOutcome`), no player wins the game (`proverNever`), and the goal holds with no error
(`hashedComplete`).

SKELETON: real, over the law of acceptance as a hypothesis.
-/

namespace QuodLibrary.Provider

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

section Never

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [DecidableEq D] [SampleableType D]

omit [DecidableEq D] in
/-- **An outcome of the honest run at a related tagged claim accepts**, at a commitment whose
provider's prover keeps its law (`Provider.Opens`) and whose code keeps the law of acceptance: where
the speaking group's program at names passes the hearing at payloads at a transcript that compiles,
with no chance of failure, and the line's slots draw every coin of every end of the compiled
interaction, the compiled prover ends at an accepted transcript at every function of the hash
(`Provider.speaking_ends`), so the law gives the outcome. -/
theorem proverOutcome
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D)
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    {Payload : OracleLabel → Type}
    (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload)
    (opener : Hashed.Opener A D (List UInt8) OracleLabel Payload)
    (opens : (hashedProvider a C opener).Opens)
    (label : OracleLabel) (payloadOf : Val a.library.interpretation.carrier → Payload label)
    (chunkOf : D → List UInt8)
    (root : ByteArray) (profile : Nat) (most : OracleLabel → Nat) (roles : Nat)
    (hearer decision speaker verify prove relation : Resolved) (naturals : List Nat)
    (claim witness : GroundTy)
    (law : ProverAccepts a C opener label payloadOf chunkOf root profile most roles hearer
      decision speaker verify prove naturals claim witness)
    (passes : ∀ tagged known, relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
        (payloadHearing a C profile hearer decision naturals claim tagged)
        (namesSpeaking a.library.interpretation profile label payloadOf
          (meaning a.library.interpretation speaker (naturals ++ List.range roles)
            [encode a.library.interpretation.carrier claim tagged.2,
              encode a.library.interpretation.carrier witness known]))
        (HashedCompiles a C opener profile most hearer decision naturals claim tagged) 0)
    (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, witness])
    (related : relates a.library.interpretation relation naturals
      [encode a.library.interpretation.carrier claim submitted.2.1,
        encode a.library.interpretation.carrier witness submitted.2.2.1])
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache)
    (hashCache : (A →ₒ D).QueryCache)
    (ended : Bool × a.model.world.State)
    (member : ended ∈ support ((a.model.honest verify prove naturals .bytes
        [encode a.model.interpretation.carrier .bytes submitted.1,
          encode a.model.interpretation.carrier claim submitted.2.1]
        (encode a.model.interpretation.carrier witness submitted.2.2.1)).run
          (a.state lineCache hashCache))) :
    ∃ (seeds : ByteArray → QuodLibrary.Transport.Seed lineWidth lineCapacity),
      ∃ path transcript,
      ((hashedCompiled a C opener most profile hearer decision naturals claim).hearing
        (submitted.1.data.toList, submitted.2.1)).advance path = some (.done transcript) ∧
      ((∀ before type value rest, path = before ++ .coin type value :: rest →
          (lineDraw a (Path.coinsSince before) type
            (seeds (taggedLine a.library.interpretation root profile naturals claim
              ((submitted.1.data.toList, submitted.2.1),
                compiledChunks a.library.interpretation chunkOf before)))).isSome) →
        ended.1 = true) := by
  classical
  have perfect := passes (submitted.1.data.toList, submitted.2.1) submitted.2.2.1 related
  have gives : ∀ (choose : PayloadPath a.library.interpretation Payload →
      (type : CoinTypeOf v) → CoinOf a.library.interpretation type) result path transcript,
      Speaking.said (m := Option) ⟨fun _ => none⟩ (fun before type => some (choose before type))
        (namesSpeaking a.library.interpretation profile label payloadOf
          (meaning a.library.interpretation speaker (naturals ++ List.range roles)
            [encode a.library.interpretation.carrier claim submitted.2.1,
              encode a.library.interpretation.carrier witness submitted.2.2.1])) [] =
        some (result, path) →
      (payloadHearing a C profile hearer decision naturals claim
        (submitted.1.data.toList, submitted.2.1)).advance path = some (.done transcript) →
      ∃ rest, result = .tuple (transcript.1 :: rest) := by
    intro choose result path transcript run reached
    obtain ⟨other, reachedOther, given, -⟩ := Ends.some_iff.mp (run ▸ perfect.chosen choose)
    have alike : other = transcript := by
      have both := reachedOther.symm.trans reached
      simpa using both
    exact alike ▸ given
  obtain ⟨seeds, answers, otherwise, holds⟩ :=
    law.runs submitted gives lineCache hashCache ended member
  let chooser := lineChoose a.library.interpretation chunkOf (lineDraw a)
    (fun chunks => seeds (taggedLine a.library.interpretation root profile naturals claim
      ((submitted.1.data.toList, submitted.2.1), chunks))) otherwise
  have viewed : Ends ((NamedInteraction.over (taggedNames a profile hearer decision naturals claim)
        (Provider.Unsalted Payload)).hearing (submitted.1.data.toList, submitted.2.1))
      ((hashedProvider a C opener).Compiles most
        (taggedNames a profile hearer decision naturals claim)
        (submitted.1.data.toList, submitted.2.1))
      (Speaking.said (m := Option) ⟨fun _ => none⟩
        (fun path type => some (chooser (Path.mapHeard (Heard.mapHandle
          ((hashedProvider a C opener).commitHandle answers)) path) type))
        (givenView a.library.interpretation <$>
          namesSpeaking a.library.interpretation profile label payloadOf
            (meaning a.library.interpretation speaker (naturals ++ List.range roles)
              [encode a.library.interpretation.carrier claim submitted.2.1,
                encode a.library.interpretation.carrier witness submitted.2.2.1])) []) := by
    obtain ⟨result, path, transcript, run, reached, ⟨rest, given⟩, compiles⟩ :=
      (perfect.chosen fun path => chooser (Path.mapHeard (Heard.mapHandle
        ((hashedProvider a C opener).commitHandle answers)) path))
    rw [map_eq_bind_pure_comp, Speaking.said_bind, run]
    subst given
    exact Ends.some_iff.mpr ⟨transcript, reached, compiles⟩
  obtain ⟨⟨⟩, path, transcript, run, reached, output, accepted⟩ :=
    (Provider.speaking_ends (hashedProvider a C opener) opens answers most
      (taggedNames a profile hearer decision naturals claim) _ ⟨fun _ => none⟩
      (submitted.1.data.toList, submitted.2.1) chooser viewed)
  exact ⟨seeds, path, transcript, reached,
    fun drawn => holds viewed path transcript run reached drawn ⟨output, accepted⟩⟩

omit [DecidableEq D] in
/-- **No player wins the game of completeness at the provider of a commitment over a hash**, under
the same conditions: every outcome of the honest run at a related claim accepts (`proverOutcome`),
so the search of the game finds nothing. -/
theorem proverNever
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D)
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (valid : a.assembly.valid = true)
    {Payload : OracleLabel → Type}
    (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload)
    (opener : Hashed.Opener A D (List UInt8) OracleLabel Payload)
    (opens : (hashedProvider a C opener).Opens)
    (label : OracleLabel) (payloadOf : Val a.library.interpretation.carrier → Payload label)
    (chunkOf : D → List UInt8)
    (root : ByteArray) (profile : Nat) (most : OracleLabel → Nat) (roles : Nat)
    (hearer decision speaker verify prove relation : Resolved) (naturals : List Nat)
    (claim witness : GroundTy)
    (law : ProverAccepts a C opener label payloadOf chunkOf root profile most roles hearer
      decision speaker verify prove naturals claim witness)
    (passes : ∀ tagged known, relates a.library.interpretation relation naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
        (payloadHearing a C profile hearer decision naturals claim tagged)
        (namesSpeaking a.library.interpretation profile label payloadOf
          (meaning a.library.interpretation speaker (naturals ++ List.range roles)
            [encode a.library.interpretation.carrier claim tagged.2,
              encode a.library.interpretation.carrier witness known]))
        (HashedCompiles a C opener profile most hearer decision naturals claim tagged) 0)
    (drawn : ∀ tagged path transcript,
      ((hashedCompiled a C opener most profile hearer decision naturals claim).hearing
        tagged).advance path = some (.done transcript) →
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        ∀ seed, (lineDraw a (Path.coinsSince before) type seed).isSome)
    (player : (a.model.complete verify prove relation naturals claim .bytes witness).Player) :
    (a.model.complete verify prove relation naturals claim .bytes witness).advantage player =
      0 := by
  classical
  refine a.search_never valid _ ?_ player
  intro submitted lineCache hashCache won member
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure, support_bind,
    Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at member
  obtain ⟨⟨accepted, after⟩, inside, rfl⟩ := member
  by_cases related : relates a.library.interpretation relation naturals
    [encode a.library.interpretation.carrier claim submitted.2.1,
      encode a.library.interpretation.carrier witness submitted.2.2.1]
  · obtain ⟨seeds, path, transcript, reached, accepting⟩ := proverOutcome a C opener opens label
      payloadOf chunkOf root profile most roles hearer decision speaker verify prove relation
      naturals claim witness law passes submitted related lineCache hashCache _ inside
    have yes : accepted = true := accepting fun before type value rest split =>
      drawn _ path transcript reached before type value rest split _
    simp [yes]
  · have unrelated : ¬ inRelation a.model.interpretation relation naturals claim witness
        submitted.2.1 submitted.2.2.1 := related
    simp [unrelated]

end Never

section Coins

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [DecidableEq D] [SampleableType D]

omit [DecidableEq A] [DecidableEq D] [SampleableType D] in
/-- **The compiled hearing draws the coins of the hearing at payloads**: where the line's slots
permit the hearing at payloads they permit the compiled hearing, since the opening phase of a
provider over a hash draws no coin. -/
theorem hashedCompiled_permits
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D)
    {Payload : OracleLabel → Type} [∀ label, Inhabited (Payload label)]
    (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload)
    (opener : Hashed.Opener A D (List UInt8) OracleLabel Payload)
    (profile : Nat) (most : OracleLabel → Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy)
    (tagged : List UInt8 × El a.library.interpretation.carrier claim)
    {ok : CoinTypeOf v → Prop} {coins : Nat}
    (permits : (payloadHearing a C profile hearer decision naturals claim tagged).permitsWithin
      ok coins coins) :
    ((hashedCompiled a C opener most profile hearer decision naturals claim).hearing
      tagged).permitsWithin ok coins coins := by
  unfold hashedCompiled Provider.compile
  dsimp only
  exact Hearing.permitsWithin_bind (fun _ => Hearing.permitsWithin_map _ _
      (Hearing.permitsWithin_of_blocksAtMost_zero _
        (Hearing.reading_blocksAtMost_zero _ _ (hearEach_blocksAtMost_zero _)))) _
    (Hearing.positioned_permitsWithin (First := Provider.Unsalted Payload)
      (Second := fun _ => D) _ [] [] rfl permits)

omit [DecidableEq A] [DecidableEq D] [SampleableType D] in
/-- **Every coin of every end of the compiled interaction is drawn by the line's slots at every
seed**, where the slots permit the hearing at payloads. -/
theorem hashedCompiled_drawn
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D)
    {Payload : OracleLabel → Type} [∀ label, Inhabited (Payload label)]
    (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload)
    (opener : Hashed.Opener A D (List UInt8) OracleLabel Payload)
    (profile : Nat) (most : OracleLabel → Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy)
    (permits : ∀ tagged, (payloadHearing a C profile hearer decision naturals claim
      tagged).permits
        (fun type => slotSupports a.library.interpretation lineWidth type = true) lineCapacity) :
    ∀ tagged path transcript,
      ((hashedCompiled a C opener most profile hearer decision naturals claim).hearing
        tagged).advance path = some (.done transcript) →
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        ∀ seed, (lineDraw a (Path.coinsSince before) type seed).isSome := by
  intro tagged path transcript reached before type value rest split seed
  subst split
  exact Hearing.slotDraw_isSome a.library.interpretation
    (hashedCompiled_permits a C opener profile most hearer decision naturals claim tagged
      (permits tagged)) reached seed

omit [DecidableEq D] in
/-- **The goal of completeness of a scheme deployed at the provider of a commitment over a hash**,
over the line, with no error: at an opener that keeps its law (`Hashed.Opener.Opens`) and code that
keeps the law of acceptance, where the speaking group's program at names passes the hearing at
payloads at a transcript that compiles and the line's slots permit that hearing. -/
theorem hashedComplete
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D)
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (valid : a.assembly.valid = true)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.completeness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify prove : Resolved} {claim witness : GroundTy}
    (programs : scheme.GeneratedProver v a.assembly.deployments verify prove
      ⟨claim, .bytes, witness⟩)
    {Payload : OracleLabel → Type} [∀ label, Inhabited (Payload label)]
    (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload)
    (opener : Hashed.Opener A D (List UInt8) OracleLabel Payload)
    (opens : opener.Opens C)
    (label : OracleLabel) (payloadOf : Val a.library.interpretation.carrier → Payload label)
    (chunkOf : D → List UInt8)
    (root : ByteArray) (profile : Nat) (most : OracleLabel → Nat) (roles : Nat)
    (hearer decision speaker : Resolved)
    (law : ProverAccepts a C opener label payloadOf chunkOf root profile most roles hearer
      decision speaker verify prove scheme.naturals claim witness)
    (passes : ∀ tagged known, relates a.library.interpretation scheme.relation scheme.naturals
        [encode a.library.interpretation.carrier claim tagged.2,
          encode a.library.interpretation.carrier witness known] →
      FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
        (payloadHearing a C profile hearer decision scheme.naturals claim tagged)
        (namesSpeaking a.library.interpretation profile label payloadOf
          (meaning a.library.interpretation speaker (scheme.naturals ++ List.range roles)
            [encode a.library.interpretation.carrier claim tagged.2,
              encode a.library.interpretation.carrier witness known]))
        (HashedCompiles a C opener profile most hearer decision scheme.naturals claim tagged) 0)
    (permits : ∀ tagged, (payloadHearing a C profile hearer decision scheme.naturals claim
      tagged).permits
        (fun type => slotSupports a.library.interpretation lineWidth type = true) lineCapacity)
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound) :
    GoalStatement a.assembly.deployments a.model scheme position := by
  refine ⟨completeness, by rw [property]; simp [Demonstrandum.property], fun budget =>
    ⟨_, by
      rw [unconstructed]
      exact completeness_of_generated a.model scheme programs.generated programs.proving
        programs.bare programs.offline programs.convention budget,
      by rw [unconstructed]; simp, fun player _ => ⟨[], by rw [alone]; rfl,
        by rw [alone]; exact .nil, ?_⟩⟩⟩
  obtain ⟨bound, valued⟩ := stated budget
  refine ⟨bound, valued, ?_⟩
  show (a.model.complete verify prove scheme.relation scheme.naturals claim .bytes
    witness).advantage player ≤ bound
  rw [proverNever a valid C opener (C.provider_opens opener opens) label payloadOf chunkOf root
    profile most roles hearer decision speaker verify prove scheme.relation scheme.naturals claim
    witness law passes
    (hashedCompiled_drawn a C opener profile most hearer decision scheme.naturals claim permits)
    player]
  exact zero_le

end Coins

end

end QuodLibrary.Provider
