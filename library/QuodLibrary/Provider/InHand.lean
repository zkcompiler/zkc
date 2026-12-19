module

public import QuodLibrary.Provider.Compiled
public import QuodLibrary.Provider.Line
public import QuodLibrary.Provider.Verdict

/-!
# The verifier in hand as the line's process and then the checks

The verifier in hand of a provider is the wrapper of the provider around the line's verifier
and the commitment's check (`providerInHand`). This module says what it means, as an equation
of processes and at acceptance in a world of two services.

**The equation** (`providerInHand_process`): the run of the verifier in hand on a tag, a claim
and the bytes of a proof is the line's process (`QuodLibrary.Transport.lineProcess`) at the
root of the verifier in hand, with the hearing under the receipt as its hearing program and the
decision under the answers as its decision, and then the code that follows the decision
(`checkedAfter`), run on what the decision gave. It takes an installation of the line's unit,
that the interpretation's vocabulary holds the vocabulary of the decision's code, and naturals
and a claim of the stage's; nothing is asked of the hearer or the decision. The line's verifier
(`inHandLine`) and the environment of the verifier in hand (`inHandEnvironment`) are named for
the statement.

**At what the hearing gave** (`CommitmentShare.decided_checked`), a transcript with a typed
state written, the decision under the answers and the code that follows it are the stage's
decision with its queries answered from the state, and then the walk of the checks of the
state.

**At a table of two services** (`providerInHand_accepts`), whose first service is the line's
hash and whose library supplies the line's unit, the run of the verifier in hand in the model's
world accepts as the hearing under the receipt replayed over the chunks of the proof at the
line's random function, and then the decision under the answers and the code that follows it,
run in the model's world from the caches that the replay leaves. It takes that the hearing
under the receipt asks only `receive` and `coin`.

SKELETON: real. Owed and not stated here: that the hearing under the receipt asks only
`receive` and `coin` and gives a transcript with a typed state written, from the hearer's
check; what the answers at that state and the walk of its checks read as in the theory; and
that the interpretation's vocabulary holds the vocabulary of the decision's code, from the
check of the verifier in hand. Each is a part of the law of a provider's code
(`QuodLibrary.Provider.providerCodeLaw`).
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp QuodLibrary.Transport

public section

/-! ## The run of the wrapper's code -/

section Law

variable {v : Vocabulary} {I : Interpretation v}
  (environment : Environment I) (naturals : List Nat)

/-- **The run of the wrapper's code** is the line's verifier, its first slot, at the tag, the
claim and the proof, and then the code that follows the decision. -/
theorem providerVerifierCode_run (line : Meaning I)
    (first : environment.slots[0]? = some line) (count : Nat)
    (counted : naturals.length = count) (output com opening : Ty)
    (statics : List Size) (handles openings : Nat) (tag claim proof : Val I.carrier) :
    (providerVerifierCode count output com opening statics handles openings tag claim
        proof).run I environment naturals [] =
      line naturals [tag, claim, proof] >>= fun decided =>
        (checkedAfter output com opening statics handles openings decided).run I environment
          naturals [] := by
  subst counted
  unfold providerVerifierCode
  rw [Code.run_call, callAt_known environment naturals [] 0 _ _ line naturals first
    (sized_parameters naturals)]

end Law

/-! ## The equation of the verifier in hand -/

section InHand

variable {v : Vocabulary} {I : Interpretation v} {lineWidth lineCapacity : Nat}
  (code : CommitmentCode)

/-- The line's verifier that the verifier in hand is the wrapper of. -/
@[expose] def inHandLine (purpose : List UInt8)
    (profile lineWidth lineCapacity handles openings : Nat) (signature : DescriptionSignature)
    (hearer decision : Resolved) (kind : KindDecl) (item : Ty)
    (length : Nat) : Resolved :=
  lineInstance
    (providerRoot code purpose profile lineWidth lineCapacity handles openings signature hearer
      decision kind item length) profile lineWidth lineCapacity
    (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
      (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
      openings)
    (decidingUnder code (Deployment.codeVocabulary decision) signature decision
      (answersOf code (Deployment.codeVocabulary decision) handles openings kind item length)
      handles openings)
    signature.naturals
    [signature.claim, heardType signature.transcript (stateOf code handles openings),
      decidedType signature.output (stateOf code handles openings)] []

/-- The environment of the verifier in hand: the line's verifier and the commitment's check. -/
@[expose] def inHandEnvironment (I : Interpretation v) (purpose : List UInt8)
    (profile lineWidth lineCapacity handles openings : Nat) (signature : DescriptionSignature)
    (hearer decision : Resolved) (kind : KindDecl) (item : Ty) (length : Nat) : Environment I :=
  ⟨[], meanings I [] [(inHandLine code purpose profile lineWidth lineCapacity handles openings
    signature hearer decision kind item length, []), (code.check, [])], packageMeanings I [] []⟩

/-- **The verifier in hand is the line's process and then the checks.** An equation of
processes, with no hypothesis on the hearer or the decision: the run of the verifier in hand on
a tag, a claim and the bytes of a proof is the line's process at the root of the verifier in
hand and the input of the tag and the claim, with the hearing under the receipt as its hearing
program and the decision under the answers as its decision, and then the code that follows the
decision, run on what the decision gave in the environment of the verifier in hand. -/
theorem providerInHand_process (install : LineInstallation I lineWidth lineCapacity)
    (purpose : List UInt8) (profile handles openings : Nat) (signature : DescriptionSignature)
    (hearer decision : Resolved) (kind : KindDecl) (item : Ty) (length : Nat)
    (verify : Resolved)
    (built : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (held : v.holds (Deployment.codeVocabulary decision) = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : claim = signature.claim.eval naturals [] [])
    (given : ElAll I.carrier [.bytes, claim, .bytes]) :
    meaning I verify naturals (encodeAll I.carrier _ given) =
      lineProcess I profile install.admitted
          (providerRoot code purpose profile lineWidth lineCapacity handles openings signature
            hearer decision kind item length).data.toList
          (lineInput I profile naturals claim given.1 given.2.1)
          (meaning I (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
            (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
            openings) naturals [encode I.carrier claim given.2.1])
          (fun transcript => meaning I
            (decidingUnder code (Deployment.codeVocabulary decision) signature decision
              (answersOf code (Deployment.codeVocabulary decision) handles openings kind item
                length) handles openings)
            naturals [encode I.carrier claim given.2.1, transcript])
          given.2.2.1.data.toList >>= fun decided =>
        (checkedAfter signature.output code.com code.opening code.statics handles openings
          decided).run I
          (inHandEnvironment code I purpose profile lineWidth lineCapacity handles openings
            signature hearer decision kind item length) naturals [] := by
  rw [providerInHand_root] at built
  obtain rfl := Option.some.inj built
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, List.map_nil, eval,
    providerVerifier, held, counted, List.length_cons, List.length_nil, beq_self_eq_true,
    Bool.and_self]
  refine (providerVerifier_run I _ naturals [] (Deployment.codeVocabulary decision)
    signature.naturals signature.claim signature.output
    (inHandLine code purpose profile lineWidth lineCapacity handles openings signature hearer
      decision kind item length).signature
    code.check.signature code.com code.opening code.statics handles openings _ _ _).trans ?_
  refine (providerVerifierCode_run _ naturals (meaning I (inHandLine code purpose profile
    lineWidth lineCapacity handles openings signature hearer decision kind item length)) rfl
    signature.naturals counted _ _ _ _ _ _ _ _ _).trans ?_
  have line := lineInstance_process install
    (providerRoot code purpose profile lineWidth lineCapacity handles openings signature hearer
      decision kind item length) profile
    (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
      (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
      openings)
    (decidingUnder code (Deployment.codeVocabulary decision) signature decision
      (answersOf code (Deployment.codeVocabulary decision) handles openings kind item length)
      handles openings)
    naturals signature.claim (heardType signature.transcript (stateOf code handles openings))
    (decidedType signature.output (stateOf code handles openings)) [] claim typed given
  rw [counted] at line
  exact congrArg (· >>= _) line

end InHand

/-! ## At what the hearing gave -/

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [DecidableEq D] [SampleableType D]
  {a : ProviderTable v X Seed A D} {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The decision and what follows it, at what the hearing gave**, a transcript with a typed
state written: the decision under the answers and then the code that follows it, in an
environment whose second slot is the commitment's check, are the stage's decision with its
queries answered from the state, and then the theory's check of each opening of each handle
made, with the decision's output. It is what the verdict after the hearing is there
(`CommitmentShare.verdict_meaning`). -/
theorem CommitmentShare.decided_checked {kind : KindDecl}
    (share : CommitmentShare a code C label) (vocabulary : Vocabulary)
    (signature : DescriptionSignature) (decision : Resolved) (handles openings : Nat)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (held : v.holds vocabulary = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals)
    {handler : QueryImpl.Stateful (Demonstrandum.signature a.library.interpretation)
      (Demonstrandum.operations a.library.interpretation)
      (Val a.library.interpretation.carrier)}
    (installed : packageMeaning a.library.interpretation
      (answersOf code vocabulary handles openings kind item length) [] [] = .ok handler)
    (first : Resolved × List Size) (claim said : Val a.library.interpretation.carrier)
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings)) :
    (meaning a.library.interpretation
        (decidingUnder code vocabulary signature decision
          (answersOf code vocabulary handles openings kind item length) handles openings)
        naturals [claim, .tuple [said, encode a.library.interpretation.carrier _ state]] >>=
      fun decided =>
        (checkedAfter signature.output code.com code.opening code.statics handles openings
          decided).run a.library.interpretation
          ⟨[], meanings a.library.interpretation [] [first, (code.check, [])],
            packageMeanings a.library.interpretation [] []⟩ naturals []) =
      simulateQ (answersAt share.agree kind.key state)
          (meaning a.library.interpretation decision naturals [claim, said]) >>= fun out =>
        stateChecks share.checks state >>= fun _ => pure out := by
  rw [share.deciding_meaning vocabulary signature decision handles openings item length shaped
    held naturals counted installed claim said state, bind_map_left]
  exact bind_congr fun out => share.checkedAfter_run _ naturals []
    (checkSlot a.library.interpretation [] first code.check) signature.output handles openings
    out state

end Share

/-! ## At a table of two services -/

section Table

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [SampleableType D] (code : CommitmentCode)

/-- **The acceptance of the verifier in hand at a table of two services.** For a tag, a claim
and the bytes of a proof and every pair of caches, the run of the verifier in hand in the
model's world accepts as follows: bytes that are no chunks are no acceptance; the hearing under
the receipt is replayed over the chunks at the random function of the line, from the first
cache; no transcript is no acceptance; and at what the hearing gave, the decision under the
answers and the code that follows it run in the model's world, from the first cache as the
replay leaves it and the second cache as it was. From the equation of the verifier in hand
(`providerInHand_process`) and the line's acceptance at such a table (`tableLine_accepts`). -/
theorem providerInHand_accepts
    (a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D)
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (hash lineWidth lineCapacity).key =
      some (hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [port lineWidth lineCapacity] (linePort a.library.interpretation lineFound))
    (lineSupplied : QuodLibrary.Transport.entry a.library.carrier lineWidth lineCapacity ∈
      a.library.units)
    (purpose : List UInt8) (profile handles openings : Nat) (signature : DescriptionSignature)
    (hearer decision : Resolved) (kind : KindDecl) (item : Ty) (length : Nat)
    (verify : Resolved)
    (built : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (held : v.holds (Deployment.codeVocabulary decision) = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : claim = signature.claim.eval naturals [] [])
    (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (only : Effects.Only [Core.coin.key, Core.receive.key]
      (meaning a.model.interpretation
        (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
          (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
          openings) naturals [encode a.model.interpretation.carrier claim submitted.2.1]))
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache)
    (hashCache : (A →ₒ D).QueryCache) :
    (accepts <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
        (a.state lineCache hashCache) =
      match chunkFrames.parse submitted.2.2.1.data.toList with
      | none => pure false
      | some heard =>
        (replay (lineDraw a.model.interpretation lineWidth lineCapacity)
          (fun before => (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth
            lineCapacity).randomOracle
            ⟨(addressCell (providerRoot code purpose profile lineWidth lineCapacity handles
              openings signature hearer decision kind item length).data.toList
              (lineInput a.model.interpretation profile naturals claim submitted.1
                submitted.2.1) before).toArray⟩)
          (hearingOfBy a.model.interpretation (chunkReader a.model.interpretation profile)
            (meaning a.model.interpretation
              (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
                (receiptOf code (Deployment.codeVocabulary decision) handles openings kind)
                handles openings) naturals
              [encode a.model.interpretation.carrier claim submitted.2.1])) [] heard).run
          lineCache >>=
          fun answer =>
            match answer.1 with
            | none => pure false
            | some read =>
              (accepts <$> Execution.run a.model.services
                (meaning a.model.interpretation
                    (decidingUnder code (Deployment.codeVocabulary decision) signature decision
                      (answersOf code (Deployment.codeVocabulary decision) handles openings kind
                        item length) handles openings)
                    naturals [encode a.model.interpretation.carrier claim submitted.2.1,
                      read.2] >>= fun decided =>
                  (checkedAfter signature.output code.com code.opening code.statics handles
                    openings decided).run a.model.interpretation
                    (inHandEnvironment code a.model.interpretation purpose profile lineWidth
                      lineCapacity handles openings signature hearer decision kind item length)
                    naturals [])).run' (a.state answer.2 hashCache) := by
  have owned := valid
  simp only [ProviderTable.assembly, Assembly.valid, Bool.and_eq_true] at owned
  have install : LineInstallation a.model.interpretation lineWidth lineCapacity :=
    LineInstallation.ofLibrary a.library owned.1.1 lineFound lineSupplied
  unfold Model.runs
  rw [providerInHand_process code install purpose profile handles openings signature hearer
    decision kind item length verify built held naturals counted claim typed submitted]
  exact tableLine_accepts a valid lineFound lineServed profile _ _ _ _ _ only _ lineCache
    hashCache

end Table

end

end QuodLibrary.Provider
