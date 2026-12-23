module

public import QuodLibrary.Provider.Compiled
public import QuodLibrary.Provider.Hearing
public import QuodLibrary.Provider.Line
public import QuodLibrary.Provider.Deciding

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

**What the check gives** (`providerInHand_checked`): the check of the verifier in hand descends
to its parts, so that the interpretation's vocabulary holds the vocabulary of the decision's
code, and the hearing under the receipt and the decision under the answers are checked. A
checked hearing under the receipt asks only `receive` and `coin` (`hearingUnder_only`), and
where either is checked the interpretation's vocabulary holds the provider's
(`receiptOf_held`, `answersOf_held`), so that the receipt and the answers are installed.

**At what the hearing gave** (`CommitmentShare.decided_checked`), a transcript with a typed
state written, the decision under the answers and the code that follows it are the stage's
decision with its queries answered from the state, and then the walk of the checks of the
state.

**At a table of two services** (`providerInHand_accepts`), whose first service is the line's
hash and whose library supplies the line's unit, the run of the verifier in hand in the model's
world accepts as the hearing under the receipt replayed over the chunks of the proof at the
line's random function, and then the decision under the answers and the code that follows it,
run in the model's world from the caches that the replay leaves. It takes that the verifier in
hand is checked.

**The names of the transcript** (`CommitmentShare.inHand_named`), at a share of a commitment:
where the stage's hearer is checked and makes no handle itself, at a claim of data, every
handle of the transcript that the hearing on typed states gives names one below the count of
the state given with it, at every reply. The hearer's check gives its condition at every
bound, and the check of the verifier in hand gives that the hearing asks nothing but to draw
and to hear in public.

**On typed states** (`CommitmentShare.inHand_accepts`), at a share of a commitment and a
hearing that names only handles that its state counts: the hearing replayed is the named
hearing (`namedHearing`), the stage's hearer under the typed receipt and then the openings of
the handles made, with that fact beside each value; and at the transcript and the filled state
that the replay gives, what runs in the model's world is the stage's decision with its queries
answered from the state and then the theory's check of each opening of each handle made. The
hearing of code is the typed hearing with its value written
(`CommitmentShare.hearing_meaning`), the typed hearing is the values of the named one, a
hearing with its value through a function is replayed as the hearing, and the decision and the
checks at a state written are the typed ones. Its premises and those of the names are among
those of the law of a provider's code: a valid table whose first service is the line's hash, a
share at a kind of fixed vectors, a checked verifier in hand, a checked hearer that makes no
handle, and naturals and a claim of data of the stage's.

**The hearing of wire messages** (`CommitmentShare.inHand_wire`), which the law of a provider's
code compares the verifier with: at the commitment's provider at any prover's side, the hearing
of wire messages of the hearing under the receipt is the named hearing over chunks with each
value read back at the share's readers (`readBack`). Both sides of the law's comparison
therefore replay one hearing, the named one, and differ in what follows a value of it.

**The comparison from the comparison at each value** (`CommitmentShare.inHand_reads`): both
sides of the law's comparison parse the proof's bytes as the same chunks and replay the named
hearing at the same cells of the line, so the verifier accepts exactly as often as the compiled
interaction is accepted where, at every value of the named hearing and every cache of the line
that the replay may leave, the stage's decision with its queries answered from the state and
then the walk of the state's checks accept exactly as often as the compiled verdict at the
value read back. That comparison at a value is `CommitmentShare.compared` in
`QuodLibrary.Provider.Compared`.

SKELETON: real. That the hearing of wire messages reads the compiled hearing by position, the
other part of the law of a provider's code (`QuodLibrary.Provider.providerCodeLaw`), is
`CommitmentShare.reading` in `QuodLibrary.Provider.Reading`.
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

/-! ## What the check of the verifier in hand gives -/

section Descent

variable {v : Vocabulary} (code : CommitmentCode) {lineWidth lineCapacity : Nat}

/-- **The check of the verifier in hand descends to its parts**: the interpretation's
vocabulary holds the description's, and the hearing under the receipt and the decision under
the answers, which the line's reader is given, are checked. -/
theorem providerInHand_checked (purpose : List UInt8) (profile handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) (verify : Resolved)
    (built : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true) :
    v.holds (Deployment.codeVocabulary decision) = true ∧
      (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
        (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
        openings).checked v = true ∧
      (decidingUnder code (Deployment.codeVocabulary decision) signature decision
        (answersOf code (Deployment.codeVocabulary decision) handles openings kind item length)
        handles openings).checked v = true := by
  rw [providerInHand_root] at built
  obtain rfl := Option.some.inj built
  simp only [Resolved.checked, checkedAll, lineInstance, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨held, -⟩, -⟩, ⟨⟨-, ⟨hearing, deciding, -⟩⟩, -⟩, -⟩, -⟩ := checked
  exact ⟨held, hearing, deciding⟩

/-- The check of the hearing under a receipt checks the stage's hearer, which fills its slot. -/
theorem hearingUnder_hearer (vocabulary : Vocabulary) (signature : DescriptionSignature)
    (hearer : Resolved) (receipt : ResolvedPackage) (handles openings : Nat)
    (checked : (hearingUnder code vocabulary signature hearer receipt handles
      openings).checked v = true) :
    hearer.checked v = true := by
  simp only [hearingUnder, Resolved.checked, checkedAll, Bool.and_eq_true] at checked
  exact checked.1.2.1

variable {I : Interpretation v}

/-- The hearing under a receipt, checked, asks only to draw and to hear, as its interface
says. -/
theorem hearingUnder_only (vocabulary : Vocabulary) (signature : DescriptionSignature)
    (hearer : Resolved) (receipt : ResolvedPackage) (handles openings : Nat)
    (checked : (hearingUnder code vocabulary signature hearer receipt handles
      openings).checked v = true) (naturals : List Nat) (arguments : List (Val I.carrier)) :
    Effects.Only [Core.coin.key, Core.receive.key]
      (meaning I (hearingUnder code vocabulary signature hearer receipt handles openings)
        naturals arguments) :=
  Effects.of_checked I false _ checked naturals arguments

/-- Where the hearing under the provider's receipt is checked, the interpretation's vocabulary
holds the provider's, so that the receipt is installed (`receiptOf_installed`). -/
theorem receiptOf_held (vocabulary : Vocabulary) (signature : DescriptionSignature)
    (hearer : Resolved) (handles openings : Nat) (kind : KindDecl)
    (checked : (hearingUnder code vocabulary signature hearer
      (receiptOf code vocabulary handles openings kind) handles openings).checked v = true) :
    v.holds (providerVocabulary vocabulary.types code.vocabulary.functions
      code.vocabulary.operations kind) = true := by
  simp only [hearingUnder, receiptOf, Resolved.checked, ResolvedPackage.checked,
    checkedPackages, Bool.and_eq_true] at checked
  exact checked.2.1.1.1.1.1

/-- **The kind that a checked verifier in hand serves is declared**: the interpretation's
vocabulary holds the provider's, which declares it. -/
theorem providerInHand_declared (purpose : List UInt8) (profile handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) (verify : Resolved)
    (built : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true) : v.kind? kind.key = some kind := by
  obtain ⟨-, hearing, -⟩ := providerInHand_checked code purpose profile handles openings
    signature hearer decision kind item length verify built checked
  exact Vocabulary.kind?_of_holds
    (receiptOf_held code _ signature hearer handles openings kind hearing)
    (by simp [providerVocabulary])

/-- Where the decision under the provider's answers is checked, the interpretation's
vocabulary holds the provider's, so that the answers are installed (`answersOf_installed`). -/
theorem answersOf_held (vocabulary : Vocabulary) (signature : DescriptionSignature)
    (decision : Resolved) (handles openings : Nat) (kind : KindDecl) (item : Ty) (length : Nat)
    (checked : (decidingUnder code vocabulary signature decision
      (answersOf code vocabulary handles openings kind item length) handles
      openings).checked v = true) :
    v.holds (providerVocabulary vocabulary.types code.vocabulary.functions
      code.vocabulary.operations kind) = true := by
  simp only [decidingUnder, answersOf, Resolved.checked, ResolvedPackage.checked,
    checkedPackages, Bool.and_eq_true] at checked
  exact checked.2.1.1.1.1.1

end Descent

/-! ## At what the hearing gave -/

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [SampleableType D]
  {a : ProviderTable v X Seed A D} {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The decision and what follows it, at what the hearing gave**, a transcript with a typed
state written: the decision under the answers and then the code that follows it, in an
environment whose second slot is the commitment's check, are the stage's decision with its
queries answered from the state, and then the theory's check of each opening of each handle
made, with the decision's output. -/
theorem CommitmentShare.decided_checked {kind : KindDecl}
    (share : CommitmentShare a code C label) (vocabulary : Vocabulary)
    (signature : DescriptionSignature) (decision : Resolved) (handles openings : Nat)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (held : v.holds vocabulary = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals)
    {handler : QueryImpl.Stateful (Demonstrandum.signature a.library.interpretation)
      (Demonstrandum.operations a.library.interpretation)
      (PackageState a.library.interpretation)}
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
      simulateQ (answersAt kind.key state)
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
(`providerInHand_process`) and the line's acceptance at such a table (`tableLine_accepts`); the
verifier in hand is checked, which gives what both take (`providerInHand_checked`). -/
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
    (checked : verify.checked v = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : claim = signature.claim.eval naturals [] [])
    (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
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
  obtain ⟨held, hearing, -⟩ := providerInHand_checked code purpose profile handles openings
    signature hearer decision kind item length verify built checked
  unfold Model.runs
  rw [providerInHand_process code install purpose profile handles openings signature hearer
    decision kind item length verify built held naturals counted claim typed submitted]
  exact tableLine_accepts a valid lineFound lineServed profile _ _ _ _ _
    (hearingUnder_only code _ signature hearer _ handles openings hearing naturals _) _
    lineCache hashCache

end Table

/-! ## The acceptance on typed states -/

section Typed

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [SampleableType D]
  {a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D}
  {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}

/-- **The typed hearing of a checked verifier in hand names only handles that its state
counts**, at a share of a commitment: at naturals of the stage's and a claim of data, where the
stage's hearer is checked and makes no handle itself, every handle of the transcript that the
hearing on typed states gives names one below the count of the state given with it, at every
reply. The hearer's check gives that it asks and returns only permitted names where it is
answered only such, at every permission; the check of the verifier in hand gives that the
hearing under the receipt asks nothing but to draw and to hear in public. -/
theorem CommitmentShare.inHand_named {kind : KindDecl}
    (share : CommitmentShare a code C label)
    (purpose : List UInt8) (profile handles openings : Nat) (signature : DescriptionSignature)
    (hearer decision : Resolved) (item : Ty) (length : Nat) (verify : Resolved)
    (built : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true)
    (hearerPlain : hearer.makesNoHandle = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (claimData : claim.isData = true) (stated : El a.model.interpretation.carrier claim) :
    ∀ heard ∈ support (typedHearing (comG := share.comG) (itemG := share.itemG)
      (more := share.more) (handles := handles) (openings := openings) kind.key
      (meaning a.model.interpretation hearer naturals
        [encode a.model.interpretation.carrier claim stated])), Named heard := by
  obtain ⟨held, hearing, -⟩ := providerInHand_checked code purpose profile handles openings
    signature hearer decision kind item length verify built checked
  obtain ⟨receipt, received⟩ := receiptOf_installed a.library.interpretation code
    (Deployment.codeVocabulary decision) handles openings kind
    (receiptOf_held code _ signature hearer handles openings kind hearing)
  have only := hearingUnder_only (I := a.library.interpretation) code
    (Deployment.codeVocabulary decision) signature hearer
    (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles openings
    hearing naturals [encode a.library.interpretation.carrier claim stated]
  rw [share.hearing_meaning (Deployment.codeVocabulary decision) signature hearer handles
    openings held naturals counted received _] at only
  exact typedHearing_named kind.key _
    (fun bound => Provenance.of_checked a.library.interpretation false hearer
      (hearingUnder_hearer code _ signature hearer _ handles openings hearing)
      hearerPlain naturals _ ⟨Provenance.data _ claimData stated, True.intro⟩)
    only.of_map

/-- **The acceptance of the verifier in hand, on typed states**, at a share of a commitment
and a table of two services, where the hearing on typed states names only handles that its
state counts (`CommitmentShare.inHand_named`). For a tag, a claim and the bytes of a proof and
every pair of caches, the run of a checked verifier in hand in the model's world accepts as
follows: bytes that are no chunks are no acceptance; the named hearing, the stage's hearer
under the typed receipt and then the openings of the handles made, is replayed over the chunks
at the random function of the line, from the first cache; no transcript is no acceptance; and
at the transcript and the filled state that the replay gives, the stage's decision runs with
its queries answered from the state, and then the theory's check of each opening of each
handle made, in the model's world, from the first cache as the replay leaves it and the second
cache as it was. No value of code is left between the hearing and the decision: the state that
the checks walk and the answers read is the one that the hearing filled, and the transcript
names only handles that it counts. -/
theorem CommitmentShare.inHand_accepts {kind : KindDecl}
    (share : CommitmentShare a code C label)
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (hash lineWidth lineCapacity).key =
      some (hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [port lineWidth lineCapacity] (linePort a.library.interpretation lineFound))
    (lineSupplied : QuodLibrary.Transport.entry a.library.carrier lineWidth lineCapacity ∈
      a.library.units)
    (purpose : List UInt8) (profile handles openings : Nat) (signature : DescriptionSignature)
    (hearer decision : Resolved) (item : Ty) (length : Nat)
    (shaped : vectorKind? kind = some (item, length)) (verify : Resolved)
    (built : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : claim = signature.claim.eval naturals [] [])
    (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (named : ∀ heard ∈ support (typedHearing (comG := share.comG) (itemG := share.itemG)
      (more := share.more) (handles := handles) (openings := openings) kind.key
      (meaning a.model.interpretation hearer naturals
        [encode a.model.interpretation.carrier claim submitted.2.1])), Named heard)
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
            (namedHearing kind.key (meaning a.model.interpretation hearer naturals
              [encode a.model.interpretation.carrier claim submitted.2.1]) named)) []
          heard).run lineCache >>=
          fun answer =>
            match answer.1 with
            | none => pure false
            | some read =>
              (accepts <$> Execution.run a.model.services
                (simulateQ (answersAt kind.key read.2.val.2.val)
                    (meaning a.model.interpretation decision naturals
                      [encode a.model.interpretation.carrier claim submitted.2.1,
                        read.2.val.1]) >>= fun out =>
                  stateChecks share.checks read.2.val.2.val >>= fun _ => pure out)).run'
                (a.state answer.2 hashCache) := by
  obtain ⟨held, hearing, deciding⟩ := providerInHand_checked code purpose profile handles
    openings signature hearer decision kind item length verify built checked
  obtain ⟨receipt, received⟩ := receiptOf_installed a.library.interpretation code
    (Deployment.codeVocabulary decision) handles openings kind
    (receiptOf_held code _ signature hearer handles openings kind hearing)
  obtain ⟨answers, answered⟩ := answersOf_installed a.library.interpretation code
    (Deployment.codeVocabulary decision) handles openings kind item length
    (answersOf_held code _ signature decision handles openings kind item length deciding)
  refine (providerInHand_accepts code a valid lineFound lineServed lineSupplied purpose profile
    handles openings signature hearer decision kind item length verify built checked naturals
    counted claim typed submitted lineCache hashCache).trans ?_
  cases chunkFrames.parse submitted.2.2.1.data.toList with
  | none => rfl
  | some heard =>
    have heardAs : hearingOfBy a.model.interpretation
        (chunkReader a.model.interpretation profile)
        (meaning a.model.interpretation
          (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
            (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
            openings) naturals [encode a.model.interpretation.carrier claim submitted.2.1]) =
        (hearingOfBy a.model.interpretation (chunkReader a.model.interpretation profile)
          (namedHearing kind.key (meaning a.model.interpretation hearer naturals
            [encode a.model.interpretation.carrier claim submitted.2.1]) named)).map
          (fun heard => heardWritten heard.val) :=
      (congrArg (hearingOfBy a.model.interpretation (chunkReader a.model.interpretation profile))
        ((share.hearing_meaning (Deployment.codeVocabulary decision) signature hearer handles
          openings held naturals counted received _).trans
          ((congrArg (fun process => heardWritten <$> process)
            (namedHearing_val kind.key _ named).symm).trans
            (Functor.map_map Subtype.val heardWritten _)))).trans (hearingOfBy_map _ _ _)
    dsimp only
    rw [heardAs, replay_map, StateT.run_map, bind_map_left]
    refine bind_congr fun answer => ?_
    rcases answer with ⟨_ | read, cache⟩
    · rfl
    · dsimp only [Option.map_some]
      exact congrArg (fun run => (accepts <$> Execution.run a.model.services run).run'
        (a.state cache hashCache))
        (share.decided_checked (Deployment.codeVocabulary decision) signature decision handles
          openings item length shaped held naturals counted answered _ _ read.2.val.1
          read.2.val.2.val)

omit [DecidableEq A] [SampleableType D] in
/-- **The hearing of wire messages of the hearing under the receipt is the named hearing over
chunks, read back**, at a share of a commitment and the commitment's provider at any prover's
side: the hearing of code is the typed hearing written, the typed hearing is the values of the
named one, and what a named value is written as reads back as its read-back, never as nothing.
So the hearing of wire messages rejects nowhere that the named hearing gives a value, and the
transcript of the compiled interaction that it gives is a function of that value. -/
theorem CommitmentShare.inHand_wire {kind : KindDecl}
    (share : CommitmentShare a code C label)
    (prover : Hashed.Prover A D (List UInt8) OracleLabel
      (QueryPosition a.library.interpretation) Payload (CoinOf a.library.interpretation))
    (vocabulary : Vocabulary) (signature : DescriptionSignature) (hearer : Resolved)
    (profile handles openings : Nat) (held : v.holds vocabulary = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals)
    {handler : QueryImpl.Stateful (Demonstrandum.signature a.library.interpretation)
      (Demonstrandum.operations a.library.interpretation)
      (PackageState a.library.interpretation)}
    (installed : packageMeaning a.library.interpretation
      (receiptOf code vocabulary handles openings kind) [] [] = .ok handler)
    (claim : GroundTy) (stated : El a.library.interpretation.carrier claim)
    (named : ∀ heard ∈ support (typedHearing (comG := share.comG) (itemG := share.itemG)
      (more := share.more) (handles := handles) (openings := openings) kind.key
      (meaning a.library.interpretation hearer naturals
        [encode a.library.interpretation.carrier claim stated])), Named heard) :
    wireHearing a (C.provider prover)
        (heardBack a.library.interpretation share.comBack share.openedBack label) profile
        (hearingUnder code vocabulary signature hearer
          (receiptOf code vocabulary handles openings kind) handles openings)
        naturals claim stated =
      (hearingOfBy a.library.interpretation (chunkReader a.library.interpretation profile)
        (namedHearing kind.key (meaning a.library.interpretation hearer naturals
          [encode a.library.interpretation.carrier claim stated]) named)).map
        fun heard => readBack share.readCom share.readOpened label heard.val := by
  unfold wireHearing
  rw [share.hearing_meaning vocabulary signature hearer handles openings held naturals counted
      installed _, ← namedHearing_val kind.key _ named, Functor.map_map, hearingOfBy_map,
    Hearing.bind_map, Hearing.map_eq_bind]
  refine congrArg _ (funext fun heard => ?_)
  simp only [heardBack_written share.comBack share.openedBack label share.readCom
    share.readOpened share.comBack_encode share.openedBack_encode heard.val heard.property]

omit [DecidableEq A] [SampleableType D] in
/-- A run from a state whose value goes through a function and then on is the run with its
state, the value through the function and then on. -/
theorem run'_map_bind {σ α β γ : Type} (process : StateT σ ProbComp α) (change : α → β)
    (next : β → ProbComp γ) (start : σ) :
    (change <$> process).run' start >>= next =
      process.run start >>= fun answer => next (change answer.1) := by
  simp [StateT.run'_eq, map_eq_bind_pure_comp, bind_assoc]

/-- **The comparison of the law of a provider's code follows from the comparison at each value
of the named hearing**, at a share of a commitment and the commitment's provider at any
prover's side. Both sides parse the proof's bytes as the same chunks and replay one hearing, the
named hearing of the stage's hearer over chunks, at the same cells of the line with the same
draw: the verifier by its acceptance on typed states (`CommitmentShare.inHand_accepts`), the
compiled interaction over the hearing of wire messages by that hearing as the named one read
back (`CommitmentShare.inHand_wire`). So the verifier accepts exactly as often as the compiled
interaction is accepted where, at every value of the named hearing and every cache of the line
that the replay may leave, the stage's decision with its queries answered from the state and
then the walk of the state's checks, run at the table's services, accept exactly as often as
the compiled verdict at the value read back, run at the hash from the same cache. -/
theorem CommitmentShare.inHand_reads {kind : KindDecl}
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (share : CommitmentShare a code C label)
    (prover : Hashed.Prover A D (List UInt8) OracleLabel
      (QueryPosition a.library.interpretation) Payload (CoinOf a.library.interpretation))
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (hash lineWidth lineCapacity).key =
      some (hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [port lineWidth lineCapacity] (linePort a.library.interpretation lineFound))
    (lineSupplied : QuodLibrary.Transport.entry a.library.carrier lineWidth lineCapacity ∈
      a.library.units)
    (purpose : List UInt8) (profile handles openings : Nat) (signature : DescriptionSignature)
    (hearer decision : Resolved) (item : Ty) (length : Nat)
    (shaped : vectorKind? kind = some (item, length)) (verify : Resolved)
    (built : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : claim = signature.claim.eval naturals [] [])
    (line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray)
    (writes : line.write = taggedLine a.library.interpretation
      (providerRoot code purpose profile lineWidth lineCapacity handles openings signature
        hearer decision kind item length) profile naturals claim)
    (most : OracleLabel → Nat) (ratio : ENNReal) (within : SlotsWithin a ratio)
    (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (named : ∀ heard ∈ support (typedHearing (comG := share.comG) (itemG := share.itemG)
      (more := share.more) (handles := handles) (openings := openings) kind.key
      (meaning a.model.interpretation hearer naturals
        [encode a.model.interpretation.carrier claim submitted.2.1])), Named heard)
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache)
    (hashCache : (A →ₒ D).QueryCache)
    (pointwise : ∀ (read : {heard : Val a.model.interpretation.carrier ×
          {state : El a.model.interpretation.carrier
            (stateG share.comG share.itemG share.more handles openings) // Filled state} //
          Named heard})
        (lineAfter : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache),
      Pr{let accepted ← ((accepts <$> Execution.run a.model.services
          (simulateQ (answersAt kind.key read.val.2.val)
              (meaning a.model.interpretation decision naturals
                [encode a.model.interpretation.carrier claim submitted.2.1, read.val.1]) >>=
            fun out => stateChecks share.checks read.val.2.val >>= fun _ => pure out)).run'
          (a.state lineAfter hashCache))}[accepted = true] =
        Pr{let accepted ← (((C.provider prover).verdict most
          (taggedNames a profile hearer decision naturals claim) (A →ₒ D).randomOracle
          (fun _ => False) hashCache (submitted.1.data.toList, submitted.2.1) []
          (readBack share.readCom share.readOpened label read.val) ()).run'
          hashCache)}[accepted = true]) :
    Pr{let accepted ← ((accepts <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
        (a.state lineCache hashCache))}[accepted = true] =
      Pr{let accepted ← ((C.provider prover).wireAccepts most
        (taggedNames a profile hearer decision naturals claim)
        (taggedWire a (C.provider prover)
          (heardBack a.library.interpretation share.comBack share.openedBack label) profile
          (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
            (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
            openings)
          naturals claim) line
        (lineSlots a ratio within) (A →ₒ D).randomOracle
        (taggedRead a.library.interpretation claim submitted) lineCache hashCache)}[
          accepted = true] := by
  obtain ⟨held, hearing, -⟩ := providerInHand_checked code purpose profile handles
    openings signature hearer decision kind item length verify built checked
  obtain ⟨receipt, received⟩ := receiptOf_installed a.library.interpretation code
    (Deployment.codeVocabulary decision) handles openings kind
    (receiptOf_held code _ signature hearer handles openings kind hearing)
  rw [share.inHand_accepts valid lineFound lineServed lineSupplied purpose profile handles
    openings signature hearer decision item length shaped verify built checked naturals counted
    claim typed submitted named lineCache hashCache]
  unfold Provider.wireAccepts taggedRead
  dsimp only
  cases chunkFrames.parse submitted.2.2.1.data.toList with
  | none => rfl
  | some heard =>
    dsimp only
    have wire := share.inHand_wire prover (Deployment.codeVocabulary decision) signature hearer
      profile handles openings held naturals
      (counted.trans rfl) received claim submitted.2.1 named
    simp only [taggedWire, wire, replay_map]
    rw [writes]
    refine Eq.trans ?_ (congrArg
      (fun run : ProbComp Bool => Pr{let accepted ← run}[accepted = true])
      (run'_map_bind _ _ _ _).symm)
    refine le_antisymm
      (prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun answer _ => ?_)
      (prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun answer _ => ?_)
    · rcases answer with ⟨_ | read, after⟩
      · exact le_refl _
      · exact (pointwise read.2 after).le
    · rcases answer with ⟨_ | read, after⟩
      · exact le_refl _
      · exact (pointwise read.2 after).ge

end Typed

end

end QuodLibrary.Provider
