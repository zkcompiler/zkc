module

public import QuodLibrary.Provider.InHand
public import QuodLibrary.Provider.StateAsTheory
import Demonstrandum.Bridge.Line.Speaker

/-!
# The comparison of a provider's code with the compiled interaction

The law of a provider's code (`QuodLibrary.Provider.providerCodeLaw`) compares the verifier in
hand, run at a table of two services, with the compiled interaction of the theory's provider
over the hearing of wire messages. This module proves that comparison, at a share of a
commitment at a kind of fixed vectors and the commitment's provider at any prover's side
(`CommitmentShare.reads`): the verifier accepts exactly as often as the compiled interaction
is accepted. Its premises are among those of the law.

Both sides replay one hearing, the named hearing of the stage's hearer
(`CommitmentShare.inHand_reads`), so the comparison is at one value of it, a transcript with a
filled state, and at the caches that the replay leaves (`CommitmentShare.compared`). There the
code runs the stage's decision with its queries answered from the state and then the walk of
the state's checks; the theory verifies each opening of each handle made, and then runs the
decision of the interaction at names with each query sent to the handle at its name and
answered from the table of the openings.

**The decision** (`CommitmentShare.decision_table`): where the stage's decision with its
queries answered from a filled state returns a value, the decision of the theory, answered
from the table of the openings made at the names of the handles made, returns the same value.
A query at the kind asks at a name and a position that is a natural below the length; the
typed lookup answers it only at a name below the state's count (`stateAnswer_lt`), where the
table's answer at the name is the lookup's (`CommitmentShare.table_answer`). Any other operation,
and any end, returns no value on the code's side. And where that decision ends, the decision
of the theory fails (`CommitmentShare.decision_table_ends`): an end of the process is a failure
of the decision read, and where the typed lookup finds nothing the table has nothing either,
at a name that the state counts by the same law and at any other because the table holds no
row there. So the two decisions return one value or neither returns.

**At one value**: the decision under the answers asks nothing outward, so it is a value or an
end. Where it ends, the code accepts nowhere, and the theory's verdict, which runs its loop of
verifications and then the decision that fails, accepts nowhere either. Where it returns, both
sides are the theory's loop of verifications at the hash's random function from one cache,
accepted where the loop passes: the code by the walk as the theory's loop
(`CommitmentShare.stateChecks_asProcess`) and the hash's port (`CommitmentShare.run_asking`),
the theory by the decision's value. The code decides and then checks, the theory checks and
then decides; acceptance is the same event.

**The law from its reading** (`CommitmentShare.lawOfReading`): with the comparison in hand, the
law of a provider's code at a share is its positional reading and nothing more.

SKELETON: real. The other part of the law, that the hearing of wire messages reads the compiled
hearing by position, is `CommitmentShare.reading` in `QuodLibrary.Provider.Reading`, where the
law is proved (`QuodLibrary.Provider.providerCodeLaw`).
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp QuodLibrary.Transport

public section

/-! ## Decisions with a handler -/

/-- A value, decided with any handler, is the value. -/
theorem decideWith_pure {ι κ : Type} {asks : OracleSpec.{0, 0} ι} {into : OracleSpec.{0, 0} κ}
    {α : Type} (handler : QueryImpl asks (OptionT (OracleComp into))) (value : α) :
    decideWith handler (pure value) = pure value := by
  apply OptionT.ext
  simp [decideWith]

/-- A query and then a decision, decided with a handler, is the handler's answer and then the
rest decided with the handler. -/
theorem decideWith_query_bind {ι κ : Type} {asks : OracleSpec.{0, 0} ι}
    {into : OracleSpec.{0, 0} κ} {α : Type}
    (handler : QueryImpl asks (OptionT (OracleComp into))) (asked : ι)
    (next : asks.Range asked → OptionT (OracleComp asks) α) :
    decideWith handler (OptionT.lift (liftM (asks.query asked)) >>= next) =
      handler asked >>= fun answer => decideWith handler (next answer) := by
  apply OptionT.ext
  have left : (OptionT.lift (liftM (asks.query asked)) >>= next).run =
      liftM (asks.query asked) >>= fun answer => (next answer).run := by
    rw [OptionT.run_bind, OptionT.run_lift]
    simp only [Option.elimM, bind_assoc, pure_bind, Option.elim_some]
  have stepped : simulateQ handler
        (liftM (asks.query asked) >>= fun answer => (next answer).run) =
      handler asked >>= fun answer => simulateQ handler (next answer).run := by
    rw [simulateQ_query_bind]
    rfl
  simp only [decideWith, OptionT.run_mk]
  rw [left, stepped, OptionT.run_bind, OptionT.run_bind]
  simp only [Option.elimM, map_bind]
  refine bind_congr fun outcome => ?_
  cases outcome <;> simp

/-- A failure, decided with any handler, is a failure. -/
theorem decideWith_failure {ι κ : Type} {asks : OracleSpec.{0, 0} ι}
    {into : OracleSpec.{0, 0} κ} {α : Type}
    (handler : QueryImpl asks (OptionT (OracleComp into))) :
    decideWith handler (failure : OptionT (OracleComp asks) α) = failure := by
  apply OptionT.ext
  simp [decideWith]

/-- The typed lookup answers only at a name below the count of a filled state, which holds
openings at no other name. -/
theorem stateAnswer_lt {c : Carriers} {comG itemG : GroundTy} {more : List GroundTy}
    {handles openings : Nat}
    (state : El c (stateG comG itemG more handles openings)) (filled : Filled state)
    {name asked : Nat} {answer : El c itemG}
    (looked : stateAnswer state name asked = some answer) :
    name < natOf (firstOf (itemsOf state)) := by
  unfold stateAnswer at looked
  split at looked
  · rename_i below
    refine (filled.2 ⟨name, below⟩).mp ?_
    unfold heldAnswer at looked
    cases found : readOption (itemAt (firstOf (restOf (restOf (itemsOf state))))
        ⟨name, below⟩) with
    | none =>
      rw [found] at looked
      cases looked
    | some row => rfl
  · cases looked

/-- The value of a run from a state through a function is the function at the value of the
run with its state. -/
theorem run'_map {σ α β : Type} (process : StateT σ ProbComp α) (change : α → β) (start : σ) :
    (change <$> process).run' start = (fun answer => change answer.1) <$> process.run start := by
  simp [StateT.run'_eq, StateT.run_map]

/-! ## The decision at a filled state -/

section Decision

variable {v : Vocabulary} {X Seed A D : Type}
  {a : ProviderTable v X Seed A D} {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload}

/-- **Where the stage's decision with its queries answered from a filled state returns a
value, the theory's decision returns it**: the decision read as one that asks at names
(`decidingOf`), with each query answered from the theory's table of the openings made, at the
names of the handles made (`answerFrom`). At a query of the kind, the lookup that answered
names a handle made, and the table at that name and the position gives the lookup's answer at
the operation's reply type. At any
other operation and at an end the code's side returns no value. -/
theorem CommitmentShare.decision_table {kind : KindDecl} {item : Ty} {length : Nat}
    (share : CommitmentShare a code C ⟨kind.key, [], []⟩)
    (shape : VectorShape kind item length) (declared : v.kind? kind.key = some kind)
    (itemIs : item.eval [] [] [] = share.itemG) {handles openings : Nat}
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings))
    (filled : Filled state) {α : Type} (process : Process a.library.interpretation α) :
    ∀ out : α, simulateQ (answersAt kind.key state) process = pure out →
      decideWith (answerFrom (hash := A →ₒ D)
          (C.table (share.madeHandles state filled) (share.madeOpened state filled)))
        (decidingOf a.library.interpretation process) = pure out := by
  induction process using OracleComp.inductionOn with
  | pure value =>
    intro out run
    rw [simulateQ_pure] at run
    obtain rfl := (OracleComp.pure_inj _ _).mp run
    rw [decidingOf_pure, decideWith_pure]
  | query_bind node next ih =>
    intro out run
    have stepped : answersAt kind.key state node >>= (fun reply =>
        simulateQ (answersAt kind.key state) (next reply)) = pure out := by
      rw [simulateQ_query_bind] at run
      exact run
    obtain ⟨reply, answered, rest⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp stepped
    cases node with
    | inr which => exact absurd answered (OracleComp.liftM_ne_pure _ _)
    | inl operation =>
      by_cases asks : operation.declaration.key = .ofKind kind.key .query
      · obtain ⟨name, asked, position, below, written, found, -⟩ :=
          vectorQuery_asked shape declared operation asks
        obtain ⟨noNaturals, noTypes⟩ := vectorNode_plain shape declared operation asks
        have plain : operation.label kind.key = ⟨kind.key, [], []⟩ := by
          rw [Operation.label, noNaturals, noTypes]
        have node : decidingOf a.library.interpretation
            (liftM ((signature a.library.interpretation).query (.inl operation)) >>= next) =
            decidingAt a.library.interpretation operation fun reply =>
              decidingOf a.library.interpretation (next reply) := rfl
        obtain ⟨request, same, asksFor, decided⟩ := decidingAt_query a.library.interpretation
          operation (fun reply => decidingOf a.library.interpretation (next reply)) asks
        obtain rfl : request = ⟨operation.label kind.key, name, position⟩ :=
          Option.some.inj (asksFor.symm.trans found)
        rw [node, decided]
        have shown : answersAt kind.key state (.inl operation) =
            match stateAnswer state name asked with
            | none => exit .reject
            | some answer => orEnd (inScope (decode a.library.interpretation.carrier
                operation.reply (encode a.library.interpretation.carrier share.itemG answer))) := by
          simp only [answersAt, asks, ↓reduceIte, found, written, askedOf]
          cases stateAnswer state name asked <;> rfl
        rw [shown] at answered
        clear shown node decided asksFor found
        generalize operation.label kind.key = asking at position written same plain ⊢
        subst plain
        cases looked : stateAnswer state name asked with
        | none =>
          rw [looked] at answered
          exact absurd answered (exit_ne_pure _ _)
        | some answer =>
          rw [looked] at answered
          dsimp only at answered
          obtain ⟨typed, reads, -⟩ := vectorQuery_reads shape declared itemIs operation asks answer
          rw [reads] at answered
          obtain rfl : typed = reply := (OracleComp.pure_inj _ _).mp answered
          have counts := stateAnswer_lt state filled looked
          have tabled : C.table (share.madeHandles state filled)
              (share.madeOpened state filled) ⟨kind.key, [], []⟩ name position =
              some (cast (congrArg (El a.library.interpretation.carrier) share.answerIs.symm)
                answer) := by
            unfold Hashed.Checking.table
            rw [share.index_law, vectorIndex_of_nat position written
              (by rw [(shape.types declared).2]; exact below)]
            rw [share.table_answer state filled ⟨name, counts⟩ asked, looked, Option.map_some,
              Option.map_some, share.reply_law]
          rw [decideWith_query_bind]
          simp only [answerFrom, tabled, pure_bind, cast_cast]
          have back : ∀ (type : GroundTy) (toType : share.itemG = type)
              (read : El a.library.interpretation.carrier type),
              decode a.library.interpretation.carrier type
                (encode a.library.interpretation.carrier share.itemG answer) = some read →
              cast (congrArg (El a.library.interpretation.carrier) toType) answer = read := by
            rintro _ rfl read reads
            exact Option.some.inj ((decode_encode _ _ answer).symm.trans reads)
          have typedIs := back operation.reply (share.answerIs.symm.trans same.symm) typed reads
          subst typedIs
          exact ih _ out rest
      · have passed : answersAt kind.key state (.inl operation) =
            perform operation := by
          simp only [answersAt, asks, ↓reduceIte]
          rfl
        rw [passed] at answered
        exact absurd answered (OracleComp.liftM_ne_pure _ _)

/-- **Where the stage's decision with its queries answered from a filled state ends, the
theory's decision fails**: the decision read as one that asks at names (`decidingOf`), with
each query answered from the theory's table of the openings made, at the names of the handles
made (`answerFrom`). An end of the process is a failure of the decision read; at a query of the
kind where the lookup finds nothing, the table has nothing at that name and position, whether
the state counts the name or not; and the decision under the answers asks nothing outward where
it ends. With `CommitmentShare.decision_table`, the two decisions end or return together. -/
theorem CommitmentShare.decision_table_ends {kind : KindDecl} {item : Ty} {length : Nat}
    (share : CommitmentShare a code C ⟨kind.key, [], []⟩)
    (shape : VectorShape kind item length) (declared : v.kind? kind.key = some kind)
    (itemIs : item.eval [] [] [] = share.itemG) {handles openings : Nat}
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings))
    (filled : Filled state) {α : Type} (process : Process a.library.interpretation α) :
    ∀ which : Ending, simulateQ (answersAt kind.key state) process = exit which →
      decideWith (answerFrom (hash := A →ₒ D)
          (C.table (share.madeHandles state filled) (share.madeOpened state filled)))
        (decidingOf a.library.interpretation process) = failure := by
  induction process using OracleComp.inductionOn with
  | pure value =>
    intro which ended
    rw [simulateQ_pure] at ended
    exact absurd ended.symm (exit_ne_pure _ _)
  | query_bind node next ih =>
    intro which ended
    have stepped : answersAt kind.key state node >>= (fun reply =>
        simulateQ (answersAt kind.key state) (next reply)) = exit which := by
      rw [simulateQ_query_bind] at ended
      exact ended
    cases node with
    | inr other =>
      have node : decidingOf a.library.interpretation
          (liftM ((signature a.library.interpretation).query (.inr other)) >>= next) =
          failure := rfl
      rw [node, decideWith_failure]
    | inl operation =>
      by_cases asks : operation.declaration.key = .ofKind kind.key .query
      · obtain ⟨name, asked, position, below, written, found, -⟩ :=
          vectorQuery_asked shape declared operation asks
        obtain ⟨noNaturals, noTypes⟩ := vectorNode_plain shape declared operation asks
        have plain : operation.label kind.key = ⟨kind.key, [], []⟩ := by
          rw [Operation.label, noNaturals, noTypes]
        have node : decidingOf a.library.interpretation
            (liftM ((signature a.library.interpretation).query (.inl operation)) >>= next) =
            decidingAt a.library.interpretation operation fun reply =>
              decidingOf a.library.interpretation (next reply) := rfl
        obtain ⟨request, same, asksFor, decided⟩ := decidingAt_query a.library.interpretation
          operation (fun reply => decidingOf a.library.interpretation (next reply)) asks
        obtain rfl : request = ⟨operation.label kind.key, name, position⟩ :=
          Option.some.inj (asksFor.symm.trans found)
        rw [node, decided]
        have shown : answersAt kind.key state (.inl operation) =
            match stateAnswer state name asked with
            | none => exit .reject
            | some answer => orEnd (inScope (decode a.library.interpretation.carrier
                operation.reply (encode a.library.interpretation.carrier share.itemG answer))) := by
          simp only [answersAt, asks, ↓reduceIte, found, written, askedOf]
          cases stateAnswer state name asked <;> rfl
        rw [shown] at stepped
        clear shown node decided asksFor found
        generalize operation.label kind.key = asking at position written same plain ⊢
        subst plain
        cases looked : stateAnswer state name asked with
        | none =>
          have tabled : C.table (share.madeHandles state filled)
              (share.madeOpened state filled) ⟨kind.key, [], []⟩ name position = none := by
            unfold Hashed.Checking.table
            by_cases counts : name < natOf (firstOf (itemsOf state))
            · rw [share.index_law, vectorIndex_of_nat position written
                (by rw [(shape.types declared).2]; exact below)]
              rw [share.table_answer state filled ⟨name, counts⟩ asked, looked, Option.map_none,
                Option.map_none]
            · have unmade : ((share.madeHandles state filled).zip
                  (share.madeOpened state filled))[name]? = none := by
                apply List.getElem?_eq_none
                simp only [CommitmentShare.madeHandles, CommitmentShare.madeOpened,
                  List.length_zip, List.length_ofFn, Nat.min_self]
                omega
              rw [unmade, Option.bind_none, Option.map_none]
          rw [decideWith_query_bind]
          simp only [answerFrom, tabled]
          apply OptionT.ext
          simp
        | some answer =>
          rw [looked] at stepped
          dsimp only at stepped
          obtain ⟨typed, reads, -⟩ := vectorQuery_reads shape declared itemIs operation asks answer
          rw [reads] at stepped
          replace stepped : simulateQ (answersAt kind.key state) (next typed) = exit which :=
            (pure_bind typed _).symm.trans stepped
          have counts := stateAnswer_lt state filled looked
          have tabled : C.table (share.madeHandles state filled)
              (share.madeOpened state filled) ⟨kind.key, [], []⟩ name position =
              some (cast (congrArg (El a.library.interpretation.carrier) share.answerIs.symm)
                answer) := by
            unfold Hashed.Checking.table
            rw [share.index_law, vectorIndex_of_nat position written
              (by rw [(shape.types declared).2]; exact below)]
            rw [share.table_answer state filled ⟨name, counts⟩ asked, looked, Option.map_some,
              Option.map_some, share.reply_law]
          rw [decideWith_query_bind]
          simp only [answerFrom, tabled, pure_bind, cast_cast]
          have back : ∀ (type : GroundTy) (toType : share.itemG = type)
              (read : El a.library.interpretation.carrier type),
              decode a.library.interpretation.carrier type
                (encode a.library.interpretation.carrier share.itemG answer) = some read →
              cast (congrArg (El a.library.interpretation.carrier) toType) answer = read := by
            rintro _ rfl read reads
            exact Option.some.inj ((decode_encode _ _ answer).symm.trans reads)
          have typedIs := back operation.reply (share.answerIs.symm.trans same.symm) typed reads
          subst typedIs
          exact ih _ which stepped
      · have passed : answersAt kind.key state (.inl operation) =
            perform operation := by
          simp only [answersAt, asks, ↓reduceIte]
          rfl
        rw [passed] at stepped
        have bounded : Effects.Only [] (perform operation >>= fun reply =>
            simulateQ (answersAt kind.key state) (next reply)) :=
          stepped ▸ Effects.Only.exit
        exact absurd bounded.1 List.not_mem_nil

end Decision

/-! ## The comparison -/

section Compared

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [SampleableType D]
  {a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D}
  {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload}

/-- **The comparison at one value of the named hearing**: at a transcript with a filled state
and any caches, the stage's decision with its queries answered from the state and then the walk
of the state's checks, run at the table's services, accept exactly as often as the compiled
verdict of the theory's provider at the value read back, run at the hash from the same cache.
It takes that the decision with its queries answered asks nothing outward. Where that decision
ends, neither side accepts anywhere; where it returns, both sides are the theory's loop of
verifications at the hash's random function, accepted where the loop passes. -/
theorem CommitmentShare.compared {kind : KindDecl} {item : Ty} {length : Nat}
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (share : CommitmentShare a code C ⟨kind.key, [], []⟩)
    (prover : Hashed.Prover A D (List UInt8) OracleLabel
      (QueryPosition a.library.interpretation) Payload (CoinOf a.library.interpretation))
    (valid : a.assembly.valid = true)
    (shape : VectorShape kind item length) (declared : v.kind? kind.key = some kind)
    (itemIs : item.eval [] [] [] = share.itemG)
    (most : OracleLabel → Nat) (profile : Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy) (tag : List UInt8)
    (stated : El a.library.interpretation.carrier claim) {handles openings : Nat}
    (heard : Val a.library.interpretation.carrier ×
      {state : El a.library.interpretation.carrier
        (stateG share.comG share.itemG share.more handles openings) // Filled state})
    (quiet : Effects.Only [] (simulateQ (answersAt kind.key heard.2.val)
      (meaning a.library.interpretation decision naturals
        [encode a.library.interpretation.carrier claim stated, heard.1])))
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache)
    (hashCache : (A →ₒ D).QueryCache) :
    Pr{let accepted ← ((accepts <$> Execution.run a.model.services
        (simulateQ (answersAt kind.key heard.2.val)
            (meaning a.model.interpretation decision naturals
              [encode a.model.interpretation.carrier claim stated, heard.1]) >>=
          fun out => stateChecks share.checks heard.2.val >>= fun _ => pure out)).run'
        (a.state lineCache hashCache))}[accepted = true] =
      Pr{let accepted ← (((C.provider prover).verdict most
        (taggedNames a profile hearer decision naturals claim) (A →ₒ D).randomOracle
        (fun _ => False) hashCache (tag, stated) []
        (readBack share.readCom share.readOpened ⟨kind.key, [], []⟩ heard) ()).run'
        hashCache)}[accepted = true] := by
  obtain ⟨outcome, decidedAs⟩ := Effects.orEnd_of_only quiet
  have lengths : (share.madeOpened heard.2.val heard.2.property).length =
      (share.madeHandles heard.2.val heard.2.property).length := by
    simp only [CommitmentShare.madeHandles, CommitmentShare.madeOpened, List.length_ofFn]
  change Pr{let accepted ← ((accepts <$> Execution.run a.model.services
        (simulateQ (answersAt kind.key heard.2.val)
            (meaning a.library.interpretation decision naturals
              [encode a.library.interpretation.carrier claim stated, heard.1]) >>=
          fun out => stateChecks share.checks heard.2.val >>= fun _ => pure out)).run'
        (a.state lineCache hashCache))}[accepted = true] = _
  rw [decidedAs]
  cases outcome with
  | error which =>
    have ended : (accepts <$> Execution.run a.model.services
        ((orEnd (Except.error which) : Process a.model.interpretation
            (Val a.model.interpretation.carrier)) >>= fun out =>
          stateChecks share.checks heard.2.val >>= fun _ =>
            (pure out : Process a.model.interpretation _))).run'
        (a.state lineCache hashCache) = pure false := by
      have left : ((orEnd (Except.error which) : Process a.model.interpretation
            (Val a.model.interpretation.carrier)) >>= fun out =>
          stateChecks share.checks heard.2.val >>= fun _ =>
            (pure out : Process a.model.interpretation _)) = exit which := exit_bind _ _
      rw [left, Execution.run_exit]
      cases which <;> rfl
    have failed := share.decision_table_ends shape declared itemIs heard.2.val heard.2.property _
      which decidedAs
    have theory : ((C.provider prover).compile most
          (taggedNames a profile hearer decision naturals claim)).decision (tag, stated)
          (readBack share.readCom share.readOpened ⟨kind.key, [], []⟩ heard) =
        ((share.madeHandles heard.2.val heard.2.property).zip
            (share.madeOpened heard.2.val heard.2.property)).forM
          (fun entry => entry.2.forM (C.verify entry.1.1 entry.1.2)) >>= fun _ => failure := by
      simp only [Provider.compile, Hashed.Checking.provider, share.readBack_made, lengths,
        ↓reduceIte, bind_assoc, pure_bind]
      refine bind_congr fun _ => ?_
      rw [Hashed.Checking.table_within]
      exact failed
    generalize ((share.madeHandles heard.2.val heard.2.property).zip
        (share.madeOpened heard.2.val heard.2.property)).forM
      (fun entry => entry.2.forM (C.verify entry.1.1 entry.1.2)) = loop at theory
    have right : ((C.provider prover).verdict most
          (taggedNames a profile hearer decision naturals claim) (A →ₒ D).randomOracle
          (fun _ => False) hashCache (tag, stated) []
          (readBack share.readCom share.readOpened ⟨kind.key, [], []⟩ heard) ()).run'
          hashCache =
        (fun _ => false) <$> (simulateQ (A →ₒ D).randomOracle loop.run).run hashCache := by
      simp only [Provider.verdict, theory, OptionT.run_bind, Option.elimM, simulateQ_bind,
        StateT.run'_eq, StateT.run_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_def]
      refine bind_congr fun answer => ?_
      rcases answer with ⟨_ | _, _⟩ <;> simp
    refine (congrArg (fun run : ProbComp Bool => Pr{let accepted ← run}[accepted = true])
      ended).trans ?_
    refine Eq.trans ?_ (congrArg (fun run : ProbComp Bool =>
      Pr{let accepted ← run}[accepted = true]) right).symm
    simp
  | ok out =>
    have decided := share.decision_table shape declared itemIs heard.2.val heard.2.property _
      out decidedAs
    have theory : ((C.provider prover).compile most
          (taggedNames a profile hearer decision naturals claim)).decision (tag, stated)
          (readBack share.readCom share.readOpened ⟨kind.key, [], []⟩ heard) =
        ((share.madeHandles heard.2.val heard.2.property).zip
            (share.madeOpened heard.2.val heard.2.property)).forM
          (fun entry => entry.2.forM (C.verify entry.1.1 entry.1.2)) >>= fun _ => pure out := by
      simp only [Provider.compile, Hashed.Checking.provider, share.readBack_made, lengths,
        ↓reduceIte, bind_assoc, pure_bind]
      refine bind_congr fun _ => ?_
      rw [Hashed.Checking.table_within]
      exact decided
    have walked : stateChecks share.checks heard.2.val =
        share.asProcess (((share.madeHandles heard.2.val heard.2.property).zip
            (share.madeOpened heard.2.val heard.2.property)).forM
          (fun entry => entry.2.forM (C.verify entry.1.1 entry.1.2))) :=
      share.stateChecks_asProcess heard.2.val heard.2.property
    generalize ((share.madeHandles heard.2.val heard.2.property).zip
        (share.madeOpened heard.2.val heard.2.property)).forM
      (fun entry => entry.2.forM (C.verify entry.1.1 entry.1.2)) = loop at theory walked
    have right : ((C.provider prover).verdict most
          (taggedNames a profile hearer decision naturals claim) (A →ₒ D).randomOracle
          (fun _ => False) hashCache (tag, stated) []
          (readBack share.readCom share.readOpened ⟨kind.key, [], []⟩ heard) ()).run'
          hashCache =
        (fun answer => answer.1.isSome) <$>
          (simulateQ (A →ₒ D).randomOracle loop.run).run hashCache := by
      simp only [Provider.verdict, theory, OptionT.run_bind, Option.elimM, simulateQ_bind,
        StateT.run'_eq, StateT.run_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_def]
      refine bind_congr fun answer => ?_
      rcases answer with ⟨_ | _, _⟩ <;> simp
    have shaped : (stateChecks share.checks heard.2.val >>= fun _ =>
          (pure out : Process a.library.interpretation _)) =
        simulateQ share.asking loop.run >>= fun outcome =>
          (match outcome with
            | some value => (pure value : Process a.library.interpretation PUnit)
            | none => exit .reject) >>= fun _ => pure out := by
      rw [walked]
      simp only [CommitmentShare.asProcess, bind_assoc]
      refine bind_congr fun outcome => ?_
      cases outcome <;> rfl
    have left : (accepts <$> Execution.run a.model.services
          ((orEnd (Except.ok out) : Process a.model.interpretation
              (Val a.model.interpretation.carrier)) >>= fun out =>
            stateChecks share.checks heard.2.val >>= fun _ =>
              (pure out : Process a.model.interpretation _))).run'
          (a.state lineCache hashCache) =
        (fun answer => answer.1.isSome) <$>
          (simulateQ (A →ₒ D).randomOracle loop.run).run hashCache := by
      refine (run'_map _ _ _).trans ?_
      refine (congrArg (fun run => (fun answer => accepts answer.1) <$> run)
        ((congrArg (fun process : Process a.model.interpretation _ =>
            (Execution.run a.model.services process).run (a.state lineCache hashCache))
          shaped).trans (share.run_asking valid loop.run _ lineCache hashCache))).trans ?_
      rw [map_bind]
      refine (bind_congr fun answer => ?_).trans (map_eq_bind_pure_comp _ _ _).symm
      rcases answer with ⟨_ | _, _⟩
      · rw [exit_bind]
        erw [Execution.run_exit]
        rfl
      · rw [pure_bind]
        rfl
    exact (congrArg (fun run : ProbComp Bool =>
      Pr{let accepted ← run}[accepted = true]) left).trans (congrArg (fun run : ProbComp Bool =>
      Pr{let accepted ← run}[accepted = true]) right.symm)

/-- **The comparison of the law of a provider's code**, at a share of a commitment at a kind of
fixed vectors and the commitment's provider at any prover's side: at every proof and every pair
of caches, the verifier in hand, run at the table's services, accepts exactly as often as the
compiled interaction over the hearing of wire messages is accepted, at any count of openings
for a label. Both sides replay the named hearing (`CommitmentShare.inHand_reads`), which names
only handles that its state counts (`CommitmentShare.inHand_named`), and at each value of it the
comparison is `CommitmentShare.compared`. The check of the verifier in hand gives that the kind
is declared, that the answers are installed, and that the decision under the answers asks
nothing outward. -/
theorem CommitmentShare.reads {kind : KindDecl}
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (share : CommitmentShare a code C ⟨kind.key, [], []⟩)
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
    (checked : verify.checked v = true)
    (hearerPlain : hearer.makesNoHandle = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : claim = signature.claim.eval naturals [] [])
    (claimData : claim.isData = true)
    (line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray)
    (writes : line.write = taggedLine a.library.interpretation
      (providerRoot code purpose profile lineWidth lineCapacity handles openings signature
        hearer decision kind item length) profile naturals claim)
    (most : OracleLabel → Nat) (ratio : ENNReal) (within : SlotsWithin a ratio)
    (submitted : ElAll a.model.interpretation.carrier [.bytes, claim, .bytes])
    (lineCache : (ByteArray →ₒ QuodLibrary.Transport.Seed lineWidth lineCapacity).QueryCache)
    (hashCache : (A →ₒ D).QueryCache) :
    Pr{let accepted ← ((accepts <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
        (a.state lineCache hashCache))}[accepted = true] =
      Pr{let accepted ← ((C.provider prover).wireAccepts most
        (taggedNames a profile hearer decision naturals claim)
        (taggedWire a (C.provider prover)
          (heardBack a.library.interpretation share.comBack share.openedBack
            ⟨kind.key, [], []⟩) profile
          (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
            (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
            openings)
          naturals claim) line
        (lineSlots a ratio within) (A →ₒ D).randomOracle
        (taggedRead a.library.interpretation claim submitted) lineCache hashCache)}[
          accepted = true] := by
  obtain ⟨held, -, deciding⟩ := providerInHand_checked code purpose profile handles
    openings signature hearer decision kind item length verify built checked
  have provided := answersOf_held code _ signature decision handles openings kind item length
    deciding
  obtain ⟨answers, answered⟩ := answersOf_installed a.library.interpretation code
    (Deployment.codeVocabulary decision) handles openings kind item length provided
  have declared : v.kind? kind.key = some kind :=
    Vocabulary.kind?_of_holds provided (by simp [providerVocabulary])
  have shape := vectorShape shaped
  refine share.inHand_reads prover valid lineFound lineServed lineSupplied purpose profile
    handles openings signature hearer decision item length shaped verify built checked naturals
    counted claim typed line writes most ratio within submitted
    (share.inHand_named purpose profile handles openings signature hearer decision item length
      verify built checked hearerPlain naturals counted claim claimData
      submitted.2.1) lineCache hashCache fun read lineAfter => ?_
  refine share.compared prover valid shape declared
    ((shape.types declared).1.symm.trans share.answerIs) most profile hearer decision naturals
    claim submitted.1.data.toList submitted.2.1 read.val ?_ lineAfter hashCache
  have bound : Effects.Only [] (meaning a.library.interpretation
      (decidingUnder code (Deployment.codeVocabulary decision) signature decision
        (answersOf code (Deployment.codeVocabulary decision) handles openings kind item length)
        handles openings) naturals
      [encode a.library.interpretation.carrier claim submitted.2.1,
        .tuple [read.val.1, encode a.library.interpretation.carrier _ read.val.2.val]]) :=
    Effects.of_checked a.library.interpretation false _ deciding naturals _
  exact ((congrArg (Effects.Only []) (share.deciding_meaning (Deployment.codeVocabulary decision)
    signature decision handles openings item length shaped held naturals counted answered
    (encode a.library.interpretation.carrier claim submitted.2.1) read.val.1
    read.val.2.val)).mp bound).of_map

/-- **The law of a provider's code from its positional reading alone**, at a share of a
commitment at a kind of fixed vectors and the commitment's provider at any prover's side, at the
count of openings of the kind's one label: the comparison of the law is
`CommitmentShare.reads`, so the law of a provider's code
(`QuodLibrary.Provider.providerCodeLaw`) is that comparison and the reading of the compiled
hearing by position (`CommitmentShare.reading`). -/
noncomputable def CommitmentShare.lawOfReading {kind : KindDecl}
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (share : CommitmentShare a code C ⟨kind.key, [], []⟩)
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
    (checked : verify.checked v = true)
    (hearerPlain : hearer.makesNoHandle = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    (claimData : claim.isData = true)
    (line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray)
    (writes : line.write = taggedLine a.library.interpretation
      (providerRoot code purpose profile lineWidth lineCapacity handles openings signature
        hearer decision kind item length) profile naturals claim)
    (reading : PositionalReading
      (wireHearing a (C.provider prover)
        (heardBack a.library.interpretation share.comBack share.openedBack ⟨kind.key, [], []⟩)
        profile
        (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
          (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
          openings)
        naturals claim)
      (compiledHearing a (C.provider prover) (openingsAt ⟨kind.key, [], []⟩ openings) profile
        hearer decision naturals claim)) :
    ProviderCodeLaw a (C.provider prover)
      (heardBack a.library.interpretation share.comBack share.openedBack ⟨kind.key, [], []⟩)
      (openingsAt ⟨kind.key, [], []⟩ openings) profile hearer decision
      (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
        (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
        openings)
      verify naturals claim line where
  reading := reading
  reads := fun ratio within submitted lineCache hashCache =>
    share.reads prover valid lineFound lineServed lineSupplied purpose profile handles openings
      signature hearer decision item length shaped verify built checked
      hearerPlain naturals counted claim typed.symm claimData line writes
      (openingsAt ⟨kind.key, [], []⟩ openings) ratio within submitted lineCache hashCache

end Compared

end

end QuodLibrary.Provider
