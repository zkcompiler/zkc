module

public import QuodLibrary.Provider.Compared
public import QuodLibrary.Provider.Reader
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Types.Instantiate

/-!
# The positional reading of a provider's code, and its law

The law of a provider's code (`ProviderCodeLaw`) has two parts: the hearing of wire messages
reads the compiled hearing by position, and the verifier in hand accepts at most as often as
the compiled interaction (`CommitmentShare.reads`). This module proves the first and so the
law (`providerCodeLaw`), for every commitment.

**One equation**: at every claim, the hearing of wire messages of a checked verifier in hand is
the compiled hearing through the reader of each place (`CommitmentShare.wire_through`). A
hearing through a reader reads by position (`PositionalReading.ofReader`), and the reader reads
one to one (`readerAt_oneToOne`), so the equation is the reading
(`CommitmentShare.reading`).

**The equation, node by node** (`receipt_through`): by induction on the stage's hearer under
the typed receipt. A coin is a coin; a public receive reads the chunk at the node's type on
both sides; the kind's receipt hears a commitment at its type and names the handle by the
count, as the positioned hearing names it by the handles before. Where the interaction at
names hears another kind than the code, or more commitments than the receipt has room for, it
rejects, and so does the code. After the hearer come the openings (`openings_through`).

**No admission is assumed.** The code hears a commitment and an opening at nodes that must be
admitted at their types; where one is not, the code faults and the compiled hearing still
hears. Checked code in hand never faults (`meaning_safe`), so the hearing under the receipt is
safe (`hearingUnder_safe`), and safe code hears only at admitted nodes
(`admitted_of_safe_hearAt`).

SKELETON: real.
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum Demonstrandum.Provider OracleSpec OracleComp
  QuodLibrary.Transport

public section

section Hearer

variable {v : Vocabulary} {I : Interpretation v} {D : Type} (profile : Nat) {comG itemG : GroundTy}
  {more : List GroundTy} {handles openings : Nat} (readCom : El I.carrier comG → D)
  (readOpened : El I.carrier (openedG itemG more) → List UInt8)
  (kindAt : List NamedChunk → Option (Option OracleLabel))

/-- **Where the interaction at names rejects, so does the code under the receipt.** A process
whose hearing at names is a rejection at once ends first, and the receipt passes an end on; so
its run under the typed receipt, and then anything, heard over chunks, is a rejection. -/
theorem receipt_rejects (key : Key) {T : Type} (process : Process I (Val I.carrier))
    (state : {state : El I.carrier (stateG comG itemG more handles openings) // Counted state})
    (rest : Val I.carrier ×
      {state : El I.carrier (stateG comG itemG more handles openings) // Counted state} →
        Process I T)
    (safe : Safe I (keyed I [Core.coin.key, Core.receive.key]) (fun _ => True)
      ((simulateQ (typedReceipt key) process).run state >>= rest))
    (rejects : hearingOfBy I (heardChunk I profile) process = .reject) :
    hearingOfBy I (chunkReader I profile)
      ((simulateQ (typedReceipt key) process).run state >>= rest) = .reject := by
  induction process using OracleComp.inductionOn with
  | pure view => exact nomatch rejects
  | query_bind node next _ =>
    cases node with
    | inr which =>
      rw [simulateQ_query_bind, StateT.run_bind, bind_assoc]
      rfl
    | inl operation =>
      have names : hearingOfBy I (heardChunk I profile)
          (liftM ((signature I).query (.inl operation)) >>= next) =
            hearingAtBy I (heardChunk I profile) operation fun reply =>
              hearingOfBy I (heardChunk I profile) (next reply) := rfl
      rw [names] at rejects
      by_cases receives : operation.declaration.key = .ofKind key .receive
      · rw [hearingAtBy_hears _ operation _ (by rw [receives]; rfl)] at rejects
        exact nomatch rejects
      · rw [simulateQ_run_query_bind, bind_assoc] at safe
        have among : operation.declaration.key ∈ [Core.coin.key, Core.receive.key] := by
          simp only [typedReceipt, StateT.run_mk, receives, ↓reduceIte, map_eq_bind_pure_comp]
            at safe
          exact safe.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at among
        rcases among with draws | hears
        · obtain ⟨coin, same⟩ := hearingAtBy_coin (heardChunk I profile) operation
            (fun reply => hearingOfBy I (heardChunk I profile) (next reply)) draws
          rw [same] at rejects
          exact nomatch rejects
        · rw [hearingAtBy_receive _ operation _ hears] at rejects
          exact nomatch rejects

/-- The typed receipt at the kind's receipt: a commitment heard, and at a count below the bound
the handle that the count names with the state after the receipt, a rejection past it. -/
theorem typedReceipt_receives (key : Key) (operation : Operation I)
    (receives : operation.declaration.key = .ofKind key .receive)
    (state : {state : El I.carrier (stateG comG itemG more handles openings) // Counted state}) :
    (typedReceipt key (.inl operation)).run state =
      (hearAt I comG fun heard =>
        if below : natOf (firstOf (itemsOf state.val)) < handles then
          (fun reply : (signature I).Range (.inl operation) =>
            (reply, (⟨stateReceived state.val heard, state.property.received below heard⟩ :
              {state : El I.carrier (stateG comG itemG more handles openings) //
                Counted state}))) <$>
            (orEnd (inScope (decode I.carrier operation.reply
              (.handle key [] [] (natOf (firstOf (itemsOf state.val)))))) :
                Process I ((signature I).Range (.inl operation)))
        else exit .reject :
          Process I ((signature I).Range (.inl operation) ×
            {state : El I.carrier (stateG comG itemG more handles openings) //
              Counted state})) := by
  simp only [typedReceipt, StateT.run_mk, receives, ↓reduceIte]

/-- The typed receipt at any other operation: the operation performed, the state kept. -/
theorem typedReceipt_other (key : Key) (operation : Operation I)
    (other : ¬ operation.declaration.key = .ofKind key .receive)
    (state : {state : El I.carrier (stateG comG itemG more handles openings) // Counted state}) :
    (typedReceipt key (.inl operation)).run state =
      ((fun reply : (signature I).Range (.inl operation) => (reply, state)) <$>
        (liftM ((signature I).query (.inl operation)) :
          Process I ((signature I).Range (.inl operation))) :
          Process I ((signature I).Range (.inl operation) ×
            {state : El I.carrier (stateG comG itemG more handles openings) //
              Counted state})) := by
  simp only [typedReceipt, StateT.run_mk, other, ↓reduceIte]
  rfl

/-- **The hearer under the typed receipt, node by node, is the interaction at names through the
reader.** By induction on the hearer's process, at every state that counts its handles and every
place whose named values hold as many handles as the state counts, where the interaction at
names hears the kinds that `kindAt` gives from the place on and at most as many commitments as
the receipt has room for, and the run under the receipt and then what follows is safe within
the two public operations: its hearing over chunks is the positioned hearing of the interaction
at names from the handles made, and then what follows there, through the reader from the place.

At the kind's receipt the code hears a commitment at its type: the node is admitted, since the
run is safe. Where the place is of a commitment of the label, the reader reads the same chunk at
the same type; the receipt names the handle by the count, which is the number of handles before
the place, and makes one more handle. Where the place is of any other kind, or the count is
past the bound, both sides reject. At a public receive the reply is of data, so the chunk is
read as a plain value on both sides; at a coin both sides draw. -/
theorem receipt_through {kind : KindDecl} {item : Ty} {length : Nat}
    (shape : VectorShape kind item length) (declared : v.kind? kind.key = some kind)
    {T : Type}
    (rest : Val I.carrier ×
      {state : El I.carrier (stateG comG itemG more handles openings) // Counted state} →
        Process I T)
    (after : Val I.carrier × Handles OracleLabel (fun _ => D) →
      Hearing (Heard (List UInt8) OracleLabel fun _ => D) (CoinTypeOf v) (CoinOf I) T)
    (tail : ∀ view state place, kindAt (namedPlace kindAt place) = none →
      Safe I (keyed I [Core.coin.key, Core.receive.key]) (fun _ => True) (rest (view, state)) →
      hearingOfBy I (chunkReader I profile) (rest (view, state)) =
        Hearing.through (readerAt I profile readCom readOpened ⟨kind.key, [], []⟩ kindAt) place
          (after (view, madeOf readCom ⟨kind.key, [], []⟩ state.val state.property)))
    (process : Process I (Val I.carrier)) :
    ∀ (state : {state : El I.carrier (stateG comG itemG more handles openings) // Counted state})
      (place : List (List UInt8)),
      (Heard.handles (namedPlace kindAt place)).length = natOf (firstOf (itemsOf state.val)) →
      Hearing.KindsByPlace Heard.kind kindAt (namedPlace kindAt place)
        (hearingOfBy I (heardChunk I profile) process) →
      (hearingOfBy I (heardChunk I profile) process).HandlesAtMost
        (handles - natOf (firstOf (itemsOf state.val))) →
      Safe I (keyed I [Core.coin.key, Core.receive.key]) (fun _ => True)
        ((simulateQ (typedReceipt kind.key) process).run state >>= rest) →
      hearingOfBy I (chunkReader I profile)
          ((simulateQ (typedReceipt kind.key) process).run state >>= rest) =
        Hearing.through (readerAt I profile readCom readOpened ⟨kind.key, [], []⟩ kindAt) place
          (((hearingOfBy I (heardChunk I profile) process).positioned
            (madeOf readCom ⟨kind.key, [], []⟩ state.val state.property)).bind after) := by
  induction process using OracleComp.inductionOn with
  | pure view =>
    intro state place _ kinds _ safe
    rw [simulateQ_pure, StateT.run_pure, pure_bind] at safe ⊢
    exact tail view state place kinds safe
  | query_bind node next ih =>
    intro state place counts kinds bounded safe
    cases node with
    | inr which =>
      rw [simulateQ_query_bind, StateT.run_bind, bind_assoc]
      rfl
    | inl operation =>
      have names : hearingOfBy I (heardChunk I profile)
          (liftM ((signature I).query (.inl operation)) >>= next) =
            hearingAtBy I (heardChunk I profile) operation fun reply =>
              hearingOfBy I (heardChunk I profile) (next reply) := rfl
      rw [names] at kinds bounded ⊢
      rw [simulateQ_run_query_bind] at safe ⊢
      rw [bind_assoc] at safe ⊢
      by_cases receives : operation.declaration.key = .ofKind kind.key .receive
      · have replyIs := vectorReceive_reply shape declared operation receives
        rw [hearingAtBy_hears _ operation _ (by rw [receives]; rfl)] at kinds bounded ⊢
        obtain ⟨found, atPlace, rule⟩ := kinds
        rw [typedReceipt_receives kind.key operation receives state] at safe ⊢
        rw [hearAt_bind] at safe
        have comAdmitted := admitted_of_safe_hearAt _ _ safe
        rw [hearAt_admitted comAdmitted] at safe
        rw [hearAt_bind, hearingOfBy_hearAt _ comG comAdmitted]
        simp only [Hearing.positioned, Hearing.bind, Hearing.through]
        refine congrArg Hearing.hear (funext fun said => ?_)
        have named : ∀ name, heardChunk I profile operation.reply
            (.oracle ⟨kind.key, [], []⟩ name) =
              decode I.carrier operation.reply (.handle kind.key [] [] name) := fun _ => rfl
        have plainNone : ∀ chunk, heardChunk I profile operation.reply (.plain chunk) = none := by
          intro chunk
          rw [replyIs]
          exact heardChunk_handle I profile ⟨kind.key, [], []⟩ (.plain chunk) (by simp [Heard.kind])
        by_cases isLabel : found = some ⟨kind.key, [], []⟩
        · subst isLabel
          have reader : readerAt I profile readCom readOpened ⟨kind.key, [], []⟩ kindAt place said =
              (chunkReader I profile comG said).map fun com =>
                .oracle ⟨kind.key, [], []⟩ (readCom com) := by
            rw [readerAt, atPlace]
            simp only [↓reduceIte]
          rw [reader]
          cases read : chunkReader I profile comG said with
          | none => rfl
          | some value =>
            simp only [Option.map_some, Option.elim_some, Heard.handles, Heard.named, madeOf_length,
              named]
            by_cases below : natOf (firstOf (itemsOf state.val)) < handles
            · cases decoded : decode I.carrier operation.reply
                  (.handle kind.key [] [] (natOf (firstOf (itemsOf state.val)))) with
              | none =>
                simp only [below, ↓reduceDIte, inScope, orEnd, map_eq_bind_pure_comp, exit_bind,
                  hearingOfBy_exit]
                rfl
              | some reply =>
                simp only [below, ↓reduceDIte, inScope, orEnd]
                rw [← madeOf_received readCom _ state.val state.property below value]
                have stepped : namedPlace kindAt (place ++ [said]) =
                    namedPlace kindAt place ++
                      [.oracle ⟨kind.key, [], []⟩ (natOf (firstOf (itemsOf state.val)))] := by
                  rw [namedPlace_snoc, namedStep, atPlace, counts]
                refine ih reply ⟨stateReceived state.val value,
                  state.property.received below value⟩ (place ++ [said]) ?_ ?_ ?_ ?_
                · rw [stepped, Heard.handles_append, List.length_append, counts]
                  rfl
                · rw [stepped]
                  have here := (rule (.oracle ⟨kind.key, [], []⟩
                    (natOf (firstOf (itemsOf state.val))))).2
                  simp only [named, decoded] at here
                  exact here
                · have here := (bounded.2 ⟨kind.key, [], []⟩
                    (natOf (firstOf (itemsOf state.val)))).2
                  simp only [named, decoded] at here
                  exact here
                · have here := safe.2 value
                  simp only [below, ↓reduceDIte, decoded, inScope, orEnd] at here
                  exact here
            · simp only [below, ↓reduceDIte, exit_bind, hearingOfBy_exit]
              have dead := (bounded.2 ⟨kind.key, [], []⟩
                (natOf (firstOf (itemsOf state.val)))).1 (by omega)
              simp only [named] at dead
              rw [dead]
              rfl
        · have dead := fun name => (rule (.oracle ⟨kind.key, [], []⟩ name)).1
            (fun same => isLabel same.symm)
          simp only [named] at dead
          refine Eq.trans (?_ : _ = Hearing.reject) (Eq.symm ?_)
          · cases read : chunkReader I profile comG said with
            | none => rfl
            | some value =>
              simp only []
              by_cases below : natOf (firstOf (itemsOf state.val)) < handles
              · cases decoded : decode I.carrier operation.reply
                    (.handle kind.key [] [] (natOf (firstOf (itemsOf state.val)))) with
                | none =>
                  simp only [below, ↓reduceDIte, inScope, orEnd, map_eq_bind_pure_comp, exit_bind,
                    hearingOfBy_exit]
                | some reply =>
                  simp only [below, ↓reduceDIte, inScope, orEnd]
                  refine receipt_rejects profile kind.key (next reply) _ rest ?_ ?_
                  · have here := safe.2 value
                    simp only [below, ↓reduceDIte, decoded, inScope, orEnd] at here
                    exact here
                  · have here := dead (natOf (firstOf (itemsOf state.val)))
                    simp only [decoded] at here
                    exact here
              · simp only [below, ↓reduceDIte, exit_bind, hearingOfBy_exit]
          · rw [readerAt, atPlace]
            cases found with
            | none =>
              simp only [Option.elim_some, Heard.handles, Heard.named, plainNone, List.append_nil,
                Hearing.positioned, Hearing.bind, Hearing.through]
            | some other =>
              have differs : ¬ other = ⟨kind.key, [], []⟩ := fun same =>
                isLabel (congrArg some same)
              simp only [differs, ↓reduceIte, Option.elim_none]
      · rw [typedReceipt_other kind.key operation receives state] at safe ⊢
        rw [map_eq_bind_pure_comp, bind_assoc] at safe ⊢
        simp only [Function.comp, pure_bind] at safe ⊢
        have among : operation.declaration.key ∈ [Core.coin.key, Core.receive.key] := safe.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at among
        rcases among with draws | hears
        · obtain ⟨coin, same⟩ := hearingAtBy_coin (heardChunk I profile) operation
            (fun reply => hearingOfBy I (heardChunk I profile) (next reply)) draws
          rw [same] at kinds bounded ⊢
          obtain ⟨coin', same'⟩ := hearingAtBy_coin (chunkReader I profile) operation
            (fun reply => hearingOfBy I (chunkReader I profile)
              ((simulateQ (typedReceipt kind.key) (next reply)).run state >>= rest)) draws
          refine same'.trans ?_
          simp only [Hearing.positioned, Hearing.bind, Hearing.through]
          refine congrArg (Hearing.coin _) (funext fun value => ?_)
          exact ih value state place counts (kinds value) (bounded value) (safe.2 value)
        · rw [hearingAtBy_receive _ operation _ hears] at kinds bounded ⊢
          obtain ⟨found, atPlace, rule⟩ := kinds
          have data : operation.reply.isData = true :=
            Execution.ordinaryReply operation (by rw [hears]; rfl)
          refine (hearingAtBy_receive (chunkReader I profile) operation
            (fun reply => hearingOfBy I (chunkReader I profile)
              ((simulateQ (typedReceipt kind.key) (next reply)).run state >>= rest)) hears).trans ?_
          simp only [Hearing.positioned, Hearing.bind, Hearing.through]
          refine congrArg Hearing.hear (funext fun said => ?_)
          have plain : heardChunk I profile operation.reply (.plain said) =
              chunkReader I profile operation.reply said := by
            simp only [heardChunk]
            cases chunkReader I profile operation.reply said with
            | none => rfl
            | some value => simp [holdsHandle_encode _ _ data value]
          have noOracle : ∀ label name,
              heardChunk I profile operation.reply (.oracle label name) = none := by
            intro label name
            cases decoded : decode I.carrier operation.reply
                (.handle label.kind label.naturals label.types name) with
            | none => exact decoded
            | some value =>
              have handle := decode_handle operation.reply (by rw [decoded]; rfl)
              rw [handle] at data
              exact nomatch data
          rw [readerAt, atPlace]
          cases found with
          | none =>
            simp only [Option.elim_some, Heard.handles, Heard.named, List.append_nil, plain]
            cases read : chunkReader I profile operation.reply said with
            | none => rfl
            | some value =>
              simp only []
              have stepped : namedPlace kindAt (place ++ [said]) =
                  namedPlace kindAt place ++ [.plain said] := by
                rw [namedPlace_snoc, namedStep, atPlace]
              refine ih value state (place ++ [said]) ?_ ?_ ?_ (safe.2 value)
              · rw [stepped, Heard.handles_append, List.length_append, counts]
                rfl
              · rw [stepped]
                have here := (rule (.plain said)).2
                simp only [plain, read] at here
                exact here
              · have here := bounded.1 said
                simp only [plain, read] at here
                exact here
          | some other =>
            refine Eq.trans (?_ : _ = Hearing.reject) (Eq.symm ?_)
            · cases read : chunkReader I profile operation.reply said with
              | none => rfl
              | some value =>
                simp only []
                refine receipt_rejects profile kind.key (next value) state rest (safe.2 value) ?_
                have here := (rule (.plain said)).1 (by simp [Heard.kind])
                simp only [plain, read] at here
                exact here
            · by_cases same : other = ⟨kind.key, [], []⟩
              · simp only [same, ↓reduceIte]
                cases chunkReader I profile comG said with
                | none => rfl
                | some com =>
                  simp only [Option.map_some, Option.elim_some, Heard.named, noOracle]
                  rfl
              · simp only [same, ↓reduceIte]
                rfl

/-- **The typed hearing over chunks, read back, is the compiled hearing through the reader**:
the hearer under the typed receipt from the state of no handle is the positioned hearing of the
interaction at names from no handle (`receipt_through`), and the openings of the handles made
are the theory's (`openings_through`). -/
theorem typedHearing_through {kind : KindDecl} {item : Ty} {length : Nat}
    (shape : VectorShape kind item length) (declared : v.kind? kind.key = some kind)
    (hearer : Process I (Val I.carrier))
    (kinds : Hearing.KindsByPlace Heard.kind kindAt []
      (hearingOfBy I (heardChunk I profile) hearer))
    (bounded : (hearingOfBy I (heardChunk I profile) hearer).HandlesAtMost handles)
    (safe : Safe I (keyed I [Core.coin.key, Core.receive.key]) (fun _ => True)
      (typedHearing (comG := comG) (itemG := itemG) (more := more) (handles := handles)
        (openings := openings) kind.key hearer)) :
    (hearingOfBy I (chunkReader I profile)
        (typedHearing (comG := comG) (itemG := itemG) (more := more) (handles := handles)
          (openings := openings) kind.key hearer)).map
        (readBack readCom readOpened ⟨kind.key, [], []⟩) =
      Hearing.through (readerAt I profile readCom readOpened ⟨kind.key, [], []⟩ kindAt) []
        (((hearingOfBy I (heardChunk I profile) hearer).positioned []).bind fun transcript =>
          ((hearEach (transcript.2.map fun handle =>
            openingsAt ⟨kind.key, [], []⟩ openings handle.1)).reading plainOnly).map
              fun opened => (transcript, opened)) := by
  have mapped : Safe I (keyed I [Core.coin.key, Core.receive.key]) (fun _ => True)
      (readBack readCom readOpened ⟨kind.key, [], []⟩ <$>
        typedHearing (comG := comG) (itemG := itemG) (more := more) (handles := handles)
          (openings := openings) kind.key hearer) :=
    safe_map I safe fun _ _ => True.intro
  rw [typedHearing, map_bind] at mapped
  rw [← hearingOfBy_map, typedHearing, map_bind]
  simp only [Functor.map_map] at mapped ⊢
  exact receipt_through profile readCom readOpened kindAt shape declared _ _
    (fun view state place ended safeTail => openings_through profile readCom readOpened kindAt _
      view state place ended safeTail)
    hearer ⟨stateStart, counted_start⟩ [] rfl kinds bounded mapped

end Hearer

/-! ## The hearing of wire messages of the verifier in hand -/

section Reading

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [DecidableEq D] [SampleableType D]
  {a : ProviderTable v ByteArray (QuodLibrary.Transport.Seed lineWidth lineCapacity) A D}
  {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload}

/-- **The hearing under the receipt of a checked verifier in hand is safe within the two public
operations**, at naturals of the stage's count and a claim of the stage's type: checked code in
hand is safe at values that read at its parameters (`meaning_safe`), and the claim's type, read
at the instance of no naturals, is the stage's, which the check of the definition has in
scope. -/
theorem hearingUnder_safe {I : Interpretation v} (code : CommitmentCode) (vocabulary : Vocabulary)
    (signature : DescriptionSignature) (hearer : Resolved) (receipt : ResolvedPackage)
    (handles openings : Nat)
    (checked : (hearingUnder code vocabulary signature hearer receipt handles
      openings).checked v = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim) (stated : El I.carrier claim) :
    Safe I (keyed I [Core.coin.key, Core.receive.key]) (fun _ => True)
      (meaning I (hearingUnder code vocabulary signature hearer receipt handles openings)
        naturals [encode I.carrier claim stated]) := by
  have written : signature.claim.wellScoped signature.naturals [] 0 = true := by
    have parts := checked
    simp only [hearingUnder, Resolved.checked, Bool.and_eq_true] at parts
    obtain ⟨_, -, passed⟩ := ok_of_bind (ok_of_passed parts.1.1.1.2)
    obtain ⟨_, rules, -⟩ := ok_of_bind passed
    have scope := holds_of_firstRefused _ rules _ (List.mem_append_right _ List.mem_cons_self)
    simp only [Signature.scoped, providerHearing, List.all_cons, Bool.and_eq_true] at scope
    exact Vocabulary.wellScoped_of_forms scope.1.2.1
  have reads : ReadsAll I (groundAll naturals [] []
      (hearingUnder code vocabulary signature hearer receipt handles
        openings).signature.parameters) [encode I.carrier claim stated] := by
    show (decodeAll I.carrier [(signature.claim.atInstance 0 []).eval naturals [] []]
      [encode I.carrier claim stated]).isSome = true
    rw [Ty.eval_atInstance signature.claim 0 [] [] signature.naturals 0 written rfl rfl naturals
      [] []]
    have same : signature.claim.eval (naturals.drop 0)
        (([] : List Ty).map (Ty.family (naturals.take 0) [] [])) [] = claim := typed
    rw [same]
    simp only [decodeAll, decode_encode]
    rfl
  exact safe_mono I (meaning_safe I false _ checked naturals _
    (counted.trans (Nat.zero_add _).symm) reads) (fun _ allowed => allowed)
    (fun _ _ => True.intro)

/-- **The hearing of wire messages of a checked verifier in hand is the compiled hearing
through the reader**, at every claim: the hearing of wire messages is the typed hearing over
chunks read back (`CommitmentShare.inHand_wire`), and that is the compiled hearing through the
reader (`typedHearing_through`), since the hearing under the receipt is safe
(`hearingUnder_safe`). -/
theorem CommitmentShare.wire_through {kind : KindDecl}
    (share : CommitmentShare a code C ⟨kind.key, [], []⟩)
    (prover : Hashed.Prover A D (List UInt8) OracleLabel
      (QueryPosition a.library.interpretation) Payload (CoinOf a.library.interpretation))
    (purpose : List UInt8) (profile handles openings : Nat) (signature : DescriptionSignature)
    (hearer decision : Resolved) (item : Ty) (length : Nat)
    (shaped : vectorKind? kind = some (item, length)) (verify : Resolved)
    (built : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true) (hearerChecked : hearer.checked v = true)
    (hearerPlain : hearer.makesNoHandle = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    (claimData : claim.isData = true)
    (kindAt : El a.library.interpretation.carrier claim →
      List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option OracleLabel))
    (kinds : (namesOf a.library.interpretation profile hearer decision naturals
      claim).KindsByPlace kindAt)
    (bounded : ∀ stated, ((namesOf a.library.interpretation profile hearer decision naturals
      claim).hearing stated).HandlesAtMost handles)
    (stated : El a.library.interpretation.carrier claim) :
    wireHearing a (C.provider prover)
        (heardBack a.library.interpretation share.comBack share.openedBack ⟨kind.key, [], []⟩)
        profile
        (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
          (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
          openings)
        (verdictUnder code (Deployment.codeVocabulary decision) signature
          (decidingUnder code (Deployment.codeVocabulary decision) signature decision
            (answersOf code (Deployment.codeVocabulary decision) handles openings kind item
              length) handles openings)
          handles openings) naturals claim stated =
      Hearing.through (readerAt a.library.interpretation profile share.readCom share.readOpened
          ⟨kind.key, [], []⟩ (kindAt stated)) []
        (compiledHearing a (C.provider prover) (openingsAt ⟨kind.key, [], []⟩ openings) profile
          hearer decision naturals claim stated) := by
  obtain ⟨held, hearing, deciding⟩ := providerInHand_checked code purpose profile handles
    openings signature hearer decision kind item length verify built checked
  have provided := receiptOf_held code _ signature hearer handles openings kind hearing
  obtain ⟨receipt, received⟩ := receiptOf_installed a.library.interpretation code
    (Deployment.codeVocabulary decision) handles openings kind provided
  have declared : v.kind? kind.key = some kind :=
    Vocabulary.kind?_of_holds provided (by simp [providerVocabulary])
  have shape := vectorShape shaped
  have named : ∀ heard ∈ support (typedHearing (comG := share.comG) (itemG := share.itemG)
      (more := share.more) (handles := handles) (openings := openings) kind.key
      (meaning a.library.interpretation hearer naturals
        [encode a.library.interpretation.carrier claim stated])), Named heard :=
    share.inHand_named purpose profile handles openings signature hearer decision
      item length verify built checked hearerChecked hearerPlain naturals counted claim claimData
      stated
  have safe := hearingUnder_safe (I := a.library.interpretation) code
    (Deployment.codeVocabulary decision) signature hearer
    (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles openings
    hearing naturals counted claim typed stated
  rw [share.hearing_meaning (Deployment.codeVocabulary decision) signature hearer handles
    openings held naturals counted received _] at safe
  have plain := safe_of_map safe
  rw [share.inHand_wire prover (Deployment.codeVocabulary decision) signature hearer _ profile
    handles openings held naturals counted received claim stated named]
  have values : (hearingOfBy a.library.interpretation
      (chunkReader a.library.interpretation profile)
      (namedHearing kind.key (meaning a.library.interpretation hearer naturals
        [encode a.library.interpretation.carrier claim stated]) named)).map
        (fun heard => readBack share.readCom share.readOpened ⟨kind.key, [], []⟩ heard.val) =
      (hearingOfBy a.library.interpretation (chunkReader a.library.interpretation profile)
        (typedHearing (comG := share.comG) (itemG := share.itemG) (more := share.more)
          (handles := handles) (openings := openings) kind.key
          (meaning a.library.interpretation hearer naturals
            [encode a.library.interpretation.carrier claim stated]))).map
        (readBack share.readCom share.readOpened ⟨kind.key, [], []⟩) := by
    rw [← namedHearing_val kind.key _ named, hearingOfBy_map, Hearing.map_map]
    rfl
  rw [values]
  exact typedHearing_through profile share.readCom share.readOpened (kindAt stated) shape
    declared _ (kinds stated) (bounded stated) plain


/-- **The positional reading of a provider's code**, at a share of a commitment at a kind of
fixed vectors and the commitment's provider at any prover's side: the hearing of wire messages
of a checked verifier in hand reads the compiled hearing by position, through the reader of
each place, where the interaction at names hears at each place a kind fixed by the named values
before it and at most as many commitments as the receipt keeps handles, and the formats at the
profile accept nothing but what they write. -/
noncomputable def CommitmentShare.reading {kind : KindDecl}
    (share : CommitmentShare a code C ⟨kind.key, [], []⟩)
    (prover : Hashed.Prover A D (List UInt8) OracleLabel
      (QueryPosition a.library.interpretation) Payload (CoinOf a.library.interpretation))
    (purpose : List UInt8) (profile handles openings : Nat) (signature : DescriptionSignature)
    (hearer decision : Resolved) (item : Ty) (length : Nat)
    (shaped : vectorKind? kind = some (item, length)) (verify : Resolved)
    (built : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true) (hearerChecked : hearer.checked v = true)
    (hearerPlain : hearer.makesNoHandle = true) (naturals : List Nat)
    (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    (claimData : claim.isData = true)
    (kindAt : El a.library.interpretation.carrier claim →
      List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option OracleLabel))
    (kinds : (namesOf a.library.interpretation profile hearer decision naturals
      claim).KindsByPlace kindAt)
    (bounded : ∀ stated, ((namesOf a.library.interpretation profile hearer decision naturals
      claim).hearing stated).HandlesAtMost handles)
    (canonical : a.library.interpretation.formats.canonical profile) :
    PositionalReading
      (wireHearing a (C.provider prover)
        (heardBack a.library.interpretation share.comBack share.openedBack ⟨kind.key, [], []⟩)
        profile
        (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
          (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
          openings)
        (verdictUnder code (Deployment.codeVocabulary decision) signature
          (decidingUnder code (Deployment.codeVocabulary decision) signature decision
            (answersOf code (Deployment.codeVocabulary decision) handles openings kind item
              length) handles openings)
          handles openings) naturals claim)
      (compiledHearing a (C.provider prover) (openingsAt ⟨kind.key, [], []⟩ openings) profile
        hearer decision naturals claim) :=
  PositionalReading.ofEquation _ _
    (fun stated => readerAt a.library.interpretation profile share.readCom share.readOpened
      ⟨kind.key, [], []⟩ (kindAt stated))
    (fun stated place said said' message found found' =>
      readerAt_oneToOne a.library.interpretation profile share.readCom share.readOpened
        ⟨kind.key, [], []⟩ (kindAt stated) canonical share.com_injective share.opened_injective
        place said said' message found found')
    (share.wire_through prover purpose profile handles openings signature hearer decision item
      length shaped verify built checked hearerChecked hearerPlain naturals counted claim typed
      claimData kindAt kinds bounded)

end Reading

/-! ## The law -/

section Law

variable {v : Vocabulary} {lineWidth lineCapacity : Nat} {A D : Type} [DecidableEq A]
  [DecidableEq D] [SampleableType D]

/-- **The law of the provider's code at the verifier that the reader gives**, for every
commitment. At a view of an assembly whose first service is the line's hash at the deployment's
sizes, supplied by the line's unit, and whose second is the commitment's hash; at a commitment's
code and its share at the kind's label; at a kind of fixed vectors of an item and a length;
where the stage's hearer, before the receipt is under it, is checked and makes no handle
itself, and the claim's type is of data; where the reader gives a verifier of the stage's
hearer and decision that is checked, at naturals of the stage's count and its claim's type; at
a line that writes a tagged claim and chunks as the tagged line at the root of that verifier;
where what the stage's interaction at names hears at a place is fixed by the values heard
before it, so that a reader by position can read each chunk; where it hears at most as many
commitments as the receipt keeps handles; and where the formats at the profile accept nothing
but what they write: the hearing under the receipt, the verdict after it and the verifier obey
the law of the provider's code, over the commitment's provider at any prover's side, the kind's
label and the openings of each handle, at acceptance. Nothing is asked of whether the
verifier's code can stop: a stop is no acceptance.

The reading is `CommitmentShare.reading` and the comparison `CommitmentShare.reads`. -/
noncomputable def providerCodeLaw
    (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) A D)
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (hash lineWidth lineCapacity).key =
      some (hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [port lineWidth lineCapacity] (linePort a.library.interpretation lineFound))
    (lineSupplied : QuodLibrary.Transport.entry a.library.carrier lineWidth lineCapacity ∈
      a.library.units)
    (code : CommitmentCode) {Payload : OracleLabel → Type}
    (C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      (AnswerOf a.library.interpretation) Payload)
    (prover : Hashed.Prover A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
      Payload (CoinOf a.library.interpretation))
    (purpose : List UInt8) (profile handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (share : CommitmentShare a code C ⟨kind.key, [], []⟩) (verify : Resolved)
    (inHand : providerInHand code purpose profile lineWidth lineCapacity handles openings
      signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true)
    (naturals : List Nat) (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    (claimData : claim.isData = true) (hearerChecked : hearer.checked v = true)
    (hearerPlain : hearer.makesNoHandle = true)
    (line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray)
    (writes : line.write = taggedLine a.library.interpretation
      (providerRoot code purpose profile lineWidth lineCapacity handles openings signature
        hearer decision kind item length) profile naturals claim)
    (kindAt : El a.library.interpretation.carrier claim →
      List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option OracleLabel))
    (kinds : (namesOf a.library.interpretation profile hearer decision naturals
      claim).KindsByPlace kindAt)
    (bounded : ∀ stated, ((namesOf a.library.interpretation profile hearer decision naturals
      claim).hearing stated).HandlesAtMost handles)
    (canonical : a.library.interpretation.formats.canonical profile) :
    ProviderCodeLaw a (C.provider prover)
      (heardBack a.library.interpretation share.comBack share.openedBack ⟨kind.key, [], []⟩)
      (openingsAt ⟨kind.key, [], []⟩ openings) profile hearer decision
      (hearingUnder code (Deployment.codeVocabulary decision) signature hearer
        (receiptOf code (Deployment.codeVocabulary decision) handles openings kind) handles
        openings)
      (verdictUnder code (Deployment.codeVocabulary decision) signature
        (decidingUnder code (Deployment.codeVocabulary decision) signature decision
          (answersOf code (Deployment.codeVocabulary decision) handles openings kind item
            length) handles openings)
        handles openings)
      verify naturals claim line :=
  share.lawOfReading prover valid lineFound lineServed lineSupplied purpose profile handles
    openings signature hearer decision item length shaped verify inHand checked hearerChecked
    hearerPlain naturals counted claim typed claimData line writes
    (share.reading prover purpose profile handles openings signature hearer decision item length
      shaped verify inHand checked hearerChecked hearerPlain naturals counted claim typed
      claimData kindAt kinds bounded canonical)

end Law

end

end QuodLibrary.Provider
