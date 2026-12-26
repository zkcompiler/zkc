module

public import QuodLibrary.Transport.Opening.Accepts
public import QuodLibraryTests.HashTree.Shares
public import QuodLibraryTests.Transport.Opening.Contrasts
public import QuodLibraryTests.Transport.Opening.InHandReads

/-! The honest run of the two wrappers in hand at the test library's stage, at its tree and at its
payload in the clear.

**The premises of the stage.** A slot of the line gives the one coin that the hearing draws
(`permitted`). The speaker asks no sample, so at every tape it is itself (`speaker_resolved`), and
at names it says its vector as the kind's oracle message and awaits the coin (`tree_names`,
`clear_names`). So at any coins chosen along the path it ends the hearing, and the decision, which
asks the payload twice at the position and compares nothing, gives the unit there (`speaker_ends`,
`endsAt_of_told`). At every table of cells the programs of each use are the theory's prover
(`Tree.commitsTable`, `Clear.commitsTable`).

**Acceptance** (`Tree.inHand_accepts`, `Clear.inHand_accepts`): `accepts_of_inHand` at the stage,
with every premise had from the stage's own facts.

**Control** (`zeros`): the payload in the clear with a commit that gives three zeros. Of the
premises of `accepts_of_inHand` one fails at it, `commits`: the programs of that code are `discard`
(`zeros_shares`), which at no table are the prover's (`zeros_commits`). Every other premise holds:
those on the rules, the prover, the test, the programs and the speaking group by `zeros_rest`, over
the grounds of the payload in the clear (`zeros_grounds`), and the others where
`zeros_accepts_of_commits` gives them. The conclusion is false of it: from the cache of the line's
hash `fixedLine`, the honest run of the vector `5, 9, 4` ends in a refusal with certainty
(`zeros_refused`, `zeros_unaccepted`). -/

@[expose] public section

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

/-! ## The slots -/

/-- **A slot of one byte gives the coin of the hearing**, and a block of the hearing draws one. -/
theorem permitted (stated : El J.carrier claim) :
    (names.hearing stated).permits (fun type => slotSupports J 1 type = true) 1 := by
  rw [hearing]
  intro m
  unfold afterHandle
  cases acceptedHandle m with
  | none => trivial
  | some _ => exact ⟨by decide +kernel, fun _ => trivial⟩

/-! ## The speaker at names ends the hearing -/

section Speaks

variable {uses : List Use} (serves : (groundsOf uses).serves served = true)

/-- A vector as a payload that is committed at the label served. -/
def sentAt (vector : Vector) : SentOf J (groundsOf uses) served := ⟨vector, serves⟩

/-- What the speaker of the stage says and awaits at names: the kind's oracle message of a vector,
then a coin, and at the end the view of the handle and the coin. -/
def told {ι : Type} {own : OracleSpec.{0, 0} ι} (vector : Vector) :
    Speaking own (Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf J (groundsOf uses))))
      (CoinOf J) (Val J.carrier) :=
  Speaking.say (.oracle served ((), sentAt serves vector)) >>= fun _ =>
  Speaking.await draw >>= fun drawn : Fin 3 =>
  pure (.tuple [.handle Tag [] [] 0, .nat drawn.val])

/-- `told`, run at any answers of its own operations and at coins chosen as a function of the path,
gives the view of the handle and the coin chosen, along the path of its vector and the coin. -/
theorem told_said {ι : Type} {own : OracleSpec.{0, 0} ι} (answer : QueryImpl own Option)
    (choose : Path (Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf J (groundsOf uses))))
      (CoinTypeOf (jointAt 3)) (CoinOf J) → (type : CoinTypeOf (jointAt 3)) → CoinOf J type)
    (vector : Vector) :
    ∃ drawn : Fin 3, Speaking.said answer (fun path type => some (choose path type))
        (told serves vector) [] =
      some (.tuple [.handle Tag [] [] 0, .nat drawn.val],
        [.heard (.oracle served ((), sentAt serves vector)), .coin draw drawn]) :=
  ⟨choose _ draw, rfl⟩

/-- The path of a vector and a coin ends the hearing, with the payload in the clear, at the
transcript of the handle and the coin. -/
theorem told_heard (vector : Vector) (drawn : Fin 3) :
    ((names.over (Provider.Unsalted (SentOf J (groundsOf uses)))).hearing ()).advance
        [.heard (.oracle served ((), sentAt serves vector)), .coin draw drawn] =
      some (.done (.tuple [.handle Tag [] [] 0, .nat drawn.val],
        [⟨served, ((), sentAt serves vector)⟩])) := by
  kernel_rfl

/-- **The ideal decision gives the unit at every payload and every position**, whatever the read:
it asks the payload twice at the position and compares nothing. -/
theorem decided (read : (label : OracleLabel) → SentOf J (groundsOf uses) label →
      QueryPosition J label → AnswerOf J label)
    (payload : SentOf J (groundsOf uses) served) (drawn : Fin 3) :
    (names.ideal (fun _ => Unit) read).accepts ()
      (.tuple [.handle Tag [] [] 0, .nat drawn.val], [⟨served, ((), payload)⟩]) (.tuple []) := by
  show _ = _
  fin_cases drawn <;> kernel_rfl

/-- **The speaker of the stage ends the hearing at an accepted transcript**: where a program at
names is what the speaker says of a vector, then at any answers of its own operations and any coins
chosen along the path it gives the view of the transcript at which its path ends the hearing, and
the ideal decision gives a value there. -/
theorem speaker_ends (read : (label : OracleLabel) → SentOf J (groundsOf uses) label →
      QueryPosition J label → AnswerOf J label)
    {ι : Type} {own : OracleSpec.{0, 0} ι} (answer : QueryImpl own Option)
    (choose : Path (Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf J (groundsOf uses))))
      (CoinTypeOf (jointAt 3)) (CoinOf J) → (type : CoinTypeOf (jointAt 3)) → CoinOf J type)
    (vector : Vector) {program : Speaking own
      (Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf J (groundsOf uses)))) (CoinOf J)
      (Val J.carrier)} (same : program = told serves vector) :
    ∃ output, Ends ((names.over (Provider.Unsalted (SentOf J (groundsOf uses)))).hearing ())
      (fun transcript view => view = transcript.1 ∧
        (names.ideal (fun _ => Unit) read).accepts () transcript output)
      (Speaking.said answer (fun path type => some (choose path type)) program []) := by
  subst same
  obtain ⟨drawn, said⟩ := told_said serves answer choose vector
  exact ⟨.tuple [], _, _, _, said, told_heard serves vector drawn, rfl, decided read _ drawn⟩

end Speaks

/-- A speaking group at names over grounds, at a vector and a tape of its samples. -/
noncomputable abbrev atNames (g : Grounds) (speaker : Resolved) (vector : Vector) (tape : Tape J) :=
  (·.1) <$> (simulateQ (speakingNames J g 0) (givenView J <$>
    resolved J tape (meaning J speaker [] [encode J.carrier claim (),
      encode J.carrier witness vector]))).run 0

/-- **The premise `passes` of `accepts_of_inHand` at the stage, at one vector and one tape**: at
every table and every choice of the coins the speaking group at names ends the hearing at a
transcript that the ideal decision gives a value at. -/
def EndsAt {hashes : List (HashService J)} {g : Grounds}
    (P : Opening.Rules (table hashes).prim (ComOf J g) (SentOf J g) (QueryPosition J) (AnswerOf J)
      (EvidenceOf J g))
    (A : Opening.Prover (table hashes).prim (ComOf J g) (SentOf J g) (QueryPosition J)
      (EvidenceOf J g))
    (speaker : Resolved) (vector : Vector) (tape : Tape J) : Prop :=
  ∀ (cells : (index : ByteArray ⊕ HashService.Asked hashes) → (table hashes).Cells.Range index)
    (choose : Path (Heard (List UInt8) OracleLabel (ComOf J g)) (CoinTypeOf (jointAt 3))
      (CoinOf J) → (type : CoinTypeOf (jointAt 3)) → CoinOf J type), ∃ output,
    Ends ((names.over (Provider.Unsalted (SentOf J g))).hearing ())
      (fun transcript view => view = transcript.1 ∧
        (names.ideal (fun _ => Unit) P.read).accepts () transcript output)
      (Speaking.said (fixedAll J ((table hashes).fixedAt cells))
        (fun path type => some (choose (Path.mapHeard
          (Heard.mapHandle (A.root ⟨fun q => cells (.inr q)⟩)) path) type))
        (atNames g speaker vector tape) [])

/-- A speaking group that at names is `told` of a vector, its own or another, ends the hearing. -/
theorem endsAt_of_told {hashes : List (HashService J)} {uses : List Use}
    {P : Opening.Rules (table hashes).prim (ComOf J (groundsOf uses)) (SentOf J (groundsOf uses))
      (QueryPosition J) (AnswerOf J) (EvidenceOf J (groundsOf uses))}
    {A : Opening.Prover (table hashes).prim (ComOf J (groundsOf uses)) (SentOf J (groundsOf uses))
      (QueryPosition J) (EvidenceOf J (groundsOf uses))}
    {speaker : Resolved} {vector spoken : Vector} {tape : Tape J}
    {serves : (groundsOf uses).serves served = true}
    (same : atNames (groundsOf uses) speaker vector tape = told serves spoken) :
    EndsAt P A speaker vector tape :=
  fun _ _ => speaker_ends serves P.read _ _ _ same

/-- A vector, written in the universal form and read back. -/
def reread (vector : Vector) : Vector :=
  (decode J.carrier witness (encode J.carrier witness vector)).get
    ((congrArg Option.isSome (decode_encode J.carrier witness vector)).trans rfl)

/-- A vector read back is the vector. -/
theorem reread_eq (vector : Vector) : reread vector = vector :=
  Option.get_of_eq_some _ (decode_encode J.carrier witness vector)

/-- The speaker of the stage asks no sample, so at every tape it is itself. -/
theorem speaker_resolved (stated known : Val J.carrier) (tape : Tape J) :
    resolved J tape (meaning J (speakerAt 3) [] [stated, known]) =
      meaning J (speakerAt 3) [] [stated, known] :=
  resolved_of_only (by decide +kernel) (speaks stated known) tape

/-- At the grounds of the tree and at every tape, the speaker at names is `told` of its vector. -/
theorem tree_names (vector : Vector) (tape : Tape J) :
    atNames (groundsOf Run.uses) (speakerAt 3) vector tape =
      told (uses := Run.uses) (by decide +kernel) vector := by
  rw [atNames, speaker_resolved]
  refine Eq.trans ?_ (congrArg (told _) (reread_eq vector))
  kernel_rfl

/-- At the grounds of the payload in the clear and at every tape, the speaker at names is `told` of
its vector. -/
theorem clear_names (vector : Vector) (tape : Tape J) :
    atNames (groundsOf Run.clear) (speakerAt 3) vector tape =
      told (uses := Run.clear) (by decide +kernel) vector := by
  rw [atNames, speaker_resolved]
  refine Eq.trans ?_ (congrArg (told _) (reread_eq vector))
  kernel_rfl

end QuodLibraryTests.Commitment.Premises

/-! ## Acceptance at the tree -/

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Commitment.Premises.Finite (LC)
open scoped Classical

/-- **The programs of the tree are the theory's prover at every table**: the fixed functions of a
table answer the tree's hashes as the table's side of the primitive does. -/
theorem commitsTable
    (table : (index : ByteArray ⊕ HashService.Asked services.hashes) → services.Cells.Range index) :
    Commits J g programs prover keptAs (services.fixedAt table) ⟨fun q => table (.inr q)⟩ := by
  have same : extend (underlying (answersOf table)) = answersOf table := by
    apply QueryImpl.ext
    rintro (q | q)
    · rfl
    · exact nomatch q
  have known := commitsAt (underlying (answersOf table))
  rw [same] at known
  refine ⟨services.fixedAt_quiet (by decide +kernel) table, ?_, ?_⟩
  · intro l y
    refine Eq.trans ?_ (known.commit l y)
    obtain rfl := sent_label y
    kernel_rfl
  · intro l y k p
    obtain rfl := sent_label y
    exact congrArg some (retrieved k p.val)

/-- **The verifier in hand at the tree accepts what the sender in hand writes**, of every tag and
every vector and from every two caches. -/
theorem inHand_accepts (given : ElAll J.carrier [.bytes, claim, witness]) (lc : LC)
    (cache : services.prim.QueryCache) :
    ∀ ended ∈ support ((services.model.honest (verifierAt Run.uses reader)
        (senderAt Run.uses reader) [] .bytes
        [encode J.carrier .bytes given.1, encode J.carrier claim given.2.1]
        (encode J.carrier witness given.2.2.1)).run (services.state lc cache)),
      ended.1 = true := by
  refine @accepts_of_inHand _ 1 1 services
    (fun type => inferInstanceAs (SampleableType (CoinOf J type)))
    serviceInstalled ?apart install (jointAt 3) holds Run.uses provider prover keptAs opens reads
    0 exact canonical said serves declared ?unsampled setups
    Run.root (hearerAt 3) (decisionAt 3 2) (speakerAt 3) reader [] [] verifierTypes senderTypes
    claim witness typedInHand typedSenderInHand rfl [] local_ ?hears ?asks speaks triple ?carried
    ?paid ?projected ?decides ?commits ?checked ?covered ?proved ?provided given ?passes
    ?permits lc cache
  case decides => exact testOf_of_shares setups (by decide +kernel) shares ▸ decides
  case commits =>
    exact programsOf_of_shares setups (by decide +kernel) commitShares ▸ commitsTable
  case apart => decide +kernel
  case unsampled => decide +kernel
  case hears => exact fun stated => hears stated
  case asks => exact fun stated view => decision_only stated view
  case carried => exact fun stated => carried stated
  case paid => exact fun _ => rfl
  case projected => exact fun _ => rfl
  case checked => decide +kernel
  case covered => decide +kernel
  case proved => decide +kernel
  case provided => decide +kernel
  case passes =>
    exact fun cells choose tape => endsAt_of_told (tree_names given.2.2.1 tape) cells choose
  case permits => exact permitted given.2.1

end QuodLibraryTests.Commitment.Premises.Tree

/-! ## Acceptance at the payload in the clear -/

namespace QuodLibraryTests.Commitment.Premises.Clear

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (clearPrograms)
open QuodLibraryTests.Commitment.Premises.Finite (LC)
open scoped Classical

/-- **The programs of the payload in the clear are the theory's prover at every table**: they ask
nothing. -/
theorem commitsTable
    (table : (index : ByteArray ⊕ HashService.Asked services.hashes) → services.Cells.Range index) :
    Commits J g clearPrograms prover keptAs (services.fixedAt table)
      ⟨fun q => table (.inr q)⟩ := by
  refine ⟨services.fixedAt_quiet (by decide +kernel) table, ?_, ?_⟩
  · intro _ y
    obtain rfl := sent_label y
    rfl
  · intro _ y _ _
    obtain rfl := sent_label y
    rfl

/-- **The verifier in hand at the payload in the clear accepts what the sender in hand writes**, of
every tag and every vector and from every two caches. -/
theorem inHand_accepts (given : ElAll J.carrier [.bytes, claim, witness]) (lc : LC)
    (cache : services.prim.QueryCache) :
    ∀ ended ∈ support ((services.model.honest (verifierAt Run.clear reader)
        (senderAt Run.clear reader) [] .bytes
        [encode J.carrier .bytes given.1, encode J.carrier claim given.2.1]
        (encode J.carrier witness given.2.2.1)).run (services.state lc cache)),
      ended.1 = true := by
  refine @accepts_of_inHand _ 1 1 services
    (fun type => inferInstanceAs (SampleableType (CoinOf J type)))
    serviceInstalled ?apart install (jointAt 3) Tree.holds Run.clear provider prover keptAs opens
    reads 0 exact canonical said serves declared ?unsampled setups
    Run.root (hearerAt 3) (decisionAt 3 2) (speakerAt 3) reader [] [] verifierTypes
    senderTypes claim witness Tree.typedInHand Tree.typedSenderInHand rfl [] local_ ?hears ?asks
    speaks triple ?carried ?paid ?projected ?decides ?commits ?checked ?covered ?proved ?provided
    given ?passes ?permits lc cache
  case decides => exact testOf_of_shares setups (by decide +kernel) shares ▸ decides
  case commits =>
    exact programsOf_of_shares setups (by decide +kernel) commitShares ▸ commitsTable
  case apart => decide +kernel
  case unsampled => decide +kernel
  case hears => exact fun stated => hears stated
  case asks => exact fun stated view => decision_only stated view
  case carried => exact fun stated => carried stated
  case paid => exact fun _ => rfl
  case projected => exact fun _ => rfl
  case checked => decide +kernel
  case covered => decide +kernel
  case proved => decide +kernel
  case provided => decide +kernel
  case passes =>
    exact fun cells choose tape => endsAt_of_told (clear_names given.2.2.1 tape) cells choose
  case permits => exact permitted given.2.1

end QuodLibraryTests.Commitment.Premises.Clear

/-! ## Control: a commit that is not the prover's -/

namespace QuodLibraryTests.Commitment.Premises.Controls

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served)
open QuodLibraryTests.Commitment.Premises.Finite (LC)
open QuodLibraryTests.Commitment.Premises.Finite.Exact (fixedLine)
open scoped Classical

/-- The payload in the clear with a commit that gives three zeros, whatever the payload. -/
def zeros : Use := ⟨Run.kind, { Clear.code [] [] Run.kind with
  commit := Resolved.closed ⟨[], [], [], []⟩ 0 [Core.unit, Run.kind.payload]
    (.tuple [Run.kind.payload, Core.unit]) ⟨[], []⟩
    ((Binders.Code.compute (V := Nat) .nat (.natural (.literal 0)) fun entry =>
      .compute Run.kind.payload (.sequence [entry, entry, entry]) fun vector =>
      .compute Core.unit (.tuple []) fun nothing =>
      .compute (.tuple [Run.kind.payload, Core.unit]) (.tuple [vector, nothing]) .ret).body 2) }⟩

-- The two wrappers in hand at `zeros` are checked code.
example : (verifierAt [zeros] Clear.reader).checked (jointAt 3) = true ∧
    (senderAt [zeros] Clear.reader).checked (jointAt 3) = true := by decide +kernel

/-- The grounds of `zeros` are those of the payload in the clear. -/
theorem zeros_grounds : groundsOf [zeros] = Clear.g := by
  have at_ (label : OracleLabel) : useAt? [zeros] label = none ∧ useAt? Run.clear label = none ∨
      useAt? [zeros] label = some zeros ∧
        useAt? Run.clear label = some ⟨Run.kind, Clear.code [] [] Run.kind⟩ := by
    cases here : decide (Run.kind.key = label.kind) && label.types.isEmpty &&
        label.naturals.length == Run.kind.statics.naturals with
    | true => exact .inr ⟨List.find?_cons_of_pos here, List.find?_cons_of_pos here⟩
    | false => exact .inl ⟨by simp [useAt?, zeros, here], by simp [useAt?, Run.clear, here]⟩
  show Grounds.mk _ _ _ _ = Grounds.mk _ _ _ _
  congr 1 <;> funext label <;> rcases at_ label with ⟨one, two⟩ | ⟨one, two⟩ <;>
    simp only [one, two] <;> rfl

/-- The commit and the present of `zeros` are the programs `discard`. -/
theorem zeros_shares : CommitShare J Clear.g discard zeros (.tuple []) := by
  constructor
  · intro label payload _
    obtain rfl := sent_label payload
    kernel_rfl
  · intro label payload kept index _
    obtain rfl := sent_label payload
    rfl

/-- A table of cells of the services of the payload in the clear. -/
abbrev Cells :=
  (index : ByteArray ⊕ HashService.Asked Clear.services.hashes) → Clear.services.Cells.Range index

/-- **The premise `commits` fails at `zeros`, at every table**: `discard` commits three zeros, and
the prover of the payload in the clear commits the payload. -/
theorem zeros_commits (cells : Cells) : ¬ Commits J Clear.g discard Clear.prover Clear.keptAs
    (Clear.services.fixedAt cells) ⟨fun q => cells (.inr q)⟩ := by
  intro commits
  have bad := commits.commit served sent
  have eq := congrArg (fun made => made.map fun x => (show Vector from x.1) 0) bad
  cases eq

/-- What `accepts_of_inHand` asks at `zeros`, over the grounds `g`, of the rules, the prover, the
test, the programs and the speaking group, but `commits`. The law asks it of the test and the
programs that the code gives; here they are named by their equations with the code, which make
them those (`testOf_of_shares`, `programsOf_of_shares`). The premise `commits` is had where the
programs `discard` are the prover of the payload in the clear at every table. -/
def Rest (g : Grounds) : Prop :=
  ∃ (P : Opening.Rules Clear.services.prim (ComOf J g) (SentOf J g) (QueryPosition J) (AnswerOf J)
      (EvidenceOf J g))
    (A : Opening.Prover Clear.services.prim (ComOf J g) (SentOf J g) (QueryPosition J)
      (EvidenceOf J g))
    (keptAs : ∀ label, g.serves label = true → A.Kept label → KeptOf J g label)
    (test : Occurrence J g → Process J Bool) (programs : Programs J g),
    Opening.Opens P A ∧
    (∀ label payload index, P.read label payload index = J.read label payload.val index) ∧
    (∀ label (value : El J.carrier (g.occurrence (v := jointAt 3) label)),
      chunkReader J 0 _ (writeValue J.formats 0 _ value) = some value) ∧
    g.Said J 0 ∧
    CheckShare J g test zeros (.tuple []) ∧ CommitShare J g programs zeros (.tuple []) ∧
    (∀ cells : Cells, ∃ (valid : Occurrence J g → Prop) (_ : DecidablePred valid),
      Tests J g test (Clear.services.fixedAt cells) valid ∧
        Opening.Separate P ⟨fun q => cells (.inr q)⟩ valid) ∧
    (∀ vector tape, EndsAt (hashes := []) P A (speakerAt 3) vector tape) ∧
    ((∀ cells : Cells, Commits J Clear.g discard Clear.prover Clear.keptAs
        (Clear.services.fixedAt cells) ⟨fun q => cells (.inr q)⟩) →
      ∀ cells : Cells, Commits J g programs A keptAs (Clear.services.fixedAt cells)
        ⟨fun q => cells (.inr q)⟩)

/-- **Every premise that `Rest` names holds at `zeros`**, as at the payload in the clear. -/
theorem zeros_rest : Rest (groundsOf [zeros]) := by
  rw [zeros_grounds]
  exact ⟨Clear.provider, Clear.prover, Clear.keptAs, Clear.test, discard, Clear.opens, Clear.reads,
    Clear.exact, Clear.said, Clear.shares _ (List.mem_singleton_self _), zeros_shares,
    Clear.decides, fun vector tape => endsAt_of_told (clear_names vector tape), id⟩

/-- **`zeros` has every premise of `accepts_of_inHand` but `commits`**: were its programs the
prover's at every table, which they are at none (`zeros_commits`), the verifier would accept what
its sender writes. -/
theorem zeros_accepts_of_commits
    (commits : ∀ cells : Cells, Commits J Clear.g discard Clear.prover Clear.keptAs
      (Clear.services.fixedAt cells) ⟨fun q => cells (.inr q)⟩)
    (given : ElAll J.carrier [.bytes, claim, witness]) (lc : LC)
    (cache : Clear.services.prim.QueryCache) :
    ∀ ended ∈ support ((Clear.services.model.honest (verifierAt [zeros] Clear.reader)
        (senderAt [zeros] Clear.reader) [] .bytes
        [encode J.carrier .bytes given.1, encode J.carrier claim given.2.1]
        (encode J.carrier witness given.2.2.1)).run (Clear.services.state lc cache)),
      ended.1 = true := by
  obtain ⟨P, A, keptAs, test, programs, opens, reads, exact_, said, checkShare, commitShare,
    decides, passes, same⟩ := zeros_rest
  refine @accepts_of_inHand _ 1 1 Clear.services
    (fun type => inferInstanceAs (SampleableType (CoinOf J type)))
    Clear.serviceInstalled ?apart install (jointAt 3) Tree.holds [zeros] P A keptAs opens reads
    0 exact_ canonical said ?serves ?declared ?unsampled ((), ())
    Run.root (hearerAt 3) (decisionAt 3 2) (speakerAt 3) Clear.reader [] []
    verifierTypes senderTypes claim witness Tree.typedInHand Tree.typedSenderInHand rfl [] local_
    ?hears ?asks speaks triple ?carried ?paid ?projected ?decides ?commits ?checked ?covered
    ?proved ?provided given ?passes ?permits lc cache
  case apart => decide +kernel
  case serves => decide +kernel
  case declared => decide +kernel
  case unsampled => decide +kernel
  case decides =>
    have shares : ∀ entry ∈ withSetups J (uses := [zeros]) ((), ()),
        CheckShare J (groundsOf [zeros]) test entry.1 entry.2 :=
      fun _ member => List.mem_singleton.mp member ▸ checkShare
    exact testOf_of_shares _ (by decide +kernel) shares ▸ decides
  case commits =>
    have shares : ∀ entry ∈ withSetups J (uses := [zeros]) ((), ()),
        CommitShare J (groundsOf [zeros]) programs entry.1 entry.2 :=
      fun _ member => List.mem_singleton.mp member ▸ commitShare
    exact programsOf_of_shares _ (by decide +kernel) shares ▸ same commits
  case hears => exact fun stated => hears stated
  case asks => exact fun stated view => decision_only stated view
  case carried => exact fun stated => Clear.carried stated
  case paid => exact fun _ => rfl
  case projected => exact fun _ => rfl
  case checked => decide +kernel
  case covered => decide +kernel
  case proved => decide +kernel
  case provided => decide +kernel
  case passes => exact fun cells choose tape => passes given.2.2.1 tape cells choose
  case permits => exact permitted given.2.1

-- At the test functions the proof of `5, 9, 4` opens the answer 4 against a commitment of zeros,
-- and the verifier rejects it. The proof of three zeros is accepted.
example : proofOf (senderAt [zeros] Clear.reader) 2 [5, 9, 4] =
    some [3, 0, 0, 0, 1, 4, 1, 4] := by decide +kernel
example : verdictOf (verifierAt [zeros] Clear.reader) 2 [3, 0, 0, 0, 1, 4, 1, 4] =
    some false := by decide +kernel
example : (proofOf (senderAt [zeros] Clear.reader) 2 [0, 0, 0]).bind
    (verdictOf (verifierAt [zeros] Clear.reader) 2) = some true := by decide +kernel

/-- The honest run of `zeros` at the vector `5, 9, 4`, from the cache `fixedLine` of the line's
hash, is a refusal with certainty. -/
theorem zeros_refused : (Clear.services.model.honest (verifierAt [zeros] Clear.reader)
    (senderAt [zeros] Clear.reader) [] .bytes [.bytes ⟨#[]⟩, .tuple []]
      (.sequence #[.nat 5, .nat 9, .nat 4])).run (Clear.services.state fixedLine ∅) =
    pure (false, Clear.services.state fixedLine ∅) := by
  kernel_rfl

/-- **Control**: at `zeros`, not every outcome of the honest run is an acceptance. -/
theorem zeros_unaccepted : ¬ ∀ ended ∈ support ((Clear.services.model.honest
    (verifierAt [zeros] Clear.reader) (senderAt [zeros] Clear.reader) [] .bytes
      [.bytes ⟨#[]⟩, .tuple []] (.sequence #[.nat 5, .nat 9, .nat 4])).run
        (Clear.services.state fixedLine ∅)), ended.1 = true := by
  rw [zeros_refused]
  intro all
  cases all _ (mem_support_pure_iff _ _ |>.mpr rfl)

end QuodLibraryTests.Commitment.Premises.Controls

end
