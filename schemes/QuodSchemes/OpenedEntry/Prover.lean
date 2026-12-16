module

public import QuodSchemes.OpenedEntry.Completeness
public import QuodLibrary.Tree.Complete
public import Demonstrandum.Semantics.Steps
public import Quod.Datum.Equality

/-!
# An entry opened: completeness through the tree provider

The scheme's goal of completeness follows from `QuodLibrary.Tree.treeComplete`, the form with no
error, at the table of the assembly's two services (`QuodSchemes.OpenedEntry.table`). Its
hypotheses are taken at the instance:

- **The law of the prover's code** at the scheme's verifier and prover in hand (`law`), from
  `QuodLibrary.Tree.treeProverLaw` at the sizes of the soundness's law: one handle, one opening,
  the kinds of the hearer fixed by place with at most one commitment, formats that read nothing and
  naturals read back.
- **The generated programs**: the scheme's verifier and prover are those in hand
  (`QuodSchemes.OpenedEntry.Generated.generated`, `QuodSchemes.OpenedEntry.Generated.proved`), and
  the calling convention of the prover holds (`QuodSchemes.OpenedEntry.Generated.proverInputs`).
- **The bound of the speaking group's program**, with no error (`speaker_passes`). The program
  that projection gives is written out and named by an equation that the kernel decides
  (`speaker_written`); its meaning is computed by the steps of the interpreter
  (`speaker_meaning`), and its wire at names by the steps of the wire (`speaker_wire`,
  `QuodLibrary.Tree.classifyNames`): it says
  the leaves of the witness's vector as the kind's oracle message, awaits the three coins, and
  gives the transcript of the handle named zero and the three coins. The hearing at leaf
  payloads is read through its closed form (`QuodSchemes.OpenedEntry.Evidence`), and the bound
  follows by the rules of the leaves: a value said at a node that hears, three coins awaited at
  three nodes that draw, and the end. At the end the condition of the bound holds: the program
  gives the transcript of the hearing; the ideal decision accepts it at a related claim, the
  leaves that the wire says being those that the tree provider reads back (`leaves_eq`,
  `QuodSchemes.OpenedEntry.Completeness.ideal_accepts_related`); the end holds one commitment,
  so its payloads are apart; and the decision asks the vector once, at the sum of the two
  positions (`asked`), within the one opening.
- **Every coin drawn at every seed** (`drawn`): the hearing at leaf payloads draws one block of a
  position below four, another and a natural below the size (`permits`), and a slot of one byte
  decodes each of those at every byte (`decodes`), so by `QuodLibrary.Tree.treeCompiled_drawn`
  every coin of every end of the compiled interaction is drawn at every seed.
- **The value of the error**, zero at every budget (`errorAt_complete`).

So the goal of completeness holds at the registry of the assembly's deployments (`completeHolds`),
and its statement at the scheme's assembly (`complete_holds`). It rests on the law of the prover's
code (`tree.prover`), on the tie of a program to the run of its group (`source.program`), over
which the hearer hears as the opening does and through which the hearing of the bound, the bound
of commitments and the coins are read, and on the decision that projection gives
(`source.decision`), through which the acceptance and the queries are read.
-/

namespace QuodSchemes.OpenedEntry.Prover

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Completeness
open QuodSchemes.OpenedEntry.Soundness (L check_law installed canonical nat_readsBack root)

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer decisionCode speakerCode verifierCode proverCode

attribute [local instance] Soundness.coins Soundness.claimEquality

@[expose] public section

/-! ## The speaking group's program -/

/-- What the speaking group gives: the transcript, the output and the results of the roles. -/
def spokenType : Ty := .tuple [transcript, unit, .tuple [unit]]

/-- **The program of the speaking group, written out**: it sends the witness as the kind's oracle
message, hears two positions and a natural below the size, and gives the transcript of the handle
and the three coins, the empty output and the empty result of the prover. -/
def speakerWritten : Resolved :=
  .mk { vocabulary := vocabulary
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨2, [.bool, vector], spokenType,
          ⟨[.ofKind entries.key .send, Core.getCoin.key], []⟩⟩
        body := .mk [
          .op handle (.ofKind entries.key .send) ⟨[], []⟩ [0],
          .op position Core.getCoin.key ⟨[], [position]⟩ [],
          .op position Core.getCoin.key ⟨[], [position]⟩ [],
          .op target Core.getCoin.key ⟨[], [target]⟩ [],
          .compute unit (.tuple []),
          .compute transcript (.tuple [4, 3, 2, 1]),
          .compute (.tuple [unit]) (.tuple [1]),
          .compute spokenType (.tuple [1, 2, 0])] 0 } 0 [] [] [] []

/-- The program that projection gives of the speaking group is the one written out. -/
theorem speaker_written : speaker = speakerWritten := by decide +kernel

theorem send_admitted : admits vocabulary (entries.operation .send) [] [] = true := by
  decide +kernel

theorem positionDraw_admitted : admits vocabulary Core.getCoin [] [.bounded length] = true := by
  decide +kernel

theorem targetDraw_admitted : admits vocabulary Core.getCoin [] [.bounded size] = true := by
  decide +kernel

section Meaning

variable {I : Interpretation vocabulary}

/-- The node at which the speaking group sends its witness as the kind's oracle message. -/
def sendNode (known : El I.carrier witnessType) : Operation I :=
  ⟨entries.operation .send, [], [], send_admitted, (known, ())⟩

/-- The node at which the speaking group hears a position. -/
def positionDraw : Operation I := ⟨Core.getCoin, [], [.bounded length], positionDraw_admitted, ()⟩

/-- The node at which the speaking group hears the natural below the size. -/
def targetDraw : Operation I := ⟨Core.getCoin, [], [.bounded size], targetDraw_admitted, ()⟩

theorem send_op (environment : Environment I) (naturals : List Nat) (rest : List (Val I.carrier))
    (known : El I.carrier witnessType) :
    evalOperation I environment naturals [] (encode I.carrier witnessType known :: rest)
        (.ofKind entries.key .send) ⟨[], []⟩ [0] =
      encode I.carrier _ <$> perform (sendNode known) := by
  unfold evalOperation Operation.ofValues
  simp only [List.mapM_nil, List.map_nil, pure_bind, valuesAt, List.getElem?_cons_zero, inScope,
    Quod.Datum.Bytes.ok_bind,
    show vocabulary.operationInScope? (.ofKind entries.key .send) =
      some (entries.operation .send) by decide +kernel]
  rw [dite_eq_left_of_eq_true (eq_true send_admitted)]
  have decoded : decodeAll I.carrier (Ty.evalAll (Statics.ofTypes [] []).naturals
      (Statics.ofTypes [] []).families [] (entries.operation .send).parameters)
      [encode I.carrier witnessType known] = some (known, ()) :=
    decodeAll_encodeAll I.carrier [witnessType] (known, ())
  erw [decoded]
  rfl

theorem position_op (environment : Environment I) (naturals : List Nat)
    (values : List (Val I.carrier)) :
    evalOperation I environment naturals [] values Core.getCoin.key ⟨[], [position]⟩ [] =
      encode I.carrier _ <$> perform positionDraw := by
  have typed : Ty.eval naturals environment.families [] position = .bounded length := rfl
  unfold evalOperation Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind, valuesAt, inScope,
    Quod.Datum.Bytes.ok_bind,
    show vocabulary.operationInScope? Core.getCoin.key = some Core.getCoin by decide +kernel]
  rw [dite_eq_left_of_eq_true (eq_true positionDraw_admitted)]
  rfl

theorem target_op (environment : Environment I) (naturals : List Nat)
    (values : List (Val I.carrier)) :
    evalOperation I environment naturals [] values Core.getCoin.key ⟨[], [target]⟩ [] =
      encode I.carrier _ <$> perform targetDraw := by
  have typed : Ty.eval naturals environment.families [] target = .bounded size := rfl
  unfold evalOperation Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, typed, pure_bind, valuesAt, inScope,
    Quod.Datum.Bytes.ok_bind,
    show vocabulary.operationInScope? Core.getCoin.key = some Core.getCoin by decide +kernel]
  rw [dite_eq_left_of_eq_true (eq_true targetDraw_admitted)]
  rfl

/-- **The meaning of the speaking group's program**, at a Boolean claim and a witness: it sends
the witness, hears the three coins, and gives the transcript of the handle and the coins. -/
theorem speaker_meaning (claim : Bool) (known : El I.carrier witnessType) :
    meaning I speakerWritten [0, 1] [.bool claim, encode I.carrier witnessType known] =
      (encode I.carrier _ <$> perform (sendNode known)) >>= fun name =>
      (encode I.carrier _ <$> perform positionDraw) >>= fun first =>
      (encode I.carrier _ <$> perform positionDraw) >>= fun second =>
      (encode I.carrier _ <$> perform targetDraw) >>= fun drawn =>
      pure (.tuple [.tuple [name, first, second, drawn], .tuple [], .tuple [.tuple []]]) := by
  have holds : vocabulary.holds vocabulary = true := by decide +kernel
  unfold speakerWritten
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  rw [ite_eq_left_iff.mpr (fun no => absurd (by rw [holds]; rfl) no)]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_op, evalStatement_compute,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, send_op, position_op,
    target_op, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  simp only [evalExpression, valuesAt, List.getElem?_cons_succ, List.getElem?_cons_zero, inScope,
    orEnd, evalStatements_nil]
  rfl

/-- **The speaking group's program at the wire at names**: it says the oracle message of the
witness, awaits the three coins, and gives the transcript of the handle named zero and the
three coins. -/
theorem speaker_wire (claim : Bool) (known : El I.carrier witnessType) :
    namesSpeaking I 0 length entriesLabel
      (meaning I speakerWritten [0, 1] [.bool claim, encode I.carrier witnessType known]) =
    (Speaking.say (.oracle entriesLabel ((),
        vectorLeaves I 0 length entriesLabel (encode I.carrier witnessType known))) >>= fun _ =>
      Speaking.await positionCoin >>= fun first =>
      Speaking.await positionCoin >>= fun second =>
      Speaking.await targetCoin >>= fun drawn =>
      pure (.tuple [.tuple [.handle entries.key [] [] 0, .nat first.val, .nat second.val,
        .nat drawn.val], .tuple [], .tuple [.tuple []]]) : LeafSpeaking I 0 _) := by
  rw [namesSpeaking, speaker_meaning]
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_perform, bind_map_left]
  rfl

end Meaning

/-! ## The bound of the speaking group's program -/

/-- The leaves that the speaking group says at names are those that the tree provider reads
back: each entry of the witness in the format of the profile. -/
theorem leaves_eq (known : El L.carrier witnessType) :
    vectorLeaves L 0 length entriesLabel (encode L.carrier witnessType known) =
      witnessLeaves known := by
  funext leaf
  fin_cases leaf <;> rfl

/-- The hearing at leaf payloads of the scheme at a tagged claim is the closed form. -/
theorem leaf_hearing (tagged : List UInt8 × El L.carrier .bool) :
    leafHearing table 0 hearer decision [] .bool tagged = idealHearing :=
  idealNames_hearing (treeProvider L 0 1).read (fun _ => Unit) 0 tagged

/-- The queries that the decision asks at an end of the hearing at payloads: the vector once, at
the sum of the two positions. -/
theorem asked (tagged : List UInt8 × El L.carrier .bool)
    (held : Provider.Unsalted (TreePayload L 0) entriesLabel) (first second : Fin length)
    (drawn : Fin size) :
    (treeProvider L 0 1).askedAt (taggedNames table 0 hearer decision [] .bool) tagged
        (openedView first second drawn, [⟨entriesLabel, held⟩]) =
      [⟨⟨entriesLabel, held.2⟩, positionAt (first + second)⟩] := by
  unfold Provider.askedAt
  rw [show (taggedNames table 0 hearer decision [] .bool).decision tagged
      (openedView first second drawn) =
      decidingOf L (meaning L decision [] [.bool tagged.2, openedView first second drawn]) from rfl,
    deciding_same, openedView,
    opening_deciding check_law (show Bool from tagged.2) ⟨0⟩ first second drawn,
    decidingAt_queryNode (I := L) ⟨0⟩ (first + second)]
  simp [OptionT.run_bind, Option.elimM, byPosition, queriesOf]
  split <;> simp

/-- **An end of the hearing at the witness's leaves compiles**, at a related claim: the ideal
decision accepts it; it holds one commitment, so its payloads are apart; and the decision asks
the vector once, within the one opening. -/
theorem end_compiles (tagged : List UInt8 × El L.carrier .bool) (known : El L.carrier witnessType)
    (related : relates L scheme.relation scheme.naturals
      [encode L.carrier .bool tagged.2, encode L.carrier witnessType known])
    (first second : Fin length) (drawn : Fin size)
    (answers : QueryImpl (TreeHash ByteArray (Digest 1)) Id) :
    (treeProvider L 0 1).Compiles answers (openingsAt entriesLabel 1)
      (taggedNames table 0 hearer decision [] .bool) tagged
      (openedView first second drawn, [⟨entriesLabel, ((), witnessLeaves known)⟩])
      (openedView first second drawn) := by
  refine ⟨rfl, ⟨.tuple [], ideal_accepts_related (treeProvider L 0 1).read check_law 0
    witnessLeaves witnessLeaves_readsBack tagged known related first second drawn⟩, ?_, ?_⟩
  · intro one inOne other inOther _
    simp only [Provider.payloadsOf, List.map_cons, List.map_nil, List.mem_singleton]
      at inOne inOther
    rw [inOne, inOther]
  · intro other
    rw [asked]
    by_cases same : other = entriesLabel
    · subst same
      simp [openingsAt]
    · simp [openingsAt, same, Ne.symm same]

/-- **The speaking group's program passes the hearing at leaf payloads with no error**, at
every related tagged claim and witness, at an end that compiles and with the transcript of the
hearing given first: a value said at the node that hears, three coins awaited at the three
nodes that draw, and the end. -/
theorem speaker_passes (tagged : List UInt8 × El L.carrier .bool)
    (known : El L.carrier witnessType)
    (related : relates L scheme.relation scheme.naturals
      [encode L.carrier .bool tagged.2, encode L.carrier witnessType known]) :
    FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
      (leafHearing table 0 hearer decision scheme.naturals .bool tagged)
      (namesSpeaking L 0 length entriesLabel
        (meaning L speaker (scheme.naturals ++ List.range 2)
          [encode L.carrier .bool tagged.2, encode L.carrier witnessType known]))
      (TreeCompiles table 0 entriesLabel 1 hearer decision scheme.naturals .bool tagged) 0 := by
  have wire := speaker_wire (I := L) tagged.2 known
  rw [leaves_eq] at wire
  have hearing : leafHearing table 0 hearer decision scheme.naturals .bool tagged =
      idealHearing := leaf_hearing tagged
  rw [hearing, speaker_written]
  refine wire ▸ ?_
  refine FailsAtMost.say ?_
  simp only [↓reduceDIte]
  refine FailsAtMost.coin fun first => FailsAtMost.coin fun second => FailsAtMost.coin fun drawn =>
    FailsAtMost.pure ?_
  exact ⟨⟨[.tuple [], .tuple [.tuple []]], rfl⟩,
    fun answers => end_compiles tagged known related first second drawn answers⟩

/-! ## The coins -/

/-- The coins that the hearing at leaf payloads draws: positions below the length and naturals
below the size. -/
def schemeCoin (type : CoinTypeOf vocabulary) : Prop := type = positionCoin ∨ type = targetCoin

/-- **The hearing at leaf payloads draws one block of three coins**, each a position or a natural
below the size. -/
theorem permits (tagged : List UInt8 × El L.carrier .bool) :
    (leafHearing table 0 hearer decision [] .bool tagged).permitsWithin schemeCoin 3 3 := by
  rw [leaf_hearing]
  intro message
  cases message with
  | plain => trivial
  | oracle label held =>
    show Hearing.permitsWithin _ (if same : label = entriesLabel then _ else _) 3 3
    split
    · exact ⟨.inl rfl, fun first => ⟨.inl rfl, fun second => ⟨.inr rfl, fun _ => trivial⟩⟩⟩
    · trivial

/-- Whether every byte of a slot of one byte decodes to a coin of a type. -/
noncomputable def everyByte (type : CoinTypeOf vocabulary) : Bool :=
  (List.finRange 256).all fun byte => (slotCoin L 1 type (fun _ => byte)).isSome

/-- **A slot of one byte decodes every coin that the hearing draws**: every byte is a position
below four and a natural below the size. -/
theorem decodes (type : CoinTypeOf vocabulary) (drawn : schemeCoin type)
    (slot : Fin 1 → Fin 256) : (slotCoin L 1 type slot).isSome := by
  have every : everyByte type = true := by
    rcases drawn with rfl | rfl <;> decide +kernel
  have constant : slot = fun _ => slot 0 := funext fun place => by rw [Fin.fin_one_eq_zero place]
  rw [constant]
  exact List.all_eq_true.mp every (slot 0) (List.mem_finRange _)

/-- **Every coin of every end of the compiled interaction is drawn by the line's slots at every
seed.** -/
theorem drawn :
    ∀ tagged path transcript,
      ((treeCompiled table 0 entriesLabel 1 hearer decision [] .bool).hearing
        tagged).advance path = some (.done transcript) →
      ∀ before type value rest, path = before ++ .coin type value :: rest →
        ∀ seed, (slotsDraw table (Path.coinsSince before) type seed).isSome :=
  treeCompiled_drawn table 0 entriesLabel 1 hearer decision [] .bool permits decodes

/-! ## The law and the goal -/

/-- **The law of the prover's code at the scheme's verifier and prover in hand**, at the table of
the assembly: at a claim of data, the Boolean, and a witness of the vector, with the speaking
group's program that projection gives, at the sizes of the law of the tree's code. -/
theorem proverLaw :
    TreeProverLaw table root 0 entriesLabel length 1 2 hearer decision speaker verifierCode
      proverCode [] .bool witnessType :=
  treeProverLaw table assembly_valid lineFound rfl (List.Mem.head _) installed leafFound nodeFound
    rfl purpose 0 1 1 opening.signature hearer decision speaker entries .nat length (by decide)
    verifierCode proverCode verifierCode_inHand proverCode_inHand (by decide +kernel)
    (by decide +kernel) [] rfl .bool rfl (claimSlot := .bool) (witnessType := vector)
    (by rw [speaker_written]; rfl) witnessType rfl (handlesAtMost 0) canonical nat_readsBack

/-- The error of completeness is zero at every budget. -/
theorem errorAt_complete (budget : Budget) :
    errorAt [] budget [] complete.error = some 0 := by
  simp [complete, errorAt, ratioTerms, NatExpr.eval?]

/-- **The goal of completeness of the opened entry** at the registry of the assembly's
deployments: the honest prover's proof of a related claim is always accepted. -/
theorem completeHolds : GoalStatement assembly.deployments model scheme ⟨1, by decide⟩ :=
  treeComplete table assembly_valid scheme ⟨1, by decide⟩ rfl rfl rfl rfl (by decide)
    (generated found) (proved found) (proverInputs found) root 0 entriesLabel length 1 2 hearer
    decision speaker proverLaw speaker_passes drawn (fun budget => ⟨0, errorAt_complete budget⟩)

/-- **The statement of the goal of completeness of the opened entry** at the scheme's
assembly. -/
theorem complete_holds : statement request ⟨1, by decide⟩ :=
  (statement_iff request _).mpr ⟨rfl, coveredComplete, completeHolds⟩

end

end QuodSchemes.OpenedEntry.Prover
