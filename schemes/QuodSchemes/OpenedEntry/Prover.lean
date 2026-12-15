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
- **The record** of perfect completeness at the ideal interaction, at the tree provider's reading
  (`QuodSchemes.OpenedEntry.Completeness.tableComplete`), as it is.
- **The tie** of the speaking group's program that projection gives to the record's prover, at
  every choice of coins (`speaker_ties`). The program is written out and named by an equation that
  the kernel decides (`speaker_written`); its meaning is computed by the steps of the interpreter
  (`speaker_meaning`), and its run against a chooser at names by the steps of the speaker at names
  (`speaker_run`): it says the leaves of the witness's vector as the kind's oracle message, hears
  the three coins, and gives the transcript of the handle named zero and the three coins. The
  hearing at leaf payloads is read through its closed form (`QuodSchemes.OpenedEntry.Evidence`),
  where the record's prover says the leaves of the witness (`witnessLeaves`), which are the leaves
  that the speaker at names says (`leaves_eq`).
- **The payloads apart** (`apart`): an end of the hearing at payloads holds one commitment.
- **The queries within the openings** (`within`): the decision asks the vector once, at the sum
  of the two positions.
- **Every coin drawn at every seed** (`drawn`): the hearing at leaf payloads draws one block of a
  position below four, another and a natural below the size (`permits`), and a slot of one byte
  decodes each of those at every byte (`decodes`), so by `QuodLibrary.Tree.treeCompiled_drawn`
  every coin of every end of the compiled interaction is drawn at every seed.
- **The value of the error**, zero at every budget (`errorAt_complete`).

So the goal of completeness holds at the registry of the assembly's deployments (`completeHolds`),
and its statement at the scheme's assembly (`complete_holds`). It rests on the law of the prover's
code (`tree.prover`), through it and the search game at a table of two services on the step of the
tree's hash (`provider.entry`), and on the hearing that projection gives (`source.hearing`), through
which the record, the tie, the payloads, the bound of commitments and the coins are read, and on the
decision that projection gives (`source.decision`), through which the queries are read.
-/

namespace QuodSchemes.OpenedEntry.Prover

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Completeness
open QuodSchemes.OpenedEntry.Soundness (L check_law installed canonical nat_readsBack root)

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] hearerCode decisionCode speakerCode verifierCode proverCode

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

/-- At names, the kind's `send` of the witness appends the leaves of its vector as the oracle
message of the kind's label and replies the handle that the count of the oracle messages said
names. -/
theorem names_send (choose : LeafPath I 0 → (type : CoinTypeOf vocabulary) → CoinOf I type)
    (known : El I.carrier witnessType) (path : LeafPath I 0) :
    ((namesSpeaker I 0 length entriesLabel choose) (.inl (sendNode known))).run path =
      pure (⟨handlesSaid path⟩, path ++ [.heard (.oracle entriesLabel ((),
        vectorLeaves I 0 length entriesLabel (encode I.carrier witnessType known)))]) := by
  rfl

/-- At names, a position heard is the chooser's coin at the path so far, appended. -/
theorem names_position (choose : LeafPath I 0 → (type : CoinTypeOf vocabulary) → CoinOf I type)
    (path : LeafPath I 0) :
    ((namesSpeaker I 0 length entriesLabel choose) (.inl positionDraw)).run path =
      pure (choose path positionCoin, path ++ [.coin positionCoin (choose path positionCoin)]) := by
  rfl

/-- At names, the natural heard is the chooser's coin at the path so far, appended. -/
theorem names_target (choose : LeafPath I 0 → (type : CoinTypeOf vocabulary) → CoinOf I type)
    (path : LeafPath I 0) :
    ((namesSpeaker I 0 length entriesLabel choose) (.inl targetDraw)).run path =
      pure (choose path targetCoin, path ++ [.coin targetCoin (choose path targetCoin)]) := by
  rfl

/-- The path of the speaking group at names after the oracle message of the witness. -/
abbrev sentPath (known : El I.carrier witnessType) : LeafPath I 0 :=
  [.heard (.oracle entriesLabel ((),
    vectorLeaves I 0 length entriesLabel (encode I.carrier witnessType known)))]

/-- **The run of the speaking group's program at names** against a chooser of coins: it says the
oracle message of the witness and the three coins that the chooser gives, and gives the
transcript of the handle named zero and the three coins. -/
theorem speaker_run (claim : Bool) (known : El I.carrier witnessType)
    (choose : LeafPath I 0 → (type : CoinTypeOf vocabulary) → CoinOf I type) :
    (simulateQ (namesSpeaker I 0 length entriesLabel choose)
      (meaning I speakerWritten [0, 1] [.bool claim, encode I.carrier witnessType known])).run [] =
    let first := choose (sentPath known) positionCoin
    let second := choose (sentPath known ++ [.coin positionCoin first]) positionCoin
    let drawn := choose (sentPath known ++ [.coin positionCoin first, .coin positionCoin second])
      targetCoin
    pure (.tuple [.tuple [.handle entries.key [] [] 0, .nat first.val, .nat second.val,
        .nat drawn.val], .tuple [], .tuple [.tuple []]],
      sentPath known ++ [.coin positionCoin first, .coin positionCoin second,
        .coin targetCoin drawn]) := by
  rw [speaker_meaning]
  simp only [simulateQ_bind, simulateQ_map, simulateQ_pure, simulateQ_perform, StateT.run_bind,
    StateT.run_pure, List.nil_append, List.cons_append]
  rfl

end Meaning

/-! ## The tie of the speaking group to the record's prover -/

/-- The leaves that the speaking group says at names are those that the record's prover commits:
each entry of the witness in the format of the profile. -/
theorem leaves_eq (known : El L.carrier witnessType) :
    vectorLeaves L 0 length entriesLabel (encode L.carrier witnessType known) =
      witnessLeaves known := by
  funext leaf
  fin_cases leaf <;> rfl

/-- The hearing at leaf payloads of the scheme at a tagged claim is the closed form. -/
theorem leaf_hearing (tagged : List UInt8 × El L.carrier .bool) :
    leafHearing table 0 hearer decision [] .bool tagged = idealHearing :=
  idealNames_hearing (treeProvider L 0 1).read (fun _ => Unit) 0 tagged

/-- **The tie of the speaking group's program to the record's prover**, at every tagged claim,
witness and chooser of coins: where the hearing at leaf payloads, with the record's prover, ends,
the program at names says the same path and gives that transcript first. -/
theorem speaker_ties (tagged : List UInt8 × El L.carrier .bool) (known : El L.carrier witnessType) :
    TreeSpeaksAs L 0 length entriesLabel
      (meaning L speaker ([] ++ List.range 2)
        [encode L.carrier .bool tagged.2, encode L.carrier witnessType known])
      (leafHearing table 0 hearer decision [] .bool tagged) (tableComplete.speak tagged known) := by
  intro choose path transcript spoken
  rw [leaf_hearing] at spoken
  have closed : idealHearing.spokenPath (tableComplete.speak tagged known) choose [] =
      let held : Provider.Unsalted (TreePayload L 0) entriesLabel := ((), witnessLeaves known)
      let first := choose [.heard (.oracle entriesLabel held)] positionCoin
      let second := choose [.heard (.oracle entriesLabel held), .coin positionCoin first]
        positionCoin
      let drawn := choose [.heard (.oracle entriesLabel held), .coin positionCoin first,
        .coin positionCoin second] targetCoin
      some (fullPath held first second drawn,
        (openedView first second drawn, [⟨entriesLabel, held⟩])) := by
    rfl
  rw [closed] at spoken
  obtain ⟨rfl, rfl⟩ := Option.some.inj spoken |> Prod.mk.inj
  refine ⟨[.tuple [], .tuple [.tuple []]], ?_⟩
  rw [speaker_written]
  refine (speaker_run (I := L) tagged.2 known choose).trans ?_
  rw [sentPath, leaves_eq]
  rfl

/-! ## The payloads, the queries and the coins -/

/-- The hearing at payloads of the scheme at a tagged claim is the closed form. -/
theorem over_hearing (tagged : List UInt8 × El L.carrier .bool) :
    ((NamedInteraction.over (taggedNames table 0 hearer decision [] .bool)
      (Provider.Unsalted (TreePayload L 0))).hearing tagged) = idealHearing := by
  show ((namesOf L 0 hearer decision [] .bool).hearing tagged.2).positioned [] = _
  rw [hearing_same, ideal_hearing]

/-- **The payloads of an end are apart**: an end of the hearing at payloads holds one
commitment. -/
theorem apart (answers : QueryImpl (TreeHash ByteArray (Digest 1)) Id)
    (tagged : List UInt8 × El L.carrier .bool) (known : El L.carrier witnessType)
    (_ : relates L scheme.relation scheme.naturals
      [encode L.carrier .bool tagged.2, encode L.carrier witnessType known])
    (path : LeafPath L 0) (transcript : Val L.carrier ×
      Handles OracleLabel (Provider.Unsalted (TreePayload L 0)))
    (_ : Path.SaidFrom (tableComplete.speak tagged known) [] path)
    (reached : ((NamedInteraction.over (taggedNames table 0 hearer decision [] .bool)
      (Provider.Unsalted (TreePayload L 0))).hearing tagged).advance path =
        some (.done transcript)) :
    ∀ first ∈ Provider.payloadsOf transcript.2, ∀ second ∈ Provider.payloadsOf transcript.2,
      (treeProvider L 0 1).handleOf answers first = (treeProvider L 0 1).handleOf answers second →
        first = second := by
  rw [over_hearing] at reached
  obtain ⟨held, _, _, _, -, rfl⟩ := idealHearing_done reached
  intro first inFirst second inSecond _
  simp only [Provider.payloadsOf, List.map_cons, List.map_nil, List.mem_singleton]
    at inFirst inSecond
  rw [inFirst, inSecond]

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

/-- **The queries of an end are within the openings**: the decision asks the vector once, and
no other label. -/
theorem within (tagged : List UInt8 × El L.carrier .bool) (known : El L.carrier witnessType)
    (_ : relates L scheme.relation scheme.naturals
      [encode L.carrier .bool tagged.2, encode L.carrier witnessType known])
    (path : LeafPath L 0) (transcript : Val L.carrier ×
      Handles OracleLabel (Provider.Unsalted (TreePayload L 0)))
    (_ : Path.SaidFrom (tableComplete.speak tagged known) [] path)
    (reached : ((NamedInteraction.over (taggedNames table 0 hearer decision [] .bool)
      (Provider.Unsalted (TreePayload L 0))).hearing tagged).advance path =
        some (.done transcript)) (other : OracleLabel) :
    ((treeProvider L 0 1).askedAt (taggedNames table 0 hearer decision [] .bool) tagged
      transcript).countP (fun query => decide (query.1.1 = other)) ≤
        openingsAt entriesLabel 1 other := by
  rw [over_hearing] at reached
  obtain ⟨held, first, second, drawn, -, rfl⟩ := idealHearing_done reached
  rw [asked]
  by_cases same : other = entriesLabel
  · subst same
    simp [openingsAt]
  · simp [openingsAt, same, Ne.symm same]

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
    decision speaker proverLaw (fun _ _ => .tuple []) (fun _ (_ : Unit) => True) tableComplete
    (fun tagged known _ => speaker_ties tagged known)
    apart within drawn (fun budget => ⟨0, errorAt_complete budget⟩)

/-- **The statement of the goal of completeness of the opened entry** at the scheme's
assembly. -/
theorem complete_holds : statement request ⟨1, by decide⟩ :=
  (statement_iff request _).mpr ⟨rfl, coveredComplete, completeHolds⟩

end

end QuodSchemes.OpenedEntry.Prover
