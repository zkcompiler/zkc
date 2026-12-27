module

public import Demonstrandum.Bridge.Opening.Grounds
public import Demonstrandum.Semantics.Checked.Law
public import Demonstrandum.Semantics.Checked.Reads
public import Demonstrandum.Semantics.Types.Instantiate

/-!
# The test and the two programs that the code of the uses gives

A commitment owes the wrappers a test of an occurrence and the two programs of the prover, on
typed values, with the equations that say that its code is them (`CheckShare`, `CommitShare`).
The code gives all of it. The test of an occurrence is the check of the use of its kind, at the
use's setup and at the occurrence written, read as a Boolean (`testOf`). What a prover runs of each
use is a function of the use here, and the two programs are the commit and the present that it runs
of the use, read at the types of the grounds and of what is kept (`programsOf`). Checked code gives
values that read at its result, and a value that reads is its typed form written, so each
equation holds for every checked code that serves its kind, where the vocabulary declares the
kinds and their keys are apart (`checkShare_of_code`, `commitShare_of_code`): a commitment need
write neither a test nor a program beside its code. The equations leave no choice: a test and
programs that have them are those that the code gives (`testOf_of_shares`,
`programsOf_of_shares`).

The use of a label is found by the key of its kind. Where two uses have one key the first answers
for both, so the laws ask that the keys of the kinds are apart.

Under fixed functions the two programs at a label give what the commit and the present of the use
of its kind give (`programsOf_commit_fixed`, `programsOf_present_fixed`). The setup of a use
whose code has the empty tuple for its setup is the empty tuple (`setup_unit`).

SKELETON: real.
-/

@[expose] public section

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum OracleSpec OracleComp

variable {v : Vocabulary} (I : Interpretation v)

/-- The use of the kind of a label, with its setup. -/
def entryAt? {uses : List Use} (setups : SetupsOf I uses) (label : OracleLabel) :
    Option (Use × Val I.carrier) :=
  (withSetups I setups).find? fun entry => decide (entry.1.kind.key = label.kind)

/-- The test of an occurrence that the code gives: the check of the use of its kind, at the
setup and the occurrence written, read as a Boolean. -/
def testOf {uses : List Use} (setups : SetupsOf I uses)
    (occurrence : Occurrence I (groundsOf uses)) : Process I Bool :=
  match entryAt? I setups occurrence.1 with
  | some entry =>
    meaning I entry.1.code.check occurrence.1.naturals
        [entry.2, encode I.carrier _ occurrence.2.1, encode I.carrier _ occurrence.2.2.1.val,
          encode I.carrier _ occurrence.2.2.2.1, encode I.carrier _ occurrence.2.2.2.2] >>=
      fun value => orEnd (inScope (decode I.carrier .bool value))
  | none => exit .fault

/-- The two programs that the code gives a prover: the commit and the present that it runs of the
use of the label's kind, at the setup and the values written, read at the types of the grounds and
of what is kept. -/
def programsOf {uses : List Use} (setups : SetupsOf I uses) (runs : Use → CommittingCode) :
    Programs I (groundsOf uses) (keptOf uses runs) where
  commit label payload :=
    match entryAt? I setups label with
    | some entry =>
      meaning I (runs entry.1).commit label.naturals
          [entry.2, encode I.carrier (label.payload v) payload.val] >>= fun value =>
        orEnd (inScope ((decode I.carrier
          (.tuple [(groundsOf uses).com label, keptOf uses runs label]) value).map
            fun made => (made.1, made.2.1)))
    | none => exit .fault
  present label payload kept index :=
    match entryAt? I setups label with
    | some entry =>
      meaning I (runs entry.1).present label.naturals
          [entry.2, encode I.carrier (label.payload v) payload.val, encode I.carrier _ kept,
            encode I.carrier _ index.val] >>= fun value =>
        orEnd (inScope (decode I.carrier ((groundsOf uses).evidence label) value))
    | none => exit .fault

variable {I}

/-- The first components of a zip are a sublist of the first list. -/
theorem fst_zip_sublist {α β : Type} : ∀ (l : List α) (r : List β),
    ((l.zip r).map Prod.fst).Sublist l
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, _ :: r => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact (fst_zip_sublist l r).cons_cons a

/-- Among the uses with their setups, two of one kind's key are one, where the keys of the kinds
are apart. -/
theorem entry_unique {uses : List Use} (setups : SetupsOf I uses)
    (apart : (uses.map (·.kind.key)).Nodup) {one other : Use × Val I.carrier}
    (first : one ∈ withSetups I setups) (second : other ∈ withSetups I setups)
    (same : one.1.kind.key = other.1.kind.key) : one = other := by
  have keys : ((withSetups I setups).map fun entry => entry.1.kind.key).Nodup := by
    have sub : ((withSetups I setups).map Prod.fst).Sublist uses := by
      unfold withSetups
      exact fst_zip_sublist _ _
    have := apart.sublist (sub.map (·.kind.key))
    simpa [List.map_map, Function.comp_def] using this
  exact List.inj_on_of_nodup_map keys first second same

/-- The entry of a label's kind is the use of that kind with its setup. -/
theorem entryAt?_eq {uses : List Use} (setups : SetupsOf I uses)
    (apart : (uses.map (·.kind.key)).Nodup) {entry : Use × Val I.carrier}
    (member : entry ∈ withSetups I setups) {label : OracleLabel}
    (kind : label.kind = entry.1.kind.key) : entryAt? I setups label = some entry := by
  unfold entryAt?
  cases found : (withSetups I setups).find? fun entry => decide (entry.1.kind.key = label.kind) with
  | none =>
    have := List.find?_eq_none.mp found entry member
    simp [kind] at this
  | some other =>
    have inside := List.mem_of_find?_eq_some found
    have holds := List.find?_some found
    simp only [decide_eq_true_eq] at holds
    exact congrArg some (entry_unique setups apart inside member (holds.trans kind))

/-- The types at a label that the use of its kind serves: those of the grounds are the code's, that
of what a prover keeps is the one that it runs the use with, and those of the label are the kind's,
each at the label's naturals. -/
theorem types_served {uses : List Use} (apart : (uses.map (·.kind.key)).Nodup) {use : Use}
    (member : use ∈ uses) (declared : v.kind? use.kind.key = some use.kind)
    {label : OracleLabel} (kind : label.kind = use.kind.key)
    (served : (groundsOf uses).serves label = true) :
    (groundsOf uses).com label = use.code.com.eval label.naturals [] [] ∧
    (groundsOf uses).evidence label = use.code.evidence.eval label.naturals [] [] ∧
    (∀ runs, keptOf uses runs label = (runs use).kept.eval label.naturals [] []) ∧
    label.payload v = use.kind.payload.eval label.naturals [] [] ∧
    label.index v = use.kind.index.eval label.naturals [] [] ∧
    label.answer v = use.kind.answer.eval label.naturals [] [] ∧
    label.naturals.length = use.kind.statics.naturals := by
  obtain ⟨found, here⟩ := Option.isSome_iff_exists.mp served
  have inside : found ∈ uses := List.mem_of_find?_eq_some here
  have holds := List.find?_some here
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, beq_iff_eq] at holds
  obtain rfl : found = use :=
    List.inj_on_of_nodup_map apart inside member (holds.1.1.trans kind)
  obtain ⟨key, naturals, types⟩ := label
  obtain rfl : types = [] := holds.1.2
  obtain rfl : key = found.kind.key := kind
  have at_ : useAt? uses ⟨found.kind.key, naturals, []⟩ = some found := here
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, holds.2⟩
  · simp only [groundsOf, at_]
  · simp only [groundsOf, at_]
  · intro runs
    simp only [keptOf, at_]
  · simp only [OracleLabel.payload, declared]; rfl
  · simp only [OracleLabel.index, declared]; rfl
  · simp only [OracleLabel.answer, declared]; rfl

/-- The setup of a use among the setups reads at the type of the use's setup. -/
theorem setup_reads : {uses : List Use} → (setups : SetupsOf I uses) →
    {entry : Use × Val I.carrier} → entry ∈ withSetups I setups →
    Reads I (entry.1.code.setup.eval [] [] []) entry.2
  | [], _, _, member => nomatch member
  | first :: rest, setups, entry, member => by
    change _ × _ at setups
    obtain ⟨one, others⟩ := setups
    change entry ∈ (first, encode I.carrier _ one) :: withSetups I others at member
    rcases List.mem_cons.mp member with rfl | later
    · exact reads_encode I _ one
    · exact setup_reads others later

/-- The setup of a use whose code has the empty tuple for its setup is the empty tuple. -/
theorem setup_unit {uses : List Use} (setups : SetupsOf I uses) {use : Use} {setup : Val I.carrier}
    (inside : (use, setup) ∈ withSetups I setups) (unit : use.code.setup = Core.unit) :
    setup = .tuple [] := by
  have reads := setup_reads setups inside
  rw [unit] at reads
  obtain ⟨items, rfl, all⟩ := (reads_tuple I).mp reads
  cases items with
  | nil => rfl
  | cons first rest => exact absurd all (by
      change ¬ (decodeAll I.carrier [] (first :: rest)).isSome = true
      simp [decodeAll])

/-- What serving a kind gives of the check and the type of the setup. -/
theorem signature_of_serves {vocabulary : Vocabulary} {use : Use}
    (serves : use.code.serves vocabulary use.kind = true) (naturals : List Nat) :
    use.code.setup.eval naturals [] [] = use.code.setup.eval [] [] [] ∧
    use.code.check.signature.naturals = use.kind.statics.naturals ∧
    use.code.check.signature.parameters =
      [use.code.setup, use.code.com, use.kind.index, use.kind.answer, use.code.evidence] ∧
    use.code.check.signature.result = .bool := by
  unfold CommitmentCode.serves at serves
  simp only [Bool.and_eq_true] at serves
  obtain ⟨⟨⟨⟨⟨_, setupFormed⟩, _⟩, _⟩, _⟩, fills⟩ := serves
  simp only [Signature.fills, CommitmentCode.checkSlot, Bool.and_eq_true, beq_iff_eq] at fills
  exact ⟨Ty.eval_congr 0 [] naturals [] [] [] (fun _ below => absurd below (Nat.not_lt_zero _))
      (fun _ _ found => by simp at found) _ 0 [] []
      (fun _ below => absurd below (Nat.not_lt_zero _))
      (Vocabulary.wellScoped_of_forms setupFormed),
    fills.1.1.1, of_decide_eq_true fills.1.1.2, of_decide_eq_true fills.1.2⟩

/-- What serving a kind beside the code of a commitment gives of the two programs of a prover. -/
theorem signatures_of_committing {vocabulary : Vocabulary} {use : Use}
    {committing : CommittingCode}
    (serves : committing.serves use.code vocabulary use.kind = true) :
    (committing.commit.signature.naturals = use.kind.statics.naturals ∧
      committing.commit.signature.parameters = [use.code.setup, use.kind.payload] ∧
      committing.commit.signature.result = .tuple [use.code.com, committing.kept]) ∧
    (committing.present.signature.naturals = use.kind.statics.naturals ∧
      committing.present.signature.parameters =
        [use.code.setup, use.kind.payload, committing.kept, use.kind.index] ∧
      committing.present.signature.result = use.code.evidence) := by
  unfold CommittingCode.serves at serves
  simp only [Bool.and_eq_true] at serves
  obtain ⟨⟨_, commitFills⟩, presentFills⟩ := serves
  simp only [Signature.fills, CommittingCode.commitSlot, Bool.and_eq_true, beq_iff_eq]
    at commitFills
  simp only [Signature.fills, CommittingCode.presentSlot, Bool.and_eq_true, beq_iff_eq]
    at presentFills
  exact ⟨⟨commitFills.1.1.1, of_decide_eq_true commitFills.1.1.2,
      of_decide_eq_true commitFills.1.2⟩,
    ⟨presentFills.1.1.1, of_decide_eq_true presentFills.1.1.2,
      of_decide_eq_true presentFills.1.2⟩⟩

/-- **The verifier's share, for every code**: the test that the code gives is the check of each
use that serves its kind, at its setup. -/
theorem checkShare_of_code {vocabulary : Vocabulary} {uses : List Use} (setups : SetupsOf I uses)
    (apart : (uses.map (·.kind.key)).Nodup)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind)
    (checked : ∀ use ∈ uses, use.code.check.checked v false = true) :
    ∀ entry ∈ withSetups I setups,
      CheckShare I (groundsOf uses) (testOf I setups) entry.1 entry.2 := by
  intro entry inside occurrence kind
  have member : entry.1 ∈ uses := (List.of_mem_zip inside).1
  obtain ⟨label, com, index, answer, evidence⟩ := occurrence
  have served : (groundsOf uses).serves label = true := groundsOf_only I uses label com
  obtain ⟨comAt, evidenceAt, _, _, indexAt, answerAt, count⟩ :=
    types_served apart member (declared _ member) kind served
  obtain ⟨setupAt, naturalsAt, parametersAt, resultAt⟩ :=
    signature_of_serves (serves _ member) label.naturals
  have safe := meaning_safe I false entry.1.code.check (checked _ member) label.naturals
    [entry.2, encode I.carrier _ com, encode I.carrier _ index.val, encode I.carrier _ answer,
      encode I.carrier _ evidence] (count.trans naturalsAt.symm) (by
      rw [parametersAt]
      simp only [groundAll, List.map_cons, List.map_nil, readsAll_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, readsAll_nil I⟩
      · rw [setupAt]; exact setup_reads setups inside
      · rw [← comAt]; exact reads_encode I _ com
      · rw [← indexAt]; exact reads_encode I _ index.val
      · rw [← answerAt]; exact reads_encode I _ answer
      · rw [← evidenceAt]; exact reads_encode I _ evidence)
  rw [resultAt] at safe
  simp only [testOf, entryAt?_eq setups apart inside kind]
  exact (written_of_safe I (decode I.carrier .bool) Val.bool
    (fun value reads => by
      obtain ⟨bit, rfl⟩ := (reads_bool I).mp reads
      exact ⟨bit, rfl, rfl⟩) safe).symm

/-- **The prover's share, for every code**: the two programs that the code gives are the commit
and the present that the prover runs of each use that serves its kind, at its setup. -/
theorem commitShare_of_code {vocabulary : Vocabulary} {uses : List Use} (setups : SetupsOf I uses)
    (runs : Use → CommittingCode) (apart : (uses.map (·.kind.key)).Nodup)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true)
    (commits : ∀ use ∈ uses, (runs use).serves use.code vocabulary use.kind = true)
    (declared : ∀ use ∈ uses, v.kind? use.kind.key = some use.kind)
    (checked : ∀ use ∈ uses, (runs use).commit.checked v false = true ∧
      (runs use).present.checked v false = true) :
    ∀ entry ∈ withSetups I setups,
      CommitShare I (groundsOf uses) (programsOf I setups runs) ⟨entry.1, runs entry.1⟩
        entry.2 := by
  intro entry inside
  have member : entry.1 ∈ uses := (List.of_mem_zip inside).1
  constructor
  · intro label payload kind
    obtain ⟨comAt, _, keptAt, payloadAt, _, _, count⟩ :=
      types_served apart member (declared _ member) kind payload.property
    have setupAt := (signature_of_serves (serves _ member) label.naturals).1
    obtain ⟨⟨naturalsAt, parametersAt, resultAt⟩, _⟩ :=
      signatures_of_committing (commits _ member)
    have safe := meaning_safe I false (runs entry.1).commit (checked _ member).1 label.naturals
      [entry.2, encode I.carrier (label.payload v) payload.val] (count.trans naturalsAt.symm) (by
        rw [parametersAt]
        simp only [groundAll, List.map_cons, List.map_nil, readsAll_cons]
        refine ⟨?_, ?_, readsAll_nil I⟩
        · rw [setupAt]; exact setup_reads setups inside
        · rw [← payloadAt]; exact reads_encode I _ payload.val)
    have result : (runs entry.1).commit.signature.result.eval label.naturals [] [] =
        .tuple [(groundsOf uses).com label, keptOf uses runs label] := by
      rw [resultAt, comAt, keptAt]
      rfl
    rw [result] at safe
    simp only [programsOf, entryAt?_eq setups apart inside kind]
    exact (written_of_safe I _ _ (fun value reads => by
      obtain ⟨typed, read, back⟩ := written_of_reads I _ value reads
      exact ⟨(typed.1, typed.2.1), by rw [read]; rfl, back⟩) safe).symm
  · intro label payload kept index kind
    obtain ⟨_, evidenceAt, keptAt, payloadAt, indexAt, _, count⟩ :=
      types_served apart member (declared _ member) kind payload.property
    have setupAt := (signature_of_serves (serves _ member) label.naturals).1
    obtain ⟨_, naturalsAt, parametersAt, resultAt⟩ := signatures_of_committing (commits _ member)
    have safe := meaning_safe I false (runs entry.1).present (checked _ member).2 label.naturals
      [entry.2, encode I.carrier (label.payload v) payload.val, encode I.carrier _ kept,
        encode I.carrier _ index.val] (count.trans naturalsAt.symm) (by
        rw [parametersAt]
        simp only [groundAll, List.map_cons, List.map_nil, readsAll_cons]
        refine ⟨?_, ?_, ?_, ?_, readsAll_nil I⟩
        · rw [setupAt]; exact setup_reads setups inside
        · rw [← payloadAt]; exact reads_encode I _ payload.val
        · rw [← keptAt]; exact reads_encode I _ kept
        · rw [← indexAt]; exact reads_encode I _ index.val)
    rw [resultAt, ← evidenceAt] at safe
    simp only [programsOf, entryAt?_eq setups apart inside kind]
    exact (written_of_safe I _ _ (fun value reads => by
      obtain ⟨typed, read, back⟩ := written_of_reads I _ value reads
      exact ⟨typed, read, back⟩) safe).symm

/-- A label that a use serves is of the kind of a use with its setup. -/
theorem entry_of_served {uses : List Use} (setups : SetupsOf I uses) {label : OracleLabel}
    (served : (groundsOf uses).serves label = true) :
    ∃ entry ∈ withSetups I setups, label.kind = entry.1.kind.key := by
  obtain ⟨use, found⟩ := Option.isSome_iff_exists.mp served
  have member : use ∈ uses := List.mem_of_find?_eq_some found
  have kind : use.kind.key = label.kind := by
    have holds := List.find?_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
    exact holds.1.1
  have paired : ∀ (uses : List Use) (setups : SetupsOf I uses), use ∈ uses →
      ∃ setup, (use, setup) ∈ uses.zip (encodeAll I.carrier _ setups) := by
    intro uses
    induction uses with
    | nil => intro _ member; cases member
    | cons first rest ih =>
      intro setups member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, List.mem_cons_self⟩
      · obtain ⟨setup, inside⟩ := ih setups.2 later
        exact ⟨setup, List.mem_cons_of_mem _ inside⟩
  obtain ⟨setup, inside⟩ := paired uses setups member
  exact ⟨_, inside, kind.symm⟩

/-- **A test that is the check of each use is the test that the code gives.** -/
theorem testOf_of_shares {uses : List Use} (setups : SetupsOf I uses)
    (apart : (uses.map (·.kind.key)).Nodup)
    {test : Occurrence I (groundsOf uses) → Process I Bool}
    (shares : ∀ entry ∈ withSetups I setups,
      CheckShare I (groundsOf uses) test entry.1 entry.2) :
    testOf I setups = test := by
  funext occurrence
  obtain ⟨entry, inside, kind⟩ :=
    entry_of_served setups (groundsOf_only I uses occurrence.1 occurrence.2.1)
  unfold testOf
  rw [entryAt?_eq setups apart inside kind]
  dsimp only
  rw [shares entry inside occurrence kind, map_eq_bind_pure_comp, bind_assoc]
  exact bind_pure _

/-- **The commit that the code gives at a label is the program that the COMMIT of the use of its
kind is**, at the use's setup and the payload written. -/
theorem programsOf_commit {uses : List Use} (setups : SetupsOf I uses)
    (runs : Use → CommittingCode) (apart : (uses.map (·.kind.key)).Nodup)
    {entry : Use × Val I.carrier} (inside : entry ∈ withSetups I setups) {label : OracleLabel}
    (payload : SentOf I (groundsOf uses) label) (kind : label.kind = entry.1.kind.key)
    {program : Process I (ComOf I (groundsOf uses) label × KeptOf I (keptOf uses runs) label)}
    (share : meaning I (runs entry.1).commit label.naturals
        [entry.2, encode I.carrier (label.payload v) payload.val] =
      (fun made => Val.tuple [encode I.carrier _ made.1, encode I.carrier _ made.2]) <$>
        program) :
    (programsOf I setups runs).commit label payload = program := by
  unfold programsOf
  dsimp only
  rw [entryAt?_eq setups apart inside kind]
  dsimp only
  rw [share, map_eq_bind_pure_comp, bind_assoc]
  refine Eq.trans (bind_congr fun made => ?_) (bind_pure _)
  have read := decode_encode I.carrier
    (.tuple [(groundsOf uses).com label, keptOf uses runs label]) (made.1, made.2, ())
  change orEnd (inScope ((decode I.carrier (.tuple [_, _])
    (encode I.carrier (.tuple [_, _]) (made.1, made.2, ()))).map _)) = _
  exact congrArg (fun found => orEnd (I := I) (inScope (found.map fun made =>
    ((made.1, made.2.1) : ComOf I (groundsOf uses) label × KeptOf I (keptOf uses runs) label))))
    read

/-- **The present that the code gives at a label is the program that the PRESENT of the use of its
kind is**, at the use's setup and the values written. -/
theorem programsOf_present {uses : List Use} (setups : SetupsOf I uses)
    (runs : Use → CommittingCode) (apart : (uses.map (·.kind.key)).Nodup)
    {entry : Use × Val I.carrier} (inside : entry ∈ withSetups I setups) {label : OracleLabel}
    (payload : SentOf I (groundsOf uses) label) (kept : KeptOf I (keptOf uses runs) label)
    (index : QueryPosition I label) (kind : label.kind = entry.1.kind.key)
    {program : Process I (EvidenceOf I (groundsOf uses) label)}
    (share : meaning I (runs entry.1).present label.naturals
        [entry.2, encode I.carrier (label.payload v) payload.val,
          encode I.carrier _ kept, encode I.carrier _ index.val] =
      encode I.carrier _ <$> program) :
    (programsOf I setups runs).present label payload kept index = program := by
  unfold programsOf
  dsimp only
  rw [entryAt?_eq setups apart inside kind]
  dsimp only
  rw [share, map_eq_bind_pure_comp, bind_assoc]
  refine Eq.trans (bind_congr fun made => ?_) (bind_pure _)
  change orEnd (inScope (decode I.carrier _ (encode I.carrier _ made))) = _
  rw [decode_encode]
  rfl

/-- **Under fixed functions, the commit that the code gives at a label gives what the COMMIT of
the use of its kind gives**, read at the types of the grounds. -/
theorem programsOf_commit_fixed {uses : List Use} (setups : SetupsOf I uses)
    (runs : Use → CommittingCode) (apart : (uses.map (·.kind.key)).Nodup)
    {entry : Use × Val I.carrier} (inside : entry ∈ withSetups I setups) {label : OracleLabel}
    (payload : SentOf I (groundsOf uses) label) (kind : label.kind = entry.1.kind.key)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (made : ComOf I (groundsOf uses) label × KeptOf I (keptOf uses runs) label)
    (share : simulateQ (fixedAll I fixed) (meaning I (runs entry.1).commit label.naturals
        [entry.2, encode I.carrier (label.payload v) payload.val]) =
      some (Val.tuple [encode I.carrier _ made.1, encode I.carrier _ made.2])) :
    simulateQ (fixedAll I fixed) ((programsOf I setups runs).commit label payload) = some made := by
  unfold programsOf
  dsimp only
  rw [entryAt?_eq setups apart inside kind]
  dsimp only
  rw [simulateQ_bind, share]
  have read := decode_encode I.carrier
    (.tuple [(groundsOf uses).com label, keptOf uses runs label]) (made.1, made.2, ())
  change simulateQ _ (orEnd (inScope ((decode I.carrier (.tuple [_, _])
    (encode I.carrier (.tuple [_, _]) (made.1, made.2, ()))).map _))) = _
  rw [read]
  rfl

/-- **Under fixed functions, the present that the code gives at a label gives what the PRESENT of
the use of its kind gives**, read at the type of the evidence. -/
theorem programsOf_present_fixed {uses : List Use} (setups : SetupsOf I uses)
    (runs : Use → CommittingCode) (apart : (uses.map (·.kind.key)).Nodup)
    {entry : Use × Val I.carrier} (inside : entry ∈ withSetups I setups) {label : OracleLabel}
    (payload : SentOf I (groundsOf uses) label) (kept : KeptOf I (keptOf uses runs) label)
    (index : QueryPosition I label) (kind : label.kind = entry.1.kind.key)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (evidence : EvidenceOf I (groundsOf uses) label)
    (share : simulateQ (fixedAll I fixed) (meaning I (runs entry.1).present label.naturals
        [entry.2, encode I.carrier (label.payload v) payload.val,
          encode I.carrier _ kept, encode I.carrier _ index.val]) =
      some (encode I.carrier _ evidence)) :
    simulateQ (fixedAll I fixed) ((programsOf I setups runs).present label payload kept index) =
      some evidence := by
  unfold programsOf
  dsimp only
  rw [entryAt?_eq setups apart inside kind]
  dsimp only
  rw [simulateQ_bind, share]
  change simulateQ _ (orEnd (inScope (decode I.carrier _ (encode I.carrier _ evidence)))) = _
  rw [decode_encode]
  rfl

/-- **Programs that are the commit and the present of each use are those that the code
gives.** -/
theorem programsOf_of_shares {uses : List Use} (setups : SetupsOf I uses)
    (runs : Use → CommittingCode) (apart : (uses.map (·.kind.key)).Nodup)
    {programs : Programs I (groundsOf uses) (keptOf uses runs)}
    (shares : ∀ entry ∈ withSetups I setups,
      CommitShare I (groundsOf uses) programs ⟨entry.1, runs entry.1⟩ entry.2) :
    programsOf I setups runs = programs := by
  obtain ⟨commit, present⟩ := programs
  have commits : (programsOf I setups runs).commit = commit := by
    funext label payload
    obtain ⟨entry, inside, kind⟩ := entry_of_served setups payload.property
    exact programsOf_commit setups runs apart inside payload kind
      ((shares entry inside).commit label payload kind)
  have presents : (programsOf I setups runs).present = present := by
    funext label payload kept index
    obtain ⟨entry, inside, kind⟩ := entry_of_served setups payload.property
    exact programsOf_present setups runs apart inside payload kept index kind
      ((shares entry inside).present label payload kept index kind)
  change Programs.mk (programsOf I setups runs).commit (programsOf I setups runs).present = _
  rw [commits, presents]

end Demonstrandum.Opening
