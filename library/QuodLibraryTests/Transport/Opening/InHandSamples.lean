module

public import Demonstrandum.Semantics.Checked.Law
public import Demonstrandum.Semantics.Checked.Reads
public import QuodLibrary.Transport.Opening.Unsampled
public import QuodLibraryTests.Transport.Opening.InHandAccepts

/-! The honest run of the wrappers in hand at a speaking group that draws a sample, at the tree.

**The speaking group** (`repeating`) draws a position of its own and says the vector that has at
every place the witness's item at that position. The sender in hand around it is checked code with
the sample in its interface, which no service of the table serves.

**The programs at a tape** (`programs_resolved`): the programs of the tree ask only its two hashes
(`programs_only`), so they are the same at every tape of samples. The program of `repeating` is not
(`repeating_apart`).

**Acceptance** (`repeating_accepts`): `accepts_of_inHand` at this group. At every tape the group at
names is `told` of the vector made at the tape's first position (`repeating_names`), so it ends the
hearing at an accepted transcript (`endsAt_of_told`).

**The run computed**: from full caches of the line's hash and of the tree's hashes, the honest run
of the vector `5, 9, 4` is the draw of a position and what follows it (`repeating_run`), and after
each of the three positions it is an acceptance (`repeating_drawn`). This does not rest on
`accepts_of_inHand`.

**Control** (`mistaken`): a group whose transcript has the position drawn by the verifier where the
group's own sample is zero, and that sample elsewhere. At every tape that begins with zero the
premise on the speaking group (`EndsAt`) holds of it (`mistaken_endsAt`), and not every outcome of
its honest run is an acceptance (`mistaken_unaccepted`). So the premise is asked at every tape. -/

@[expose] public section

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt vectorUse vectorAt transcriptAt
  vectorHandle spokenAt)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Commitment.Premises.Finite (LC)
open QuodLibraryTests.Commitment.Premises.Finite.Exact (fixedLine hashes)
open scoped Classical

/-! ## Speaking groups that draw a sample -/

/-- A speaking group of the stage that may draw a sample, with the statements of its body. -/
def sampler (body : List Statement) : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, vectorAt 3], spokenAt 3,
          ⟨[Core.sample.key, .ofKind (key% "vector") .send, Core.getCoin.key], []⟩⟩
        body := .mk body 0 } 0 [] [] [] []

/-- The speaking group that draws a position of its own, and says the vector that has at every place
the witness's item at that position. -/
def repeating : Resolved := sampler [
  .op (.bounded (.literal 3)) Core.sample.key ⟨[], [.bounded (.literal 3)]⟩ [],
  .compute .nat (.function Core.sequenceItem.key ⟨[.literal 3], [.nat]⟩ [1, 0]),
  .compute (vectorAt 3) (.sequence [0, 0, 0]),
  .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [0],
  .op (.bounded (.literal 3)) Core.getCoin.key ⟨[], [.bounded (.literal 3)]⟩ [],
  .compute (transcriptAt 3) (.tuple [1, 0]),
  .compute Core.unit (.tuple []),
  .compute (.tuple []) (.tuple []),
  .compute (spokenAt 3) (.tuple [2, 1, 0])]

/-- The sender in hand at the tree around a speaking group that may draw a sample. -/
def senderOf (speaker : Resolved) : Resolved :=
  senderInHand (jointAt 3) Run.committed [Core.sample.key] Run.root 0 1 1 speaker (decisionAt 3 2)
    reader 0 [] senderTypes

-- The sender around `repeating` performs the sample, which no service of the table serves.
example : Core.sample.key ∈ (senderOf repeating).signature.interface.keys ∧
    Core.sample.key ∉ services.served :=
  ⟨by decide +kernel, sample_unserved services serviceInstalled⟩

/-- What `repeating` performs: the kind's send, the coin and the sample. -/
theorem repeating_speaks (stated known : Val J.carrier) :
    Effects.Only ([Core.send.key, Core.getCoin.key] ++ Run.uses.map (.ofKind ·.kind.key .send) ++
        [Core.sample.key])
      (meaning J repeating [] [stated, known]) :=
  (Effects.of_checked J false repeating (by decide +kernel) [] [stated, known]).mono
    (by decide +kernel)

/-- `repeating` gives three values: it is checked code, whose result is a tuple of three. -/
theorem repeating_triple (stated : El J.carrier claim) (known : El J.carrier witness) :
    Safe J (fun _ => True) (fun value => ∃ items, value = Val.tuple items ∧ items.length = 3)
      (meaning J repeating [] [encode J.carrier claim stated, encode J.carrier witness known]) := by
  have typed : ReadsAll J (groundAll [] [] [] repeating.signature.parameters)
      [encode J.carrier claim stated, encode J.carrier witness known] :=
    (congrArg Option.isSome
      (decodeAll_encodeAll J.carrier [claim, witness] (stated, known, ()))).trans rfl
  refine safe_mono J (meaning_safe J false repeating (by decide +kernel) [] _ rfl typed)
    (fun _ _ => trivial) fun value reads => ?_
  obtain ⟨items, rfl, all⟩ := (reads_tuple J).mp reads
  exact ⟨items, rfl, ReadsAll.length_eq J all⟩

/-! ## The programs of the tree at a tape -/

/-- The package of the tree that commits is checked, as a part of the sender around `repeating`. -/
theorem committing_checked :
    (committingInHand (jointAt 3) Run.committed).checked (jointAt 3) = true :=
  QuodLibrary.Transport.committing_checked (uses := Run.committed) (jointAt 3) [Core.sample.key]
    Run.root 0 1 1 repeating (decisionAt 3 2) reader 0 [] senderTypes (by decide +kernel)

/-- **The programs of the tree are the same at every tape**: they ask only the tree's two hashes. -/
theorem programs_resolved (tape : Tape J) (label : OracleLabel) (payload : SentOf J g label) :
    resolved J tape (programs.commit label payload) = programs.commit label payload ∧
      ∀ kept index, resolved J tape (programs.present label payload kept index) =
        programs.present label payload kept index :=
  have ⟨commits, presents⟩ := programs_only programs setups commitShares (jointAt 3)
    committing_checked
  have apart : Core.sample.key ∉ proversAsk Run.committed := by decide +kernel
  ⟨resolved_of_only apart (commits label payload) tape,
    fun kept index => resolved_of_only apart (presents label payload kept index) tape⟩

/-! ## Acceptance -/

/-- A tape with its first position given. -/
def withFirst (first : Fin 3) (rest : Tape J) : Tape J := fun place type =>
  match place with
  | 0 => if same : draw = type then same ▸ (show CoinOf J draw from first) else rest 0 type
  | place + 1 => rest (place + 1) type

/-- A tape is itself with its first position. -/
theorem withFirst_eq (tape : Tape J) : withFirst (tape 0 draw) tape = tape := by
  funext place type
  cases place with
  | zero =>
    by_cases same : draw = type
    · subst same
      simp [withFirst]
    · simp [withFirst, same]
  | succ => rfl

/-- **At every tape `repeating` at names is `told` of the vector that has at every place the
witness's item at the tape's first position.** -/
theorem repeating_names (vector : Vector) (tape : Tape J) :
    atNames g repeating vector tape =
      told (uses := Run.uses) (by decide +kernel)
        fun _ => vector (show Fin 3 from tape 0 draw) := by
  have each (first : Fin 3) (rest : Tape J) : atNames g repeating vector (withFirst first rest) =
      told (uses := Run.uses) (by decide +kernel) (reread fun _ => vector first) := by
    fin_cases first <;> kernel_rfl
  have found := each (show Fin 3 from tape 0 draw) tape
  rw [show withFirst (show Fin 3 from tape 0 draw) tape = tape from withFirst_eq tape,
    reread_eq] at found
  exact found

/-- **Control**: `repeating` asks a sample, and at two tapes whose first positions differ it is two
programs, of the vector `5, 9, 4`. -/
theorem repeating_apart {first second : Tape J} (apart : first 0 draw ≠ second 0 draw) :
    resolved J first (meaning J repeating [] [encode J.carrier claim (),
        encode J.carrier witness (![5, 9, 4] : Vector)]) ≠
      resolved J second (meaning J repeating [] [encode J.carrier claim (),
        encode J.carrier witness (![5, 9, 4] : Vector)]) := by
  intro same
  have named := (repeating_names ![5, 9, 4] first).symm.trans
    ((congrArg (fun program => (·.1) <$> (simulateQ (speakingNames J g 0)
      (givenView J <$> program)).run 0) same).trans (repeating_names ![5, 9, 4] second))
  have said (vector : Vector) := told_said (uses := Run.uses) (by decide +kernel)
    (own := signature J) ⟨fun _ => none⟩ (fun _ => first 0) vector
  obtain ⟨_, one⟩ := said fun _ => (![5, 9, 4] : Vector) (show Fin 3 from first 0 draw)
  obtain ⟨_, two⟩ := said fun _ => (![5, 9, 4] : Vector) (show Fin 3 from second 0 draw)
  rw [named, two] at one
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Path.Step.heard.injEq,
    Heard.oracle.injEq, heq_eq_eq, true_and, sentAt] at one
  have distinct : Function.Injective (![5, 9, 4] : Vector) := by decide
  exact apart (distinct (congrFun (congrArg Subtype.val one.2.1) (0 : Fin 3))).symm

/-- **The verifier in hand at the tree accepts what the sender in hand around `repeating` writes**,
of every tag and every vector and from every two caches. -/
theorem repeating_accepts (given : ElAll J.carrier [.bytes, claim, witness]) (lc : LC)
    (cache : services.prim.QueryCache) :
    ∀ ended ∈ support ((services.model.honest (verifierAt Run.uses reader) (senderOf repeating) []
        .bytes [encode J.carrier .bytes given.1, encode J.carrier claim given.2.1]
        (encode J.carrier witness given.2.2.1)).run (services.state lc cache)),
      ended.1 = true := by
  refine @accepts_of_inHand _ 1 1 services
    (fun type => inferInstanceAs (SampleableType (CoinOf J type)))
    serviceInstalled ?apart install (jointAt 3) Run.uses Run.runs provider prover keptAs opens
    reads 0 exact canonical said serves fits ?unsampled setups
    Run.root (hearerAt 3) (decisionAt 3 2) repeating reader [] [] verifierTypes senderTypes claim
    witness typedInHand typedSenderInHand rfl [Core.sample.key] ?own ?hears ?asks repeating_speaks
    repeating_triple ?carried ?paid ?projected ?decides ?commits ?checked ?covered ?proved
    ?provided given ?passes ?permits lc cache
  case decides => exact testOf_of_shares setups (by decide +kernel) shares ▸ decides
  case commits =>
    exact programsOf_of_shares setups _ (by decide +kernel) commitShares ▸ commitsTable
  case apart => decide +kernel
  case unsampled => decide +kernel
  case own => decide +kernel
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
    exact fun cells choose tape =>
      endsAt_of_told (repeating_names given.2.2.1 tape) cells choose
  case permits => exact permitted given.2.1

/-! ## The run computed -/

/-- The honest run of the sender around a speaking group, at the vector `5, 9, 4` and from the
caches `fixedLine` and `hashes`, which hold every key. -/
noncomputable abbrev honestAt (speaker : Resolved) :
    ProbComp (Bool × services.model.world.State) :=
  (services.model.honest (verifierAt Run.uses reader) (senderOf speaker) [] .bytes
    [.bytes ⟨#[]⟩, .tuple []] (.sequence #[.nat 5, .nat 9, .nat 4])).run
      (services.state fixedLine hashes)

/-- What follows the draw of a position, `drawn`, at the head of an honest run. Of a run with
another head, it is a refusal. -/
noncomputable def following (run : ProbComp (Bool × services.model.world.State)) (drawn : Fin 3) :
    ProbComp (Bool × services.model.world.State) :=
  OracleComp.construct (C := fun _ => ProbComp (Bool × services.model.world.State))
    (fun _ => pure (false, services.state ∅ ∅))
    (fun asked next _ =>
      if same : asked = 2 then next (same ▸ drawn) else pure (false, services.state ∅ ∅)) run

/-- The honest run around `repeating` is the draw of a position and what follows it. -/
theorem repeating_run :
    honestAt repeating = (($[0..2] : ProbComp (Fin 3)) >>= following (honestAt repeating)) := by
  kernel_rfl

/-- **After each of the three positions the honest run around `repeating` is an acceptance.** -/
theorem repeating_drawn (drawn : Fin 3) :
    following (honestAt repeating) drawn = pure (true, services.state fixedLine hashes) := by
  fin_cases drawn <;> kernel_rfl

/-! ## Control: a premise at some tapes alone -/

/-- The speaking group that says its witness, and whose transcript has the position drawn by the
verifier where the group's own sample is zero, and that sample elsewhere. -/
def mistaken : Resolved := sampler [
  .op (.bounded (.literal 3)) Core.sample.key ⟨[], [.bounded (.literal 3)]⟩ [],
  .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [1],
  .op (.bounded (.literal 3)) Core.getCoin.key ⟨[], [.bounded (.literal 3)]⟩ [],
  .compute .nat (.natural (.literal 0)),
  .compute .bool (.function Core.boundedIs.key ⟨[.literal 3], []⟩ [0, 3]),
  .branch (transcriptAt 3) .boolean 0 [
    .mk [.compute (transcriptAt 3) (.tuple [3, 4])] 0,
    .mk [.compute (transcriptAt 3) (.tuple [3, 2])] 0],
  .compute Core.unit (.tuple []),
  .compute (.tuple []) (.tuple []),
  .compute (spokenAt 3) (.tuple [2, 1, 0])]

-- The sender around `mistaken` is checked code.
example : (senderOf mistaken).checked (jointAt 3) = true := by decide +kernel

/-- **At every tape that begins with zero the premise on the speaking group holds of
`mistaken`**, at every vector. -/
theorem mistaken_endsAt (vector : Vector) (rest : Tape J) :
    EndsAt (hashes := [treeHash]) provider prover mistaken vector (withFirst 0 rest) := by
  have same : atNames g mistaken vector (withFirst 0 rest) =
      told (uses := Run.uses) (by decide +kernel) (reread vector) := by kernel_rfl
  exact endsAt_of_told same

/-- The honest run around `mistaken` is the draw of a position and what follows it. -/
theorem mistaken_run :
    honestAt mistaken = (($[0..2] : ProbComp (Fin 3)) >>= following (honestAt mistaken)) := by
  kernel_rfl

/-- After the position two the honest run around `mistaken` is a refusal. After the two others it is
an acceptance: there the transcript has the position that the verifier drew, which is one. -/
theorem mistaken_drawn (drawn : Fin 3) :
    following (honestAt mistaken) drawn =
      pure (decide (drawn ≠ 2), services.state fixedLine hashes) := by
  fin_cases drawn <;> kernel_rfl

/-- **Control**: at `mistaken`, not every outcome of the honest run is an acceptance. -/
theorem mistaken_unaccepted :
    ¬ ∀ ended ∈ support (honestAt mistaken), ended.1 = true := by
  rw [mistaken_run]
  intro all
  have refused := all (false, services.state fixedLine hashes) <| by
    rw [mem_support_bind_iff]
    refine ⟨2, by simp, ?_⟩
    rw [mistaken_drawn]
    exact (mem_support_pure_iff _ _).mpr rfl
  cases refused

end QuodLibraryTests.Commitment.Premises.Tree

end
