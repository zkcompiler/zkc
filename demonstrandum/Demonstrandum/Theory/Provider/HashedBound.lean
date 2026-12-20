module

public import Demonstrandum.Theory.Provider.HashedKept
public import Demonstrandum.Theory.Provider.Referee
public import Demonstrandum.Theory.Provider.Blocks

/-!
# The bound of the game of a provider over a hash, proved once

At one opening, under the hash drawn as it is asked, the player of the game of the provider of
a commitment to vectors wins with at most the loss in its budget, at the commitment's weight
(`Hashed.Checking.bounded`), so the game is routed to no problem
(`Hashed.Checking.providerTheorem`). The commitment enters through what it supplies for
soundness (`Hashed.Checking.Sound`) and nothing else: no prover's side is read.

The argument is the potential argument of the binding of a commitment package, over the state
of the hash. The invariant `Hashed.Kept` holds at the start. Each step of the player's world,
with the cells of the table beside it, breaks it with at most the increase of the potential
(`Hashed.world_potentialStep`, `tableWorld_potentialStep`). After the play, the opening phase is
replayed on the values that the player gave: it draws no coin, so the replay is a value, of
lists of the lengths of the bounds (`hearEach_endsWith`, `replay_of_blocksAtMost_zero`). The
check then asks the hash again, under the same steps (`Hashed.Checking.check_logged`), and where
the invariant holds at its end the table that it gives breaks no commitment noted
(`Hashed.Checking.unbroken`), so the player wins with at most what the potential may still grow
to (`Hashed.Checking.brokenVerdict_le`, `Hashed.Checking.afterPlay_le`). The potential at the end
of the check is at most the loss: the log holds the player's queries and the check's, and the
roots noted are those declared and the commitments given (`Hashed.ceiling`).

Nothing is assumed of the order of draws and declarations or of the context; a label with no
opening is not checked, so the queries of its check cost nothing.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The transcripts of a hearing process, and the replay of one that draws no coin -/

section Transcripts

variable {Message CoinType : Type} {Coin : CoinType → Type} {α β Seed : Type}

/-- Every transcript of a hearing process has a property. -/
def Hearing.EndsWith (holds : α → Prop) : Hearing Message CoinType Coin α → Prop
  | .done transcript => holds transcript
  | .reject => True
  | .hear next => ∀ value, Hearing.EndsWith holds (next value)
  | .coin _ next => ∀ value, Hearing.EndsWith holds (next value)

/-- A process followed at each of its transcripts by another: every transcript of the two in
sequence has a property that every transcript of the second has. -/
theorem Hearing.EndsWith.bind {holds : α → Prop} {later : β → Prop}
    {hearing : Hearing Message CoinType Coin α} {next : α → Hearing Message CoinType Coin β}
    (ends : hearing.EndsWith holds)
    (each : ∀ transcript, holds transcript → (next transcript).EndsWith later) :
    (hearing.bind next).EndsWith later := by
  induction hearing with
  | done transcript => exact each transcript ends
  | reject => trivial
  | coin type after step => exact fun value => step value (ends value)
  | hear after step => exact fun value => step value (ends value)

/-- A process with its transcripts changed: every transcript has a property that the change
gives. -/
theorem Hearing.EndsWith.map {holds : α → Prop} {later : β → Prop}
    {hearing : Hearing Message CoinType Coin α} {change : α → β}
    (ends : hearing.EndsWith holds)
    (each : ∀ transcript, holds transcript → later (change transcript)) :
    (hearing.map change).EndsWith later := by
  rw [Hearing.map_eq_bind]
  exact ends.bind each

/-- A number of values heard in turn ends at that many values. -/
theorem hearList_endsWith (count : Nat) :
    (hearList (Message := Message) (Coin := Coin) count).EndsWith
      fun values => values.length = count := by
  induction count with
  | zero => rfl
  | succ count step =>
    rw [hearList_succ, Hearing.EndsWith]
    intro value
    exact step.map (fun values same => by simp [same])

/-- Lists of values heard in turn end at lists of the lengths asked. -/
theorem hearEach_endsWith (counts : List Nat) :
    (hearEach (Message := Message) (Coin := Coin) counts).EndsWith
      fun opened => opened.map List.length = counts := by
  induction counts with
  | nil => rfl
  | cons count rest step =>
    change Hearing.EndsWith _
      ((hearList count).bind fun values => (hearEach rest).map (values :: ·))
    refine (hearList_endsWith count).bind (fun values same => step.map ?_)
    intro others shape
    simp [same, shape]

/-- **The replay of a process that draws no coin is a value.** It reads no cell, and a
transcript that it finds has every property of the process's transcripts. -/
theorem replay_of_blocksAtMost_zero {m : Type → Type} [Monad m] [LawfulMonad m]
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)
    {hearing : Hearing Message CoinType Coin α} {holds : α → Prop}
    (coinless : hearing.blocksAtMost 0) (ends : hearing.EndsWith holds)
    (before heard : List Message) :
    ∃ found, replay draw cell hearing before heard = pure found ∧
      ∀ ended, found = some ended → holds ended.2 := by
  induction heard generalizing hearing before with
  | nil =>
    cases hearing with
    | done transcript =>
      refine ⟨_, replay_done_nil draw cell transcript before, ?_⟩
      rintro _ ⟨⟩
      exact ends
    | reject => exact ⟨none, replay_reject draw cell before [], by simp⟩
    | coin => exact coinless.elim
    | hear next => exact ⟨none, replay_hear_nil draw cell next before, by simp⟩
  | cons value rest step =>
    cases hearing with
    | done transcript =>
      exact ⟨none, replay_done_cons draw cell transcript before value rest, by simp⟩
    | reject => exact ⟨none, replay_reject draw cell before (value :: rest), by simp⟩
    | coin => exact coinless.elim
    | hear next =>
      obtain ⟨found, same, ended⟩ := step (coinless value) (ends value) (before ++ [value])
      rw [replay_hear_cons, same, map_pure]
      refine ⟨_, rfl, ?_⟩
      rintro result isSome
      obtain ⟨inner, wasSome, rfl⟩ := Option.map_eq_some_iff.mp isSome
      exact ended inner wasSome

end Transcripts

/-! ## The shape of what is opened -/

section Shape

variable {Digest Plain Label : Type}

/-- Lists opened of the lengths of the bounds of the handles' labels: each row has the bound of
its label. -/
theorem opened_length_of_shape {handles : Handles Label fun _ => Digest}
    {opened : List (List Plain)} {most : Label → Nat}
    (shape : opened.map List.length = handles.map fun handle => most handle.1) :
    ∀ row ∈ handles.zip opened, row.2.length = most row.1.1 := by
  induction handles generalizing opened with
  | nil => simp
  | cons handle rest step =>
    cases opened with
    | nil => simp at shape
    | cons plains others =>
      simp only [List.map_cons, List.cons.injEq] at shape
      intro row member
      rcases List.mem_cons.mp member with rfl | inside
      · exact shape.1
      · exact step shape.2 _ inside

end Shape

namespace Hashed

/-! ## The check under the logged hash, and the table's agreement -/

namespace Checking

variable {Query Digest Plain Label : Type} {Position Reply Payload : Label → Type}
  [DecidableEq Query] [DecidableEq Digest] [SampleableType Digest] [DecidableEq Label]
  (C : Checking Query Digest Plain Label Position Reply Payload) (sound : C.Sound)
  {CoinType : Type} {Coin : CoinType → Type}
  (prover : Prover Query Digest Plain Label Position Payload Coin)

/-- Every opening of a row, a handle with the plain values opened at it, is left in the log, at
the handle's label and against its digest. -/
def RowLogged (row : ((_ : Label) × Digest) × List Plain) (log : QueryLog (Query →ₒ Digest)) :
    Prop :=
  ∀ plain ∈ row.2, sound.Logged row.1.1 row.1.2 plain log

omit [DecidableEq Digest] in
/-- **The check leaves every opening of every row in the log.** At lists opened of the lengths
of the bounds, with at most `width` openings of each label and at most `height` queries of a
check at each label that is opened at all, the check adds at most
`handles.length * width * height` entries to the log and notes nothing, whether it gives a
table or not; and a table that it gives is the table of the openings, with every opening of
every row left in the log. -/
theorem check_logged (handles : Handles Label fun _ => Digest) (opened : List (List Plain))
    (most : Label → Nat) (width height : Nat) (narrow : ∀ label, most label ≤ width)
    (shallow : ∀ label, 0 < most label → sound.cost label ≤ height)
    (shape : opened.map List.length = handles.map fun handle => most handle.1)
    {before after : State Query Digest Label}
    {result : Option (AnswerTable Label (Name Label) Position Reply)}
    (ran : Runs ((C.provider prover).check handles opened).run before result after) :
    Grows before after (handles.length * width * height) ∧
      ∀ table, result = some table → table = C.table handles opened ∧
        ∀ row ∈ handles.zip opened, C.RowLogged sound row after.2.1 := by
  have length : opened.length = handles.length := by
    simpa using congrArg List.length shape
  simp only [length, ite_true] at ran
  have rows : ∀ verdict stop, Runs ((handles.zip opened).forM fun row =>
      row.2.forM (C.verify row.1.1 row.1.2)).run before verdict stop →
      Grows before stop (handles.length * width * height) ∧
        (verdict = some ⟨⟩ → ∀ row ∈ handles.zip opened, C.RowLogged sound row stop.2.1) := by
    intro verdict stop checked
    rw [Nat.mul_assoc, ← show (handles.zip opened).length = handles.length by simp [length]]
    refine Runs.forM_logged _ _ _ _ ?_ ?_ checked
    · intro row log wider logged within plain member
      exact sound.logged_mono (logged plain member) within
    intro row member start reached accepted checkedRow
    have size := opened_length_of_shape shape row member
    have one : Grows start reached (row.2.length * height) ∧
        (accepted = some ⟨⟩ → C.RowLogged sound row reached.2.1) := by
      refine Runs.forM_logged row.2 _ (fun plain log => sound.Logged row.1.1 row.1.2 plain log) _
        (fun _ _ _ logged within => sound.logged_mono logged within) ?_ checkedRow
      intro plain inRow earlier later one checkedOne
      obtain ⟨grows, logged⟩ := sound.verify_logged checkedOne
      have positive := List.length_pos_of_mem inRow
      rw [size] at positive
      exact ⟨grows.mono (shallow _ positive), logged⟩
    exact ⟨one.1.mono (Nat.mul_le_mul_right _ (size.le.trans (narrow _))), one.2⟩
  rcases ran.some_bind with ⟨lost, rfl⟩ | ⟨⟨⟩, middle, checked, ended⟩
  · exact ⟨(rows _ _ lost).1, by simp⟩
  · obtain ⟨rfl, rfl⟩ := Runs.pure_eq (value := some (C.table handles opened)) ended
    obtain ⟨grows, logged⟩ := rows _ _ checked
    exact ⟨grows, fun table same => ⟨(Option.some.inj same).symm, logged rfl⟩⟩

omit [DecidableEq Query] [SampleableType Digest] in
/-- A handle noted has its log among the roots noted. -/
theorem seen_logOf_note_mem (log : QueryLog (Query →ₒ Digest))
    (seen : Seen (Query →ₒ Digest) Label fun _ => Digest)
    (handles : Handles Label fun _ => Digest) {handle : (_ : Label) × Digest}
    (member : handle ∈ handles) :
    (handle, (seen.note log handles).logOf handle) ∈ seen.note log handles := by
  have found := Seen.lookup_note_of_mem log seen handles member
  rw [Seen.logOf, found, Option.getD_some]
  obtain ⟨earlier, later, split, _⟩ := List.lookup_eq_some_iff.mp found
  rw [split]
  exact List.mem_append_right _ List.mem_cons_self

omit [DecidableEq Digest] in
/-- A position that the table of the openings answers at a name is answered at an opening of
the row at that name: the name holds a commitment of the label asked, and a plain value opened at
it opens the leaf at the position of the vector and is left in the log where every opening of
every row is. -/
theorem table_opened {handles : Handles Label fun _ => Digest} {opened : List (List Plain)}
    {log : QueryLog (Query →ₒ Digest)} {label : Label} {name : Nat}
    {position : Position label} {reply : Reply label}
    (answered : C.table handles opened label name position = some reply)
    (rows : ∀ row ∈ handles.zip opened, C.RowLogged sound row log) :
    ∃ root plain leaf, handles[name]? = some ⟨label, root⟩ ∧ sound.Logged label root plain log ∧
      C.claimed plain (C.index label position) = some leaf ∧
        C.reply label position leaf = reply := by
  unfold table at answered
  obtain ⟨leaf, found, same⟩ := Option.map_eq_some_iff.mp answered
  obtain ⟨⟨⟨handleLabel, root⟩, plains⟩, atName, hit⟩ := Option.bind_eq_some_iff.mp found
  simp only [Option.ite_none_right_eq_some] at hit
  obtain ⟨sameLabel, atPosition⟩ := hit
  change handleLabel = label at sameLabel
  subst sameLabel
  obtain ⟨atHandle, _⟩ := List.getElem?_zip_eq_some.mp atName
  unfold leafOpened at atPosition
  obtain ⟨plain, inRow, read⟩ := List.exists_of_findSome?_eq_some atPosition
  exact ⟨root, plain, leaf, atHandle, rows _ (List.mem_of_getElem? atName) plain inRow, read,
    same⟩

omit [DecidableEq Digest] in
/-- **The table answers at the payload extracted.** Under what the state keeps, a position that
the table of the openings answers at the name of a root noted is answered as the payload
extracted at the root's log reads, where every opening of every row is left in the log. -/
theorem table_agrees {state : State Query Digest Label} (kept : Kept sound.children state)
    {handles : Handles Label fun _ => Digest} {opened : List (List Plain)} {label : Label}
    {name : Nat} {root : Digest} {position : Position label} {reply : Reply label}
    {log : QueryLog (Query →ₒ Digest)} (atName : handles[name]? = some ⟨label, root⟩)
    (isNoted : (⟨label, root⟩, log) ∈ state.2.2)
    (answered : C.table handles opened label name position = some reply)
    (rows : ∀ row ∈ handles.zip opened, C.RowLogged sound row state.2.1) :
    reply = C.read label (C.extract label root log) position := by
  obtain ⟨other, plain, leaf, atOther, logged, claimed, rfl⟩ := C.table_opened sound answered rows
  rw [atName] at atOther
  obtain rfl : root = other := by simpa using atOther
  exact sound.agrees position kept.apart (fun _ member => kept.within _ isNoted _ member)
    (kept.closed _ isNoted) (kept.rooted _ isNoted) logged claimed

/-- **The table of the openings breaks no commitment noted.** Under what the state keeps, where
each handle is noted with its log and every opening of every row is left in the log, no
position that the table answers at the name of a handle differs from the payload extracted. -/
theorem unbroken {state : State Query Digest Label} {handles : Handles Label fun _ => Digest}
    {opened : List (List Plain)} (kept : Kept sound.children state)
    (noted : ∀ handle ∈ handles, (handle, state.2.2.logOf handle) ∈ state.2.2)
    (rows : ∀ row ∈ handles.zip opened, C.RowLogged sound row state.2.1) :
    ¬ (C.provider prover).Broken handles state.2.2 [C.table handles opened] := by
  rintro (⟨table, member, name, ⟨label, root⟩, found, extract, holding, position, reply, answered,
    differs⟩ | ⟨_, handle, _, impossible, _⟩)
  · have same := List.mem_singleton.mp member
    subst table
    change Holding.extracts (C.extract label) = Holding.extracts extract at holding
    cases holding
    exact differs (C.table_agrees sound kept found (noted _ (List.mem_of_getElem? found))
      answered rows)
  · cases impossible

end Checking

/-! ## The bound of the provider's game -/

/-- What the potential may grow to through the check: the potential of a state with the
queries of the check added to the log, `height` for each of at most `width` openings of each of
at most `messages` commitments, and the commitments given added to the roots noted. -/
noncomputable def ceiling {Query Digest Label : Type} [Fintype Digest]
    (weight messages width height : Nat) (state : State Query Digest Label) : ENNReal :=
  let asked := state.2.1.length + messages * width * height
  let noted := state.2.2.length + messages
  ((asked * (weight * asked + noted) : Nat) : ENNReal) / Fintype.card Digest

/-- The potential of a state is at most what it may grow to. -/
theorem potential_le_ceiling {Query Digest Label : Type} [Fintype Digest]
    (weight messages width height : Nat) (state : State Query Digest Label) :
    potential weight state ≤ ceiling weight messages width height state := by
  unfold potential ceiling
  dsimp only
  gcongr <;> omega

/-- A play of the provider's game as its world leaves it: the claim, of a context, commitments
and a number of openings, with the values given; the state of the hash; and the table of
cells. -/
abbrev Played (Query Digest Plain Label Context Seed : Type) : Type :=
  ((Context × Handles Label (fun _ => Digest) × Nat) × List Plain × Unit) ×
    State Query Digest Label ×
    (Cells (Context × Handles Label (fun _ => Digest) × Nat) Plain Seed).QueryCache

namespace Checking

variable {Query Digest Plain Label Context : Type} {Position Reply Payload : Label → Type}
  [DecidableEq Query] [DecidableEq Digest] [DecidableEq Label] [SampleableType Digest]
  [Fintype Digest]
  (C : Checking Query Digest Plain Label Position Reply Payload) (sound : C.Sound)
  {CoinType : Type} {Coin : CoinType → Type}
  (prover : Prover Query Digest Plain Label Position Payload Coin)

/-- **The verdict at one opening is rare where the state keeps what it keeps.** At lists opened
of the lengths of the bounds, from a state that keeps what it keeps and whose potential may
grow to at most a finite limit, the table of the check breaks a commitment given with at most
the limit less the potential: the commitments are noted, the check asks the hash under the
steps of the potential, and where the invariant holds at its end the table breaks nothing. -/
theorem brokenVerdict_le (messages width height : Nat) (most : Label → Nat)
    (narrow : ∀ label, most label ≤ width)
    (shallow : ∀ label, 0 < most label → sound.cost label ≤ height)
    (state : State Query Digest Label) (kept : Kept sound.children state)
    (handles : Handles Label fun _ => Digest) (opened : List (List Plain))
    (shape : opened.map List.length = handles.map fun handle => most handle.1)
    (limit : ENNReal) (finite : limit ≠ ⊤)
    (room : ceiling sound.weight messages width height state ≤ limit) :
    Pr{let won ← (C.provider prover).brokenVerdict messages (Query →ₒ Digest).randomOracle state
        handles opened}[won = true] ≤ limit - potential sound.weight state := by
  classical
  unfold Provider.brokenVerdict
  by_cases few : handles.length ≤ messages
  · rw [ite_eq_left few]
    let noted : State Query Digest Label :=
      (state.1, state.2.1, state.2.2.note state.2.1 handles)
    let check := ((C.provider prover).check handles opened).run
    have renoted := run'_seen check (state.2.2.note state.2.1 handles) state
    change Pr{let won ← (fun checked => decide ((C.provider prover).Broken handles noted.2.2
        checked.toList)) <$> (simulateQ (logged Query Digest Label) check).run' state}[won = true]
        ≤ _
    rw [renoted, StateT.run'_eq, prEvent_map, prEvent_map]
    have steps := logged_potentialStep (Label := Label) sound.children_le
    have rare := prEvent_and_le_of_potential _ _ _ steps.mono steps.step check limit finite noted
      (not_not.mpr (Kept.note kept handles))
    refine le_trans ?_ (rare.trans (tsub_le_tsub_left ?_ limit))
    · refine prEvent_mono_of_support _ _ _ ?_
      rintro ⟨result, after⟩ ran won
      obtain ⟨grows, logged⟩ := C.check_logged sound prover handles opened most width height
        narrow shallow shape (before := noted) (after := after) (result := result) ran
      have broke : (C.provider prover).Broken handles noted.2.2 result.toList :=
        of_decide_eq_true won
      constructor
      · intro keptAfter
        change Kept sound.children after at keptAfter
        rw [← grows.seen] at broke
        cases result with
        | none =>
          rcases broke with ⟨_, member, _⟩ | ⟨_, _, _, _, ⟨_, member, _⟩, _⟩ <;> cases member
        | some table =>
          obtain ⟨rfl, rows⟩ := logged table rfl
          exact C.unbroken sound prover keptAfter
            (fun handle member => by
              rw [grows.seen]
              exact seen_logOf_note_mem _ _ _ member) rows broke
      · have asked : after.2.1.length ≤ state.2.1.length + messages * width * height :=
          grows.bound.trans (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ few)) _)
        have seen : after.2.2.length ≤ state.2.2.length + messages := by
          rw [grows.seen]
          exact (Seen.length_note_le _ _ _).trans (Nat.add_le_add_left few _)
        refine le_trans ?_ room
        change potential sound.weight after ≤ _
        unfold potential ceiling
        dsimp only
        gcongr
    · have more : state.2.2.length ≤ noted.2.2.length := Seen.length_le_note _ _ _
      unfold potential
      gcongr
  · rw [ite_eq_right few]
    exact prEvent_pure_false_le _

variable [∀ type, SampleableType (Coin type)] [DecidableEq Context] [DecidableEq Plain]

/-- The verdict of the provider's game after a play: where the claim asks one opening, the
opening phase is replayed on the values given, over the table that the play left, and the
verdict is that of the check at the state of the hash that the play left; a claim of any other
number of openings does not win. -/
noncomputable def afterPlay (messages : Nat) (most : Label → Nat)
    (drawing : Drawing CoinType Coin)
    (played : Played Query Digest Plain Label Context drawing.Seed) : ProbComp Bool :=
  if played.1.1.2.2 = 1 then
    (replay drawing.draw (fun before =>
        (Cells (Context × Handles Label (fun _ => Digest) × Nat) Plain
          drawing.Seed).randomOracle (played.1.1, before))
      ((C.provider prover).opening played.1.1.2.1 most) [] played.1.2.1).run' played.2.2 >>=
    fun replayed => replayed.elim (pure false) fun found =>
      (C.provider prover).brokenVerdict messages (Query →ₒ Digest).randomOracle played.2.1
        played.1.1.2.1 found.2
  else pure false

/-- **The verdict after a play is rare where the state keeps what it keeps**: the replay of the
opening phase draws no coin and gives lists of the lengths of the bounds, at which the verdict
of the check is rare. -/
theorem afterPlay_le (messages width height : Nat) (most : Label → Nat)
    (narrow : ∀ label, most label ≤ width)
    (shallow : ∀ label, 0 < most label → sound.cost label ≤ height)
    (drawing : Drawing CoinType Coin)
    (played : Played Query Digest Plain Label Context drawing.Seed)
    (kept : Kept sound.children played.2.1) (limit : ENNReal) (finite : limit ≠ ⊤)
    (room : ceiling sound.weight messages width height played.2.1 ≤ limit) :
    Pr{let won ← C.afterPlay prover messages most drawing played}[won = true] ≤
      limit - potential sound.weight played.2.1 := by
  unfold afterPlay
  split
  · let cell := fun before =>
      (Cells (Context × Handles Label (fun _ => Digest) × Nat) Plain drawing.Seed).randomOracle
        (played.1.1, before)
    obtain ⟨found, same, shape⟩ := replay_of_blocksAtMost_zero drawing.draw cell
      (hearEach_blocksAtMost_zero (played.1.1.2.1.map fun handle => most handle.1))
      (hearEach_endsWith (played.1.1.2.1.map fun handle => most handle.1)) [] played.1.2.1
    change replay drawing.draw cell ((C.provider prover).opening played.1.1.2.1 most) []
      played.1.2.1 = _ at same
    rw [same, StateT.run'_eq, StateT.run_pure, map_pure, pure_bind]
    rcases found with _ | ⟨path, opened⟩
    · exact prEvent_pure_false_le _
    · exact C.brokenVerdict_le sound prover messages width height most narrow shallow played.2.1
        kept played.1.1.2.1 opened (shape _ rfl) limit finite room
  · exact prEvent_pure_false_le _

/-- **The bound of the provider's game, proved once.** At one opening, under the hash drawn as
it is asked, with at most `width` queries of each label and at most `height` queries of the hash
in one check at each label that is opened at all, the player's advantage is at most the loss in
its budget, at the commitment's weight. -/
theorem bounded (hashed : Key) (Context : Type) [DecidableEq Context] (most : Label → Nat)
    (messages : Nat) (drawing : Drawing CoinType Coin) (width height : Nat)
    (narrow : ∀ label, most label ≤ width)
    (shallow : ∀ label, 0 < most label → sound.cost label ≤ height) :
    ((C.provider prover).game Context most messages 1 drawing (Query →ₒ Digest).randomOracle ∅
      (classes Query hashed)).bounded (loss Digest hashed sound.weight messages width height) := by
  intro budget player held
  let limit := loss Digest hashed sound.weight messages width height budget
  by_cases infinite : limit = ⊤
  · change _ ≤ limit
    rw [infinite]
    exact le_top
  have hashes := held () _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have declares := held () _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let : ∀ label, DecidableEq (Payload label) := fun _ => Classical.decEq _
  rw [Provider.game_advantage_one (C.provider prover) Context most messages drawing
    (Query →ₒ Digest).randomOracle ∅ (classes Query hashed) player]
  let start : State Query Digest Label ×
      (Cells (Context × Handles Label (fun _ => Digest) × Nat) Plain drawing.Seed).QueryCache :=
    ((∅, [], []), ∅)
  let world' := tabled Query Digest Label
    ((Context × Handles Label (fun _ => Digest) × Nat) × List Plain) drawing.Seed
  let verdict := C.afterPlay (Context := Context) prover messages most drawing
  have room : ∀ played ∈ support ((simulateQ world' (player ())).run start),
      ceiling sound.weight messages width height played.2.1 ≤ limit := by
    intro played member
    have asked := world_log_le (fun _ => rfl) hashes start played member
    have noted := world_seen_le (fun _ => rfl) declares start played member
    simp only [start, List.length_nil, zero_add] at asked noted
    unfold limit ceiling loss
    dsimp only
    gcongr
  have steps : IsPotentialStep world' (fun state => ¬ Kept sound.children state.1)
      (fun state => potential sound.weight state.1) :=
    tableWorld_potentialStep (world_potentialStep sound.children_le)
  have bound := prEvent_bind_and_le_of_potential steps
    (fun played => (fun won => (won, played.2.1)) <$> verdict played)
    (fun outcome => outcome.1 = true)
    (fun outcome => ceiling sound.weight messages width height outcome.2) limit infinite
    (fun played outcome member => ?_) (fun played unbroken => ?_) (player ()) start
    (not_not.mpr (kept_empty sound.children))
  · change Pr{let won ← (simulateQ world' (player ())).run start >>= verdict}[won = true] ≤ limit
    refine le_trans ?_ (bound.trans tsub_le_self)
    rw [← map_bind]
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun played member => ?_
    rw [prEvent_map]
    exact (prEvent_congr _ _ _ fun won => (and_iff_left (room played member)).symm).le
  · rw [support_map] at member
    obtain ⟨_, _, rfl⟩ := member
    exact potential_le_ceiling _ _ _ _ _
  · rw [prEvent_map]
    by_cases fits : ceiling sound.weight messages width height played.2.1 ≤ limit
    · refine (prEvent_mono _ _ (fun won => won = true) (fun won both => both.1)).trans ?_
      exact C.afterPlay_le sound prover messages width height most narrow shallow
        drawing played (not_not.mp unbroken) limit infinite fits
    · refine le_trans (prEvent_mono _ _ (fun _ => False) fun won both => fits both.2) ?_
      simp

/-- **The theorem of a provider over a hash.** At one opening, under the hash drawn as it is
asked, a route from the provider's game to no problem, with the loss in the player's budget, for
any commitment that supplies what soundness asks and any prover's side. -/
noncomputable def providerTheorem (hashed : Key) (Context : Type) [DecidableEq Context]
    (most : Label → Nat) (messages : Nat) (drawing : Drawing CoinType Coin) (width height : Nat)
    (narrow : ∀ label, most label ≤ width)
    (shallow : ∀ label, 0 < most label → sound.cost label ≤ height) :
    ProviderTheorem (C.provider prover) Context most messages 1 drawing
      (Query →ₒ Digest).randomOracle ∅ (classes Query hashed) where
  problems := []
  route := Route.ofBounded
    (C.bounded sound prover hashed Context most messages drawing width height narrow shallow)

end Checking

end Hashed

end

end Demonstrandum
