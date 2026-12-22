module

public import DemonstrandumTests.Source.Follows.Layered
public import DemonstrandumTests.Source.Follows.Caller
public import DemonstrandumTests.Support.ValueReader
import Demonstrandum.Bridge.Line.HeardValues
import Demonstrandum.Bridge.Line.LineReader

/-!
# Runs of the loop of committed rounds

The statement of the loop's ideal interaction (`Layered.layered_ideal`) is of the ends that a path
reaches. Here are the paths: for every list of rounds, each of any message and any position, and
every last position, one reaches the packet of them (`layered_runs`), and the ideal decision
accepts that packet exactly where every round's message is zero where it is asked
(`layered_accepts`). At an interpretation, a reader and messages in hand (`plain`, `values`),
every count of rounds has an accepting run and every positive one a refusing run
(`accepting_run`, `refusing_run`).
-/

namespace DemonstrandumTests.Source.Follows.Runs

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Layers DemonstrandumTests.ValueReader
open DemonstrandumTests.Source.Follows.Layered

@[expose] public section

variable {I : Interpretation vocabulary} {Plain : Type} {Salt Payload : OracleLabel → Type}
  (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
  (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))

/-- A reader reads the messages of a layer: each as the handle of its name. -/
def ReadsLayer (read : Reader I (Heard Plain OracleLabel (Name OracleLabel))) : Prop :=
  ∀ name : Nat, read handleType (.oracle layerLabel name) = some ⟨name⟩

section Reach

variable {Message CoinType First Later : Type} {Coin : CoinType → Type} [DecidableEq CoinType]

/-- What follows an end is reached after it. -/
theorem reach_bind {hearing : Hearing Message CoinType Coin First}
    {after : First → Hearing Message CoinType Coin Later} {first : First} {last : Later}
    (reaches : ∃ path, hearing.advance path = some (.done first))
    (follows : ∃ path, (after first).advance path = some (.done last)) :
    ∃ path, (hearing.bind after).advance path = some (.done last) := by
  obtain ⟨path, found⟩ := reaches
  obtain ⟨rest, ended⟩ := follows
  exact ⟨path ++ rest, (Hearing.advance_bind_of_seam hearing after
    (Hearing.seam_eq_some.mpr ⟨rfl, found⟩)).trans ended⟩

/-- An end mapped is reached. -/
theorem reach_map {hearing : Hearing Message CoinType Coin First} {change : First → Later}
    {first : First} (reaches : ∃ path, hearing.advance path = some (.done first)) :
    ∃ path, (hearing.map change).advance path = some (.done (change first)) := by
  obtain ⟨path, found⟩ := reaches
  exact ⟨path, by rw [Hearing.advance_map, found]; rfl⟩

end Reach

/-- Any message of a layer is heard. -/
theorem handle_reached (reads : ReadsLayer read) (table : Handles OracleLabel (Salted Salt Payload))
    (salt : Salt layerLabel) (payload : Payload layerLabel) :
    ∃ path, ((payloadsHeard Plain Salt payloads).hearing table
        (nodeHearing read handleNode)).advance path =
      some (.done (.handle layer.key [] [] table.length,
        table ++ [⟨layerLabel, salt, payload⟩])) := by
  refine ⟨[.heard (.oracle layerLabel (salt, payload))], ?_⟩
  unfold nodeHearing
  rw [hearingAtBy_hears read handleNode _ rfl]
  have found : read (handleNode (I := I)).reply (.oracle layerLabel table.length) =
      some (show Handle _ _ _ from ⟨table.length⟩) := reads table.length
  simp only [Keeping.hearing, Hearing.keeping, payloadsHeard, Hearing.advance, Heard.named, found]
  rfl

/-- Any position is drawn, along one path at every table. -/
theorem coin_drawn_along (place : Fin length) :
    ∃ path, ∀ table : Handles OracleLabel (Salted Salt Payload),
      ((payloadsHeard Plain Salt payloads).hearing table
        (nodeHearing read positionNode)).advance path = some (.done (.nat place.val, table)) := by
  unfold nodeHearing
  obtain ⟨coin, drawn⟩ := hearingAtBy_coin read positionNode
    (fun reply => .done (encode I.carrier _ reply)) rfl
  rw [drawn]
  refine ⟨[.coin ⟨positionNode.reply, coin⟩
    (show CoinOf I ⟨positionNode.reply, coin⟩ from (place : Fin length))], fun table => ?_⟩
  simp only [Keeping.hearing, Hearing.keeping, Hearing.advance]
  rfl

/-- Any position is drawn. -/
theorem coin_reached (table : Handles OracleLabel (Salted Salt Payload)) (place : Fin length) :
    ∃ path, ((payloadsHeard Plain Salt payloads).hearing table
        (nodeHearing read positionNode)).advance path = some (.done (.nat place.val, table)) :=
  (coin_drawn_along payloads read place).imp fun _ along => along table

/-- **Any rounds are heard**: from a table, for a message and a position a round, an end whose
table has the messages after the ones before and whose items are the rounds' own. -/
theorem rounds_reached (reads : ReadsLayer read) (claim : Entry I Salt Payload) :
    (heard : Heards Salt Payload) → (turn : Nat) →
    (table : Handles OracleLabel (Salted Salt Payload)) →
    ∃ transcript, (∃ path, ((Interaction.iterate (fun _ =>
            (roundPart (Plain := Plain) (Salt := Salt) payloads read).observed roundNext roundKeep)
          (loopOutput (fun _ => roundNext) roundKeep) heard.length turn).hearing
            (claim, table)).advance path = some (.done transcript)) ∧
      Interaction.iterateOutput (loopOutput (fun _ => roundNext) roundKeep) heard.length turn
        (claim, table) transcript = (claim, table ++ tableOf heard) ∧
      roundItems (fun _ => roundFields) (loopOutput (fun _ => roundNext) roundKeep) heard.length
        turn (claim, table) transcript = Layered.itemsOf I table.length heard
  | [], turn, table => ⟨(), ⟨[], rfl⟩, by simp [tableOf]; rfl, rfl⟩
  | (salt, payload, place) :: heard, turn, table => by
    obtain ⟨rest, reached, ended, items⟩ := rounds_reached reads claim heard (turn + 1)
      (table ++ [⟨layerLabel, salt, payload⟩])
    refine ⟨(((.handle layer.key [] [] table.length, table ++ [⟨layerLabel, salt, payload⟩]),
      (.nat place.val, table ++ [⟨layerLabel, salt, payload⟩])), rest), ?_, ?_, ?_⟩
    · exact reach_bind (reach_bind (handle_reached payloads read reads table salt payload)
        (reach_map (coin_reached payloads read _ place))) (reach_map reached)
    · refine ended.trans ?_
      simp [tableOf]
    · refine (congrArg₂ List.cons rfl items).trans ?_
      simp [Layered.itemsOf, item, List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]

/-- The packet of rounds heard and a last position. -/
def packetOf (heard : Heards Salt Payload) (shift : Fin length) : Entry I Salt Payload :=
  (.tuple [.tuple [.sequence (Layered.itemsOf I 0 heard).toArray, .nat shift.val], .tuple [],
    .tuple [.tuple []]], tableOf heard)

/-- Two rounds heard with one packet are the same. -/
theorem packetOf_injective {heard other : Heards Salt Payload} {shift last : Fin length}
    (same : packetOf (I := I) heard shift = packetOf other last) :
    heard = other ∧ shift = last := by
  simp only [packetOf, Prod.mk.injEq, Val.tuple.injEq, List.cons.injEq, Val.sequence.injEq,
    Val.nat.injEq, and_true] at same
  obtain ⟨⟨items, shifts⟩, tables⟩ := same
  refine ⟨?_, Fin.ext shifts⟩
  have lengths : heard.length = other.length := by simpa [tableOf] using congrArg List.length tables
  have items' : Layered.itemsOf I 0 heard = Layered.itemsOf I 0 other := by simpa using items
  refine List.ext_getElem lengths fun index inside insideOther => ?_
  have place : (Layered.itemsOf I 0 heard)[index]? = (Layered.itemsOf I 0 other)[index]? := by
    rw [items']
  have table : (tableOf heard)[index]? = (tableOf other)[index]? := by rw [tables]
  simp only [Layered.itemsOf, item, List.getElem?_mapIdx, List.getElem?_eq_getElem inside,
    List.getElem?_eq_getElem insideOther, Option.map_some, Option.some.injEq, Val.tuple.injEq,
    List.cons.injEq, Val.nat.injEq, true_and, and_true] at place
  simp only [tableOf, List.getElem?_map, List.getElem?_eq_getElem inside,
    List.getElem?_eq_getElem insideOther, Option.map_some, Option.some.injEq, Sigma.mk.injEq,
    true_and, heq_eq_eq] at table
  exact Prod.ext (Prod.mk.inj table).1 (Prod.ext (Prod.mk.inj table).2 (Fin.ext place))

/-- **A path reaches the packet of any rounds**: any message and position a round, and any last
position. -/
theorem layered_runs (handles : HearsHandles read) (reads : ReadsLayer read) (claim : Val I.carrier)
    (heard : Heards Salt Payload) (shift : Fin length) :
    ∃ path, (((layeredExport.names I read [heard.length]).ideal Salt payloads).hearing
      claim).advance path = some (.done (packetOf heard shift)) := by
  obtain ⟨transcript, rounds, ended, items⟩ := rounds_reached (Plain := Plain) (Salt := Salt)
    payloads read reads (claim, []) heard 0 []
  have after : layersNext heard.length (claim, []) transcript =
      (((claim, []), tableOf heard), .sequence (Layered.itemsOf I 0 heard).toArray) :=
    Prod.ext ended (congrArg (fun items => Val.sequence (List.toArray items)) items)
  have last : ∃ path, ((lastPart (Plain := Plain) payloads read).hearing
      (layersNext heard.length (claim, []) transcript)).advance path =
        some (.done ((.nat shift.val, tableOf heard), (), (.tuple [], tableOf heard))) := by
    rw [after]
    exact reach_bind (coin_reached payloads read _ shift) ⟨[], rfl⟩
  have whole : ∃ path, ((layeredPart (Plain := Plain) payloads read heard.length).hearing
      (claim, [])).advance path = some (.done (transcript,
        ((.nat shift.val, tableOf heard), (), (.tuple [], tableOf heard)))) :=
    reach_bind rounds (reach_map last)
  obtain ⟨path, along⟩ := whole
  have root := layered_root (Salt := Salt) payloads read handles heard.length (claim, [])
  obtain ⟨packet, reached, same, -⟩ := root.endAt path along
  refine ⟨path, ?_⟩
  rw [Exported.ideal_hearing, reached, same]
  simp only [layeredFields, after]
  rfl

/-- **The ideal decision at any rounds**: it accepts exactly where the message of every round is
zero at the sum of the round's position and the last. -/
theorem layered_accepts (handles : HearsHandles read) (reads : ReadsLayer read)
    (claim output : Val I.carrier) (heard : Heards Salt Payload) (shift : Fin length) :
    ((layeredExport.names I read [heard.length]).ideal Salt payloads).accepts claim
        (packetOf heard shift) output ↔
      (∀ one ∈ heard, answerNat (payloads layerLabel one.2.1 (positionAt (one.2.2 + shift))) =
        0) ∧ output = .tuple [] := by
  obtain ⟨path, reached⟩ := layered_runs (Salt := Salt) payloads read handles reads claim heard
    shift
  obtain ⟨other, last, -, same, accepts⟩ :=
    layered_ideal (Salt := Salt) payloads read handles heard.length claim reached
  obtain ⟨rfl, rfl⟩ := packetOf_injective same
  exact accepts output

/-! ## The caller -/

/-- The packet of the caller at a message and a position. -/
def callPacket (salt : Salt layerLabel) (payload : Payload layerLabel) (place : Fin length) :
    Entry I Salt Payload :=
  (.tuple [.tuple [.handle layer.key [] [] 0, .tuple [.nat place.val]], .tuple [],
    .tuple [.tuple []]], [⟨layerLabel, salt, payload⟩])

/-- **A path reaches the packet of any message and position of the caller**, and the ideal
decision accepts it exactly where the message that the caller heard is zero at the position that
its callee drew. -/
theorem caller_runs (handles : HearsHandles read) (reads : ReadsLayer read)
    (claim : Val I.carrier) (salt : Salt layerLabel) (payload : Payload layerLabel)
    (place : Fin length) :
    (∃ path, (((callerExport.names I read []).ideal Salt payloads).hearing claim).advance path =
        some (.done (callPacket salt payload place))) ∧
      ∀ output, ((callerExport.names I read []).ideal Salt payloads).accepts claim
          (callPacket salt payload place) output ↔
        answerNat (payloads layerLabel payload (positionAt place)) = 0 ∧ output = .tuple [] := by
  have called : ∃ path, ((probeExport.detailedAt I read (payloadsHeard Plain Salt payloads)
      []).hearing (.handle layer.key [] [] 0, [⟨layerLabel, salt, payload⟩])).advance path =
        some (.done (.tuple [.tuple [.nat place.val], .tuple [], .tuple [.tuple []]],
          [⟨layerLabel, salt, payload⟩])) := by
    have ended : ∃ path, ((Caller.probePart (Plain := Plain) read payloads).hearing
        (.handle layer.key [] [] 0, [⟨layerLabel, salt, payload⟩])).advance path = some (.done
          ((.nat place.val, [⟨layerLabel, salt, payload⟩]), (),
            (.tuple [], [⟨layerLabel, salt, payload⟩]))) :=
      reach_bind (coin_reached payloads read _ place) ⟨[], rfl⟩
    obtain ⟨path, along⟩ := ended
    obtain ⟨packet, found, rfl, -⟩ :=
      (Caller.probe_root read payloads 0 payload _ ⟨salt, rfl⟩).endAt path along
    exact ⟨path, found⟩
  have whole : ∃ path, ((Caller.callerPart (Plain := Plain) read payloads).hearing
      (claim, [])).advance path = some (.done
        ((.handle layer.key [] [] 0, [⟨layerLabel, salt, payload⟩]),
          (.tuple [.tuple [.nat place.val], .tuple [], .tuple [.tuple []]],
            [⟨layerLabel, salt, payload⟩]))) :=
    reach_bind (handle_reached payloads read reads [] salt payload) (reach_map called)
  obtain ⟨path, along⟩ := whole
  obtain ⟨packet, found, rfl, -⟩ :=
    (Caller.caller_root (Salt := Salt) read payloads handles (claim, [])).endAt path along
  have reached : (((callerExport.names I read []).ideal Salt payloads).hearing claim).advance
      path = some (.done (callPacket salt payload place)) := by
    rw [Exported.ideal_hearing, found]
    rfl
  refine ⟨⟨path, reached⟩, ?_⟩
  obtain ⟨salt', payload', place', same, accepts⟩ :=
    Caller.caller_ideal (Salt := Salt) read payloads handles claim reached
  simp only [callPacket, Prod.mk.injEq, Val.tuple.injEq, List.cons.injEq, Val.nat.injEq,
    Sigma.mk.injEq, true_and, and_true, heq_eq_eq] at same
  obtain ⟨places, salts, rfl⟩ := same
  obtain rfl : place = place' := Fin.ext places
  subst salts
  exact accepts

/-! ## In hand -/

/-- The vocabulary at no primitive type of its own: every primitive carrier has one value. -/
def plain : Interpretation vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := ⟨fun _ _ _ => .empty, fun _ _ bytes => some ((), bytes)⟩
  readers := ReadersAligned.of_check (by decide +kernel)

/-- A line of values at names. -/
abbrev Line : Type := Heard (Val plain.carrier) OracleLabel (Name OracleLabel)

/-- The reader of values, in hand. -/
abbrev values : Reader plain Line := valueReader plain

theorem values_hears : HearsHandles values := valueReader_handles plain

theorem values_reads : ReadsLayer values := valueReader_reads plain layerLabel

/-- A message as its answers. -/
abbrev Answering (label : OracleLabel) : Type := QueryPosition plain label → AnswerOf plain label

/-- The layer that answers one natural everywhere. -/
def constant (value : Nat) : Answering layerLabel := fun _ => value

/-- The rounds that hear one message, each at the first position. -/
def rounds (count value : Nat) : Heards (fun _ => Unit) Answering :=
  List.replicate count ((), constant value, ⟨0, by decide⟩)

/-- The ideal interaction of the description at a count, in hand. -/
abbrev game (count : Nat) :=
  (layeredExport.names plain values [count]).ideal (fun _ => Unit)
    (fun (label : OracleLabel) (message : Answering label) => message)

/-- **At every count a run is accepted**: the layers that are zero. -/
theorem accepting_run (count : Nat) (claim : Val plain.carrier) :
    ∃ path packet, ((game count).hearing claim).advance path = some (.done packet) ∧
      (game count).accepts claim packet (.tuple []) := by
  have counted : (rounds count 0).length = count := List.length_replicate
  obtain ⟨path, reached⟩ := layered_runs (Salt := fun _ => Unit)
    (fun label (message : Answering label) => message) values values_hears
    values_reads claim (rounds count 0) ⟨0, by decide⟩
  have accepts := layered_accepts (Salt := fun _ => Unit)
    (fun label (message : Answering label) => message) values values_hears
    values_reads claim (.tuple []) (rounds count 0) ⟨0, by decide⟩
  rw [counted] at reached accepts
  refine ⟨path, _, reached, accepts.mpr ⟨fun one among => ?_, rfl⟩⟩
  rw [List.eq_of_mem_replicate among]
  rfl

/-- The ideal interaction of the caller, in hand: a run is accepted, and one is refused. -/
theorem caller_both (claim : Val plain.carrier) :
    ∀ value : Nat, ∃ path packet,
      (((callerExport.names plain values []).ideal (fun _ => Unit)
        (fun (label : OracleLabel) (message : Answering label) => message)).hearing claim).advance
          path = some (.done packet) ∧
      (((callerExport.names plain values []).ideal (fun _ => Unit)
        (fun (label : OracleLabel) (message : Answering label) => message)).accepts claim packet
          (.tuple []) ↔ value = 0) := by
  intro value
  obtain ⟨⟨path, reached⟩, accepts⟩ := caller_runs (Salt := fun _ => Unit)
    (fun label (message : Answering label) => message) values values_hears
    values_reads claim () (constant value) ⟨0, by decide⟩
  exact ⟨path, _, reached, (accepts _).trans (and_iff_left rfl)⟩

/-- **At every positive count a run is refused**, whatever its output: the layers that are
one. -/
theorem refusing_run (count : Nat) (claim : Val plain.carrier) :
    ∃ path packet, ((game (count + 1)).hearing claim).advance path = some (.done packet) ∧
      ∀ output, ¬ (game (count + 1)).accepts claim packet output := by
  have counted : (rounds (count + 1) 1).length = count + 1 := List.length_replicate
  obtain ⟨path, reached⟩ := layered_runs (Salt := fun _ => Unit)
    (fun label (message : Answering label) => message) values values_hears
    values_reads claim (rounds (count + 1) 1) ⟨0, by decide⟩
  have accepts := fun output => layered_accepts (Salt := fun _ => Unit)
    (fun label (message : Answering label) => message) values values_hears
    values_reads claim output (rounds (count + 1) 1) ⟨0, by decide⟩
  rw [counted] at reached accepts
  refine ⟨path, _, reached, fun output accepted => ?_⟩
  exact absurd (((accepts output).mp accepted).1 _ (List.mem_cons_self)) (by decide)

end

end DemonstrandumTests.Source.Follows.Runs
