module

public import Demonstrandum.Source.Total
public import Demonstrandum.Theory.Compose.Complete
public import QuodSchemes.RepeatedRound.Datum
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# A round repeated: the records

The record of the rounds is computed from the record of one round, not written for the whole.

One round, as what the scheme exports, is an interaction computed from its description: its
hearing is the fold of its hearer, a said bit and then a drawn bit (`round_hearing`), and its
decision gives the output claim that the claim holds or the two bits are the same
(`round_decides`), and nothing at a claim that is no Boolean. Its record is at the relation
that the claim is true, in and out, with the error one half at its one block: a false claim
becomes true only where the bit said is the coin drawn after it (`roundSound`).

The loop of rounds is the iteration of the round (`Demonstrandum.Interaction.iterate`), each
round at the output of the one before; its record is the record of the iteration
(`Demonstrandum.RoundByRound.iterate`) from the round's at every round, at the one relation
that the claim is true. The told check that reads the last claim keeps only a true output
(`Demonstrandum.RoundByRound.acceptedWhere`), and the transcript is the sequence of the rounds'
transcripts that the loop binds (`Demonstrandum.RoundByRound.throughTranscript`), so the
record is of the interaction of the loop as the description computes it: its hearing is the
fold of the loop's hearer (`repeated_hearing`) and its decision the round's at each round in
turn, then the check (`repeated_decides`). The records are composed as what each part exports
(`roundEvidence`, `roundsEvidence`, `loopEvidence`), through the compositions of exports.

The record of completeness is computed alike. At a true claim, the prover of a round says its
bit, and the round's output claim is true whatever the coin, so the round is complete with no
error at the relation that the claim is true, of the prover's bit (`roundComplete`). The record
of the loop is the record of the iteration (`Demonstrandum.Complete.iterate`), whose last claim
is true and so passes the told check (`Demonstrandum.Complete.acceptedWhere`), with the
transcript that the loop binds (`Demonstrandum.Complete.throughTranscript`): `loopComplete`.
Every value that its prover says is a Boolean (`loopComplete_says`), and where the rounds accept,
the decision of the loop gives the empty tuple (`rounds_accepts`, `repeated_gives`).
-/

namespace QuodSchemes.RepeatedRound.Protocol

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

@[expose] public section

attribute [local instance] emptyTupleDefault

/-! ## What the scheme exports -/

/-- What the scheme exports of one round. -/
def roundExport : Exported vocabulary := ⟨roundLinked, by decide +kernel⟩

/-- What the scheme exports of the loop of rounds. -/
def repeatedExport : Exported vocabulary := ⟨repeatedLinked, by decide +kernel⟩

variable {I : Interpretation vocabulary}

/-- What a decision of the scheme asks: nothing, since the vocabulary has no kind of oracle
message, so every answer is the empty tuple. -/
def noAnswers : QueryImpl (Asks I) Id := ⟨fun _ => ()⟩

/-! ## The hearing of a round -/

/-- The coin type of a Boolean. -/
def boolCoin : CoinTypeOf vocabulary := ⟨.bool, rfl⟩

/-- The node at which a round hears the bit said. -/
def saidNode : Operation I := ⟨Core.receive, [], [.bool], rfl, ()⟩

/-- The node at which a round draws its bit. -/
def drawnNode : Operation I := ⟨Core.coin, [], [.bool], rfl, ()⟩

/-- The hearing of a round at a reader: a bit is said, and then a bit is drawn; the transcript
is the two. A message that does not read as a Boolean is a rejection. -/
def roundHearing {Message : Type} (read : Reader I Message) :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  .hear fun said =>
    match read .bool said with
    | none => .reject
    | some bit => .coin boolCoin fun drawn => .done (.tuple [.bool bit, .bool drawn])

/-- The node of a said bit, read as a hearing: a message read as a Boolean. -/
theorem hearingAtBy_saidNode {Message α : Type} (read : Reader I Message)
    (after : El I.carrier (saidNode (I := I)).reply →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) α) :
    hearingAtBy I read saidNode after = .hear fun message =>
      match read .bool message with
      | none => .reject
      | some bit => after bit := by
  unfold hearingAtBy
  refine (ite_eq_left (rfl : Core.hearsValue (saidNode (I := I)).declaration.key = true)).trans ?_
  congr 1
  funext message
  split
  · rename_i value found
    rw [show read .bool message = some value from found]
  · rename_i found
    rw [show read .bool message = none from found]

/-- **The hearing of a round** is the closed form, at any reader and whether its claim is given
or not: its hearer reads no claim. -/
theorem round_hearing {Message : Type} (read : Reader I Message)
    (claim : Option (Val I.carrier)) :
    linkedHearing I read roundLinked [] claim = roundHearing read := by
  have said : ∀ place : Place I Message,
      nodeAt place [] Core.receive.key ⟨[], [.bool]⟩ = some saidNode := fun _ => rfl
  have drawn : ∀ place : Place I Message,
      nodeAt place [] Core.coin.key ⟨[], [.bool]⟩ = some drawnNode := fun _ => rfl
  simp only [linkedHearing, roundLinked]
  rw [show round.hearer = .ok [.hear .bool, .draw .bool] from rfl]
  simp only [Hears.hearing, Hears.hearings, Hears.hearingOne, heardAt, said, drawn,
    Hearing.map_eq_bind, Hearing.bind_assoc, hearingAtBy_bind]
  rw [hearingAtBy_saidNode]
  refine congrArg Hearing.hear (funext fun message => ?_)
  split
  · rfl
  · rfl

/-- A path that a round's hearing follows to an end: a message that reads as a bit, and a coin;
the transcript is the two bits. -/
theorem roundHearing_done {Message : Type} {read : Reader I Message}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)} {transcript : Val I.carrier}
    (found : (roundHearing read).advance path = some (.done transcript)) :
    ∃ (message : Message) (bit drawn : Bool),
      path = [.heard message, .coin boolCoin drawn] ∧ read .bool message = some bit ∧
        transcript = .tuple [.bool bit, .bool drawn] := by
  rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
  · cases found
  · rename_i message
    simp only [roundHearing, Hearing.advance] at found
    split at found
    · rcases rest with _ | ⟨_, _⟩ <;> cases found
    · rename_i bit reads
      rcases rest with _ | ⟨_ | ⟨type, drawn⟩, rest⟩
      · cases found
      · cases found
      · simp only [Hearing.advance] at found
        split at found
        · rename_i same
          subst same
          rcases rest with _ | ⟨_, _⟩
          · cases found
            exact ⟨message, bit, drawn, rfl, reads, rfl⟩
          · cases found
        · cases found
  · cases found

/-- A path along which a round's hearing stands at a coin: one message that reads as a bit. -/
theorem roundHearing_atCoin {Message : Type} {read : Reader I Message}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)}
    {hearing : Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)}
    (found : (roundHearing read).advance path = some hearing) (coin : hearing.atCoin = true) :
    ∃ (message : Message) (bit : Bool), path = [.heard message] ∧
      read .bool message = some bit ∧
        hearing = .coin boolCoin fun drawn => .done (.tuple [.bool bit, .bool drawn]) := by
  rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
  · cases found
    cases coin
  · rename_i message
    simp only [roundHearing, Hearing.advance] at found
    split at found
    · rcases rest with _ | ⟨_, _⟩
      · cases found
        cases coin
      · cases found
    · rename_i bit reads
      rcases rest with _ | ⟨_ | ⟨type, drawn⟩, rest⟩
      · cases found
        exact ⟨message, bit, rfl, reads, rfl⟩
      · cases found
      · simp only [Hearing.advance] at found
        split at found
        · rename_i same
          subst same
          rcases rest with _ | ⟨_, _⟩
          · cases found
            cases coin
          · cases found
        · cases found
  · cases found

/-- A round's hearing has one block. -/
theorem roundHearing_blocks {Message : Type} (read : Reader I Message) :
    (roundHearing read).blocksAtMost 1 := by
  intro message
  change (match read .bool message with
    | none => .reject
    | some bit => .coin boolCoin fun drawn => .done (.tuple [.bool bit, .bool drawn]) :
      Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)).blocksAtMost 1
  split
  · trivial
  · exact fun _ => trivial

/-- The block at the coin of a round: one uniform Boolean coin. -/
theorem block_drawn [∀ type, SampleableType (CoinOf I type)] {Message : Type} (bit : Bool) :
    Hearing.block (.coin boolCoin fun drawn => .done (.tuple [.bool bit, .bool drawn]) :
        Hearing Message (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)) =
      (fun drawn => ([.coin boolCoin drawn], .done (.tuple [.bool bit, .bool drawn]))) <$>
        ($ᵗ (CoinOf I boolCoin)) := by
  simp only [Hearing.block, map_eq_bind_pure_comp]
  rfl

/-! ## The decision of a round -/

/-- A universal value that reads as a Boolean is that Boolean. -/
theorem decode_bool {value : Val I.carrier} {bit : Bool}
    (read : decode I.carrier .bool value = some bit) : value = .bool bit := by
  cases value
  all_goals first | exact congrArg Val.bool (Option.some.inj read) | cases read

/-- **The decision of a round**: at a Boolean claim and two bits, the output claim that the
claim holds or the bits are the same. -/
theorem round_decides (claim said drawn : Bool) :
    linkedDecision I roundLinked [] (.bool claim) (.tuple [.bool said, .bool drawn]) =
      pure (.bool (claim || said == drawn)) := by
  cases claim <;> cases said <;> cases drawn <;> rfl

/-- At a claim that is no Boolean, the decision of a round gives nothing: its check branches on
the claim. -/
theorem round_faults (answers : QueryImpl (Asks I) Id) {claim : Val I.carrier}
    (notBool : ∀ bit, claim ≠ .bool bit) (said drawn : Bool) :
    answeredBy I answers (linkedDecision I roundLinked [] claim
      (.tuple [.bool said, .bool drawn])) = none := by
  cases claim with
  | bool bit => exact absurd rfl (notBool bit)
  | _ => cases said <;> cases drawn <;> rfl

/-- What a round gives at two bits, read as deciding: the claim is a Boolean, and the output is
that it holds or the bits are the same. -/
theorem round_output (answers : QueryImpl (Asks I) Id) {claim output : Val I.carrier}
    {said drawn : Bool}
    (gives : answeredBy I answers (linkedDecision I roundLinked [] claim
      (.tuple [.bool said, .bool drawn])) = some output) :
    ∃ bit, claim = .bool bit ∧ output = .bool (bit || said == drawn) := by
  by_cases boolean : ∃ bit, claim = .bool bit
  · obtain ⟨bit, rfl⟩ := boolean
    rw [round_decides, answeredBy_pure] at gives
    exact ⟨bit, rfl, (Option.some.inj gives).symm⟩
  · rw [round_faults answers (fun bit same => boolean ⟨bit, same⟩)] at gives
    cases gives

/-! ## The record of a round -/

/-- The interaction of a round, heard over universal values. -/
def roundInteraction (answers : QueryImpl (Asks I) Id) :=
  Exported.interaction I (decode I.carrier) answers roundExport []

/-- The output of a round: the claim that its decision gives. -/
def roundOutput (answers : QueryImpl (Asks I) Id) : Val I.carrier → Val I.carrier → Val I.carrier :=
  Exported.output answers roundExport []

/-- The interaction of a round hears the closed form, whatever its claim. -/
theorem roundInteraction_hearing (answers : QueryImpl (Asks I) Id) (claim : Val I.carrier) :
    (roundInteraction answers).hearing claim = roundHearing (decode I.carrier) :=
  round_hearing (decode I.carrier) (some claim)

/-- The relation of a claim of a round, of the unit witness: the claim is true. -/
def holdsTrue (claim : Val I.carrier) (_ : Unit) : Prop := claim = .bool true

/-- The predicate of the record of a round: the claim is true, or the path starts with a bit
said and the same bit drawn. -/
def guessed (claim : Val I.carrier) (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I))
    (_ : Unit) : Prop :=
  claim = .bool true ∨ ∃ (said : Bool) (rest : Path (Val I.carrier) (CoinTypeOf vocabulary)
    (CoinOf I)), path = .heard (.bool said) :: .coin boolCoin said :: rest

/-- **The record of a round**: a claim that is not true becomes true only where the bit said is
the coin drawn after it, which a uniform coin is with one half. -/
noncomputable def roundSound [∀ type, SampleableType (CoinOf I type)]
    (answers : QueryImpl (Asks I) Id) :
    RoundByRound (roundInteraction answers) holdsTrue holdsTrue
      (Backward.unitTo (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)
        (Val I.carrier))
      (fun _ _ => (1 : ENNReal) / 2) where
  holds := guessed
  start _ _ held := ⟨(), rfl, held.resolve_right fun ⟨_, _, empty⟩ => by cases empty⟩
  heard _ path _ _ held := ⟨(), rfl, held.imp_right fun ⟨said, rest, same⟩ => by
    rcases path with _ | ⟨first, _ | ⟨second, path⟩⟩
    · simp at same
    · simp at same
    · simp only [List.cons_append, List.cons.injEq] at same
      exact ⟨said, path, by rw [same.1, same.2.1]⟩⟩
  finish claim path transcript output _ found accepted related := ⟨(), rfl, by
    rw [roundInteraction_hearing] at found
    obtain ⟨message, bit, drawn, rfl, reads, rfl⟩ := roundHearing_done found
    rw [decode_bool reads]
    obtain ⟨held, rfl, rfl⟩ := round_output answers accepted
    cases held
    · right
      have same : (bit == drawn) = true := by simpa [holdsTrue] using related
      rw [beq_iff_eq] at same
      exact ⟨bit, [], by rw [same]⟩
    · exact .inl rfl⟩
  bound claim path hearing found atCoin := by
    rw [roundInteraction_hearing] at found
    obtain ⟨message, bit, rfl, reads, rfl⟩ := roundHearing_atCoin found atCoin
    rw [decode_bool reads, block_drawn, prEvent_map]
    by_cases held : claim = .bool true
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun drawn event => ?_) zero_le
      obtain ⟨_, _, fresh⟩ := event
      exact fresh ⟨(), Backward.unitTo_along _ _ _ _, .inl held⟩
    · calc _ ≤ Pr{let drawn ← $ᵗ (CoinOf I boolCoin)}[drawn = bit] :=
            prEvent_mono _ _ _ fun drawn event => by
              obtain ⟨_, after, _⟩ := event
              rcases after with held' | ⟨other, rest, same⟩
              · exact absurd held' held
              · obtain ⟨front, tail⟩ := List.cons.inj same
                obtain ⟨said, -⟩ := List.cons.inj tail
                exact (eq_of_heq (Path.Step.coin.inj said).2).trans
                  (Val.bool.inj (Path.Step.heard.inj front)).symm
        _ = 1 / 2 :=
          (SampleableType.prEvent_uniformSample_eq_singleton_natCard
            (α := CoinOf I boolCoin) bit).trans
            (by show ((Nat.card Bool : Nat) : ENNReal)⁻¹ = 1 / 2; simp)

/-! ## The rounds -/

variable (answers : QueryImpl (Asks I) Id)

/-- The rounds of the loop: a round at every round, each at the output of the one before. -/
def rounds (count : Nat) :
    Interaction (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)
      (Rounds (Val I.carrier) count) (Val I.carrier) :=
  Interaction.iterate (fun _ => roundInteraction answers) (fun _ => roundOutput answers) count 0

/-- The error of a position of the rounds: that of the iteration of the round's. -/
noncomputable def roundsError (count : Nat) :
    Val I.carrier → Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) → ENNReal :=
  Interaction.iterateError (fun _ => roundInteraction answers) (fun _ => roundOutput answers)
    (fun _ _ _ => 1 / 2) count 0

/-- What the round exports: its record, at the error one half. -/
noncomputable def roundEvidence [∀ type, SampleableType (CoinOf I type)] :
    Export (roundInteraction answers) holdsTrue holdsTrue :=
  ⟨Unit, Backward.unitTo (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)
    (Val I.carrier), fun _ _ => 1 / 2, roundSound answers⟩

/-- What the rounds export: the iteration of the round's export at every round. -/
noncomputable def roundsEvidence [∀ type, SampleableType (CoinOf I type)] (count : Nat) :
    Export (rounds answers count) holdsTrue holdsTrue :=
  Export.iterate (fun _ => roundOutput answers) (fun _ => holdsTrue)
    (fun _ => roundEvidence answers) count 0

/-- **The record of the rounds**, the iteration of the round's at every round. -/
noncomputable def roundsSound [∀ type, SampleableType (CoinOf I type)] (count : Nat) :
    RoundByRound (rounds answers count) holdsTrue holdsTrue
      (Backward.iterate (fun _ => roundInteraction answers) (fun _ => roundOutput answers)
        (fun _ => Backward.unitTo (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)
          (Val I.carrier) (Val I.carrier)) count 0)
      (roundsError answers count) :=
  (roundsEvidence answers count).record

/-- The error of a position of the rounds is one half: a round starts by hearing, so no block
holds coins of two rounds. -/
theorem roundsError_le (count : Nat) (claim : Val I.carrier)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) :
    roundsError answers count claim path ≤ 1 / 2 :=
  Interaction.iterateError_le_of_start _ _ (fun _ _ _ => le_rfl)
    (fun _ claim => by rw [roundInteraction_hearing]; rfl) count 0 claim path

/-- A run of the rounds has at most as many blocks as rounds. -/
theorem rounds_blocks (count : Nat) (claim : Val I.carrier) :
    ((rounds answers count).hearing claim).blocksAtMost count := by
  have atMost := Interaction.iterate_blocksAtMost (body := fun _ => roundInteraction answers)
    (output := fun _ => roundOutput answers)
    (fun _ claim => by rw [roundInteraction_hearing]; exact roundHearing_blocks _) count 0 claim
  rwa [Nat.mul_one] at atMost

/-! ## The transcript that the loop binds -/

/-- The transcript of the rounds as the loop binds it: the sequence of the rounds' transcripts,
each alone in a tuple, alone in the transcript's tuple. -/
def bound (count : Nat) (heard : Rounds (Val I.carrier) count) : Val I.carrier :=
  .tuple [.sequence ((Rounds.toList count heard).map fun one => .tuple [one]).toArray]

/-- A round's transcript alone in a tuple, read back; the default value of another shape. -/
def unwrap : Val I.carrier → Val I.carrier
  | .tuple [one] => one
  | _ => default

/-- The transcripts of rounds that a transcript of the loop holds; none of another shape. -/
def heardOf : Val I.carrier → List (Val I.carrier)
  | .tuple [.sequence items] => items.toList.map unwrap
  | _ => []

/-- The transcripts of rounds read back from a transcript of the loop. -/
def unbound (count : Nat) (transcript : Val I.carrier) : Rounds (Val I.carrier) count :=
  Rounds.ofList count (heardOf transcript)

/-- The transcripts of rounds read back from the transcript that the loop binds are the
transcripts. -/
theorem unbound_bound (count : Nat) (heard : Rounds (Val I.carrier) count) :
    unbound count (bound count heard) = heard := by
  have back : heardOf (bound count heard) = Rounds.toList count heard := by
    simp only [heardOf, bound, List.map_map]
    exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)
  rw [unbound, back, Rounds.ofList_toList]

/-! ## The loop of rounds -/

/-- The interaction of the loop of rounds, from the rounds: it accepts where the last claim is
true, and its transcript is the one that the loop binds. -/
def loopInteraction (count : Nat) :
    Interaction (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)
      (Val I.carrier) Unit :=
  ((rounds answers count).acceptedWhere fun result => ∃ witness, holdsTrue result witness)
    |>.throughTranscript (bound count) (unbound count)

/-- What the loop of rounds exports, from what the rounds export: the told check keeps a true
last claim, and the transcript is the one that the loop binds. -/
noncomputable def loopEvidence [∀ type, SampleableType (CoinOf I type)] (count : Nat) :
    Export (loopInteraction answers count)
      (fun claim (_ : Unit) => ∃ witness, holdsTrue claim witness) (fun _ (_ : Unit) => True) :=
  (roundsEvidence answers count).acceptedWhere.throughTranscript (bound count) (unbound count)
    (unbound_bound count)

/-- **The record of the loop of rounds**, from the record of the rounds: the told check keeps a
true last claim, and the transcript is the one that the loop binds. -/
noncomputable def loopSound [∀ type, SampleableType (CoinOf I type)] (count : Nat) :
    RoundByRound (loopInteraction answers count)
      (fun claim (_ : Unit) => ∃ witness, holdsTrue claim witness) (fun _ (_ : Unit) => True)
      (Backward.unit (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier))
      (roundsError answers count) :=
  (loopEvidence answers count).record

/-- **The hearing of the loop of rounds** is the fold of its hearer: the rounds, with the
transcript that the loop binds. -/
theorem repeated_hearing (count : Nat) (claim : Val I.carrier) :
    publicHearing I (decode I.carrier) repeatedLinked [count] claim =
      (loopInteraction answers count).hearing claim := by
  let place : Place I (Val I.carrier) := ⟨decode I.carrier, [count], [],
    linkedHearings I (decode I.carrier) [] [(roundLinked, [])]⟩
  have unfolded : publicHearing I (decode I.carrier) repeatedLinked [count] claim =
      Hears.hearing place [.loop (.parameter 0) [.call 0 [] [0, 1] none roundTranscript]]
        (some claim) := rfl
  have counted : sized place.naturals [] (.parameter 0) = .ok count := by
    simp [place, sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  rw [unfolded, Hears.hearing_loop_call place (.parameter 0) 0 [] [0, 1] roundTranscript
    (child := linkedHearing I (decode I.carrier) roundLinked) (sizes := []) counted rfl
    (fun _ => rfl) (fun _ => roundInteraction answers) (fun _ => roundOutput answers)
    (fun _ claim => (roundInteraction_hearing answers claim).trans
      (round_hearing (decode I.carrier) none).symm) claim (some claim)]
  show _ = Hearing.map (bound count) ((rounds answers count).hearing claim)
  rw [Hearing.map_eq_bind]
  rfl

/-- The step of the decision of a round, read as deciding: the output claim of a claim and a
round's transcript, or nothing. -/
def roundStep (claim transcript : Val I.carrier) : Option (Val I.carrier) :=
  answeredBy I answers (linkedDecision I roundLinked [] claim transcript)

/-- What the told check of the last claim gives, and the output after it: the empty tuple where
the claim is true, and nothing otherwise. -/
def lastChecked : Val I.carrier → Option (Val I.carrier)
  | .bool true => some (.tuple [])
  | _ => none

/-- **The decision of the loop of rounds**, read as deciding: the round's decision at each round
in turn, each at the output of the one before, and the told check of the last claim. -/
theorem repeated_decides (count : Nat) (claim : Val I.carrier)
    (heard : Rounds (Val I.carrier) count) :
    answeredBy I answers (linkedDecision I repeatedLinked [count] claim (bound count heard)) =
      ((Rounds.toList count heard).foldlM (roundStep answers) claim).bind lastChecked := by
  let bench : Bench I := ⟨[count], ⟨[], meanings I [] [(.mk holds 0 [] [] [] [], [])],
    packageMeanings I [] []⟩, linkedDecisions I [] [(roundLinked, [])]⟩
  let sequence : Val I.carrier :=
    .sequence ((Rounds.toList count heard).map fun one => .tuple [one]).toArray
  have unfolded : linkedDecision I repeatedLinked [count] claim (bound count heard) =
      (Local.decides bench (.loop (.parameter 0) [(.bool, 0)] []
          (.mk [.invoke 0 [] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) []] [0]))
          [] (.tuple [sequence]) 0 [claim] >>= fun after =>
        Local.decidesAll bench [.check 0 [] [1], .shared (.compute (.tuple []) (.tuple []))] []
          (.tuple [sequence]) after.1 after.2) >>= fun after =>
        orEnd (inScope after.2[0]?) := rfl
  have counted : sized bench.naturals [] (.parameter 0) = .ok count := by
    simp [bench, sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  rw [unfolded, bind_assoc, answeredBy_bind,
    Local.decides_loop_call answers bench (.parameter 0) [(.bool, 0)] 0 0 [] [0, 1] [] [false, false]
      .bool (.tuple [.bool, .bool]) [] [] [sequence] 0 [claim] (sizes := []) counted rfl
      (fun _ => rfl) rfl rfl (Rounds.toList count heard) (Rounds.length_toList count heard) rfl]
  change (Option.map _ ((Rounds.toList count heard).foldlM (roundStep answers) claim)).bind _ = _
  rw [Option.bind_map]
  congr 1
  funext last
  cases last with
  | bool held => cases held <;> rfl
  | _ => rfl

/-- The loop of rounds gives an output only where the rounds' last claim is true. -/
theorem repeated_accepts {count : Nat} {claim output : Val I.carrier}
    {heard : Rounds (Val I.carrier) count}
    (gives : answeredBy I answers (linkedDecision I repeatedLinked [count] claim
      (bound count heard)) = some output) :
    (Rounds.toList count heard).foldlM (roundStep answers) claim = some (.bool true) := by
  rw [repeated_decides] at gives
  obtain ⟨last, folded, checked⟩ := Option.bind_eq_some_iff.mp gives
  rw [folded]
  cases last with
  | bool held => cases held <;> first | rfl | cases checked
  | _ => cases checked

/-- The rounds accept a true last claim where the fold of the rounds' decisions gives it. -/
theorem rounds_accepts_true {count : Nat} {claim : Val I.carrier}
    {heard : Rounds (Val I.carrier) count}
    (folded : (Rounds.toList count heard).foldlM (roundStep answers) claim = some (.bool true)) :
    (rounds answers count).accepts claim heard (.bool true) :=
  (Interaction.iterate_accepts_foldlM (body := fun _ => roundInteraction answers)
    (roundStep answers) (fun _ _ _ _ => Iff.rfl) count 0 claim heard (.bool true)).mpr folded

/-- The rounds accept an output only where the fold of the rounds' decisions gives it. -/
theorem rounds_accepts {count : Nat} {claim result : Val I.carrier}
    {heard : Rounds (Val I.carrier) count}
    (accepted : (rounds answers count).accepts claim heard result) :
    (Rounds.toList count heard).foldlM (roundStep answers) claim = some result :=
  (Interaction.iterate_accepts_foldlM (body := fun _ => roundInteraction answers)
    (roundStep answers) (fun _ _ _ _ => Iff.rfl) count 0 claim heard result).mp accepted

/-- Where the fold of the rounds' decisions gives a true last claim, the decision of the loop
gives the empty tuple: the told check passes. -/
theorem repeated_gives {count : Nat} {claim : Val I.carrier} {heard : Rounds (Val I.carrier) count}
    (folded : (Rounds.toList count heard).foldlM (roundStep answers) claim = some (.bool true)) :
    answeredBy I answers (linkedDecision I repeatedLinked [count] claim (bound count heard)) =
      some (.tuple []) := by
  rw [repeated_decides, folded]
  rfl

/-! ## The records of completeness -/

/-- The relation of a claim of a round, of the prover's bit: the claim is true. The bit is what
the prover says; the claim holds or not whatever it is. -/
def holdsWith (claim : Val I.carrier) (_ : Bool) : Prop := claim = .bool true

/-- The prover of a round: its bit where the round hears, at the empty path, and nothing
elsewhere. -/
def roundSpeak : Val I.carrier → Bool →
    Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) → Option (Val I.carrier)
  | _, bit, [] => some (.bool bit)
  | _, _, _ :: _ => none

/-- The honest run of a round: the bit said, then a coin drawn; the transcript is the two. -/
theorem round_honest [∀ type, SampleableType (CoinOf I type)] (claim : Val I.carrier)
    (bit : Bool) :
    ((roundInteraction answers).hearing claim).honest (roundSpeak claim bit) =
      (fun drawn => some ([.heard (.bool bit), .coin boolCoin drawn],
        .tuple [.bool bit, .bool drawn])) <$> ($ᵗ (CoinOf I boolCoin)) := by
  have read : decode I.carrier .bool (.bool bit) = some bit := rfl
  rw [roundInteraction_hearing]
  simp [roundHearing, Hearing.honest, roundSpeak, read]

/-- **The record of completeness of a round**, with no error: at a true claim the prover says its
bit, and the round's output claim is true whatever the coin; the prover carries its bit. -/
noncomputable def roundComplete [∀ type, SampleableType (CoinOf I type)] :
    Complete (roundInteraction answers) (roundOutput answers) holdsWith holdsWith 0 where
  speak := roundSpeak
  carry _ bit _ := some bit
  fails claim bit related := by
    have held : claim = .bool true := related
    subst held
    refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun ended inside failed => failed ?_)
    rw [round_honest, support_map] at inside
    obtain ⟨drawn, -, rfl⟩ := inside
    have gives : answeredBy I answers (linkedDecision I roundLinked [] (.bool true)
        (.tuple [.bool bit, .bool drawn])) = some (.bool true) := by
      rw [round_decides true bit drawn, answeredBy_pure, Bool.true_or]
    have output : roundOutput answers (.bool true) (.tuple [.bool bit, .bool drawn]) =
        .bool true := by
      change (answeredBy I answers (linkedDecision I roundLinked [] (.bool true)
        (.tuple [.bool bit, .bool drawn]))).getD default = _
      rw [gives]
      rfl
    exact ⟨gives.trans (congrArg some output.symm), bit, rfl, output⟩

/-- **The record of completeness of the loop of rounds**, with no error, from the record of one
round: the record of the rounds, whose last claim is true and so passes the told check, with the
transcript that the loop binds. -/
noncomputable def loopComplete [∀ type, SampleableType (CoinOf I type)] (count : Nat) :
    Complete (loopInteraction answers count) (fun _ _ => ()) holdsWith
      (fun _ (_ : Unit) => True) 0 :=
  (((Complete.iterate (fun _ => holdsWith) (fun _ => roundComplete answers) count 0).mono
      (le_of_eq (mul_zero _))).acceptedWhere fun _ _ held => ⟨(), held⟩).throughTranscript
    (bound count) (unbound count) (unbound_bound count)

/-- Every value that the prover of the loop says is a Boolean: the bit of a round. -/
theorem loopComplete_says [∀ type, SampleableType (CoinOf I type)] (count : Nat)
    (claim : Val I.carrier) (bit : Bool) (path : Path (Val I.carrier) (CoinTypeOf vocabulary)
      (CoinOf I)) (message : Val I.carrier)
    (said : (loopComplete answers count).speak claim bit path = some message) :
    ∃ said, message = .bool said :=
  Complete.speak_iterate (good := fun message => ∃ said, message = .bool said)
    (fun _ _ bit path message said => by
      cases path with
      | nil => exact ⟨bit, (Option.some.inj said).symm⟩
      | cons _ _ => cases said)
    count 0 claim bit path message said

end

end QuodSchemes.RepeatedRound.Protocol
