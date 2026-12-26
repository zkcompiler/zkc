module

public import QuodSchemes.OpenedEntry.Completeness
public import QuodSchemes.OpenedEntry.Tree
public import Demonstrandum.Semantics.Steps
import Quod.Bytes.Frame
import Quod.Bytes.Natural.Laws

/-!
# An entry opened: the speaking group's program at names

The program of the scheme's speaking group is what projection gives of the opening, and its meaning
is computed from that (`speaker_meaning`): it sends the witness as the kind's oracle message, hears
the three coins, and gives the transcript of the handle and the coins.

At names, where an oracle message is its payload, the program says the witness as the payload that
the use commits, awaits the three coins and gives the view of the opening (`speaker_names`,
`spoken`). So whatever answers its own operations and whichever coins are chosen along the path, it
ends the hearing of the scheme, with payloads in the clear, at the transcript that it gives, and at
a related claim the ideal decision gives the empty tuple there (`speaker_ends`). Nothing here is
about a commitment, a line or the bytes of a proof.
-/

namespace QuodSchemes.OpenedEntry.Speaker

open Demonstrandum Demonstrandum.Opening Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodSchemes.OpenedEntry.Protocol
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Completeness QuodSchemes.OpenedEntry.Tree

@[expose] public section

/-! ## The speaking group's program -/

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

/-- The operation that hears a coin of a type, where the type has a ground type at the naturals
and hearing the coin of that ground type is admitted. -/
theorem coin_op (environment : Environment I) (naturals : List Nat)
    (values : List (Val I.carrier)) (type : Ty) (ground : GroundTy)
    (typed : Ty.eval naturals environment.families [] type = ground)
    (admitted : admits vocabulary Core.getCoin [] [ground] = true) :
    evalOperation I environment naturals [] values Core.getCoin.key ⟨[], [type]⟩ [] =
      encode I.carrier _ <$>
        perform (⟨Core.getCoin, [], [ground], admitted, ()⟩ : Operation I) := by
  subst typed
  unfold evalOperation Operation.ofValues
  simp only [List.mapM_nil, List.map_cons, List.map_nil, pure_bind, valuesAt, inScope,
    Quod.Datum.Bytes.ok_bind,
    show vocabulary.operationInScope? Core.getCoin.key = some Core.getCoin by decide +kernel]
  rw [dite_eq_left_of_eq_true (eq_true admitted)]
  rfl

theorem target_op (environment : Environment I) (naturals : List Nat)
    (values : List (Val I.carrier)) :
    evalOperation I environment naturals [] values Core.getCoin.key ⟨[], [target]⟩ [] =
      encode I.carrier _ <$> perform targetDraw :=
  coin_op environment naturals values target (.bounded size)
    (by rw [target, Ty.eval, Size.eval_literal]) targetDraw_admitted

/-- **The meaning of the speaking group's program**, at a Boolean claim and a witness: it sends
the witness, hears the three coins, and gives the transcript of the handle and the coins. -/
theorem speaker_meaning (claim : Bool) (known : El I.carrier witnessType) :
    meaning I speaker [0, 1] [.bool claim, encode I.carrier witnessType known] =
      (encode I.carrier _ <$> perform (sendNode known)) >>= fun name =>
      (encode I.carrier _ <$> perform positionDraw) >>= fun first =>
      (encode I.carrier _ <$> perform positionDraw) >>= fun second =>
      (encode I.carrier _ <$> perform targetDraw) >>= fun drawn =>
      pure (.tuple [.tuple [name, first, second, drawn], .tuple [], .tuple [.tuple []]]) := by
  have computed : meaning I speaker [0, 1] [.bool claim, encode I.carrier witnessType known] =
      evalOperation I ⟨[], [], []⟩ [0, 1] [] [encode I.carrier witnessType known, .bool claim]
        (.ofKind entries.key .send) ⟨[], []⟩ [0] >>= fun name =>
      evalOperation I ⟨[], [], []⟩ [0, 1] [] [name, encode I.carrier witnessType known,
        .bool claim] Core.getCoin.key ⟨[], [position]⟩ [] >>= fun first =>
      evalOperation I ⟨[], [], []⟩ [0, 1] [] [first, name, encode I.carrier witnessType known,
        .bool claim] Core.getCoin.key ⟨[], [position]⟩ [] >>= fun second =>
      evalOperation I ⟨[], [], []⟩ [0, 1] [] [second, first, name,
        encode I.carrier witnessType known, .bool claim]
        Core.getCoin.key ⟨[], [target]⟩ [] >>= fun drawn =>
      pure (.tuple [.tuple [name, first, second, drawn], .tuple [], .tuple [.tuple []]]) := by
    rw [show speaker = _ by cbv]
    rfl
  rw [computed]
  simp only [send_op, position_op, target_op]

/-! ## The program at names -/

/-- A message at names: a chunk, or at a label a payload that the use commits. -/
abbrev Named (I : Interpretation vocabulary) :=
  Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf I grounds))

/-- The kind's label is served by the use of the tree. -/
theorem serves_entries : grounds.serves entriesLabel = true := by decide +kernel

/-- The payload of a witness, one that the use commits: the witness itself. -/
def committed (known : El I.carrier witnessType) : SentOf I grounds entriesLabel :=
  ⟨known, serves_entries⟩

/-- The program at names as the values that it says and awaits: the kind's oracle message of the
witness, two positions and a natural below the size, and then the view of the opening. -/
def spoken {ι : Type} {own : OracleSpec.{0, 0} ι} (known : El I.carrier witnessType) :
    Speaking own (Named I) (CoinOf I) (Val I.carrier) :=
  Speaking.say (.oracle entriesLabel ((), committed known)) >>= fun _ =>
  Speaking.await positionCoin >>= fun first =>
  Speaking.await positionCoin >>= fun second =>
  Speaking.await targetCoin >>= fun drawn =>
  pure (openedView first second drawn)

/-- A witness, written, is read back as the payload that the use commits. -/
theorem sent_witness (known : El I.carrier witnessType) :
    sent? I grounds entriesLabel (encode I.carrier witnessType known) = some (committed known) := by
  unfold sent?
  rw [dite_eq_left_of_eq_true (eq_true serves_entries)]
  exact congrArg (Option.map _) (decode_encode I.carrier witnessType known)

/-- At names, an operation performed and then the rest is the operation's reading and then the rest
at the count after it. -/
theorem names_step {α : Type} (profile : Nat) (operation : Operation I)
    (next : Val I.carrier → Process I α) (count : Nat) :
    (simulateQ (speakingNames I grounds profile)
        ((encode I.carrier _ <$> perform operation) >>= next)).run count =
      ((speakingNames I grounds profile (.inl operation)).run count >>= fun said =>
        (simulateQ (speakingNames I grounds profile)
          (next (encode I.carrier operation.reply said.1))).run said.2) := by
  rw [bind_map_left]
  exact run_query_bind _ _ _ _

/-- At names, the send of a witness and then the rest says the kind's oracle message and goes on at
the handle of the count. -/
theorem names_send {α : Type} (profile : Nat) (known : El I.carrier witnessType)
    (next : Val I.carrier → Process I α) (count : Nat) :
    (simulateQ (speakingNames I grounds profile)
        ((encode I.carrier _ <$> perform (sendNode known)) >>= next)).run count =
      (Speaking.say (Message := Named I) (.oracle entriesLabel ((), committed known)) >>= fun _ =>
        (simulateQ (speakingNames I grounds profile)
          (next (.handle entries.key [] [] count))).run (count + 1)) := by
  have said : (speakingNames I grounds profile (.inl (sendNode known))).run count =
      (Speaking.say (Message := Named I) (.oracle entriesLabel ((), committed known)) >>= fun _ =>
        pure ((⟨count⟩ : El I.carrier handleType), count + 1)) := by
    change (match sent? I grounds entriesLabel (encode I.carrier witnessType known),
        decode I.carrier handleType (.handle entries.key [] [] count) with
      | some payload, some handle =>
        Speaking.say (Message := Named I) (.oracle entriesLabel ((), payload)) >>= fun _ =>
          pure (handle, count + 1)
      | _, _ => leave I .fault) = _
    rw [sent_witness]
    rfl
  refine (names_step profile _ next count).trans ((congrArg (· >>= _) said).trans ?_)
  exact (bind_assoc _ _ _).trans (congrArg (Speaking.say _ >>= ·) (funext fun _ => pure_bind _ _))

/-- At names, a position drawn and then the rest awaits a position and goes on at it. -/
theorem names_position {α : Type} (profile : Nat) (next : Val I.carrier → Process I α)
    (count : Nat) :
    (simulateQ (speakingNames I grounds profile)
        ((encode I.carrier _ <$> perform positionDraw) >>= next)).run count =
      (Speaking.await positionCoin >>= fun place : Fin length =>
        (simulateQ (speakingNames I grounds profile) (next (.nat place.val))).run count) :=
  (names_step profile _ next count).trans (bind_map_left _ _ _)

/-- At names, the natural drawn and then the rest awaits the natural and goes on at it. -/
theorem names_target {α : Type} (profile : Nat) (next : Val I.carrier → Process I α)
    (count : Nat) :
    (simulateQ (speakingNames I grounds profile)
        ((encode I.carrier _ <$> perform targetDraw) >>= next)).run count =
      (Speaking.await targetCoin >>= fun drawn : Fin size =>
        (simulateQ (speakingNames I grounds profile) (next (.nat drawn.val))).run count) :=
  (names_step profile _ next count).trans (bind_map_left _ _ _)

/-- **The program of the speaking group at names**: it says the witness as the kind's oracle
message, awaits the three coins, and gives the view of the opening. -/
theorem speaker_names (profile : Nat) (claim : Bool) (known : El I.carrier witnessType) :
    (·.1) <$> (simulateQ (speakingNames I grounds profile)
      (givenView I <$> meaning I speaker [0, 1]
        [.bool claim, encode I.carrier witnessType known])).run 0 = spoken known := by
  rw [speaker_meaning]
  simp only [map_bind, map_pure, names_send, names_position, names_target, simulateQ_pure,
    StateT.run_pure]
  rfl

/-! ## The end of the hearing -/

/-- The program at names, run at any answers of its own operations and at coins chosen as a function
of the path before them, gives the view of the opening at the three coins chosen, along the path of
the witness's payload and these coins. -/
theorem spoken_said {ι : Type} {own : OracleSpec.{0, 0} ι} (answer : QueryImpl own Option)
    (choose : Path (Named I) (CoinTypeOf vocabulary) (CoinOf I) →
      (type : CoinTypeOf vocabulary) → CoinOf I type)
    (known : El I.carrier witnessType) :
    ∃ (first second : Fin length) (drawn : Fin size),
      Speaking.said answer (fun path type => some (choose path type)) (spoken known) [] =
        some (openedView first second drawn,
          fullPath ((), committed known) first second drawn) :=
  ⟨choose _ positionCoin, choose _ positionCoin, choose _ targetCoin, rfl⟩

/-- **The program of the speaking group ends the hearing at an accepted transcript**: at a related
claim and witness, whatever answers its own operations and whichever coins are chosen along the
path, it gives the view of the transcript at which its path ends the hearing with payloads in the
clear, and the ideal decision gives the empty tuple there. -/
theorem speaker_ends (profile : Nat)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (choose : Path (Named I) (CoinTypeOf vocabulary) (CoinOf I) →
      (type : CoinTypeOf vocabulary) → CoinOf I type)
    (claim : El I.carrier .bool) (known : El I.carrier witnessType)
    (related : inRelation I Zero.linked [] .bool witnessType claim known) :
    Ends (((namesOf I profile hearer decision [] .bool).over
        (Provider.Unsalted (SentOf I grounds))).hearing claim)
      (fun transcript view => view = transcript.1 ∧
        ((namesOf I profile hearer decision [] .bool).ideal (fun _ => Unit)
          fun label (payload : SentOf I grounds label) => I.read label payload.val).accepts claim
            transcript (.tuple []))
      (Speaking.said (fixedAll I fixed) (fun path type => some (choose path type))
        ((·.1) <$> (simulateQ (speakingNames I grounds profile)
          (givenView I <$> meaning I speaker [0, 1]
            [encode I.carrier .bool claim, encode I.carrier witnessType known])).run 0) []) := by
  obtain ⟨first, second, drawn, said⟩ := spoken_said (fixedAll I fixed) choose known
  have names := speaker_names profile (I := I) claim known
  refine ⟨openedView first second drawn, fullPath ((), committed known) first second drawn,
    (openedView first second drawn, [⟨entriesLabel, ((), committed known)⟩]),
    (congrArg (fun program => Speaking.said (fixedAll I fixed)
      (fun path type => some (choose path type)) program []) names).trans said, ?_, rfl, ?_⟩
  · have closed := idealNames_hearing (I := I)
      (fun label (payload : SentOf I grounds label) => I.read label payload.val)
      (fun _ => Unit) profile ([], claim)
    refine (congrArg (fun hearing => Hearing.advance hearing _) closed).trans ?_
    rfl
  · exact ideal_accepts_related
      (fun label (payload : SentOf I grounds label) => I.read label payload.val) profile committed
      (fun _ _ => rfl) ([], claim) known related first second drawn

end Meaning

end

end QuodSchemes.OpenedEntry.Speaker
