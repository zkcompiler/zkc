module

public import Demonstrandum.Theory.Opening.Core
public import Demonstrandum.Theory.Interaction.Positional
public import Demonstrandum.Theory.Speaking.Through

/-!
# A prover of a decision that asks for openings, which keeps each payload at its own name

A prover of rules (`Prover`) commits a payload over the primitive to a commitment and data that it
keeps (`Prover.commit`), and presents the evidence at a position from the payload and the kept data
(`Prover.present`). At a function that answers the primitive, a payload is saved with its commitment
and kept data (`Prover.save`, `Prover.root`), and the honest occurrence at a label, a payload and a
position (`honestAssertion`) is the commitment, the position, the reply that the payload reads and
the evidence presented. The prover opens the rules (`Opens`) where, at every function that answers
the primitive, the check passes every list of honest occurrences; lists are taken so that a check of
a whole batch is covered.

The prover's program (`speaking`) runs a speaker at unsalted payloads under the handler that commits
(`Prover.committing`): a plain value is said as it is, a payload is committed and said as its
commitment, and the payload is kept with the commitment and the kept data in the order of the names.
It then answers the decision of the interaction at the kept handles (`answer`): each query is
answered by the reply that the payload at its name reads, said with the evidence presented as one
plain value that the format writes, so equal commitments at two names are answered apart, and the
next query may read the reply. Where the primitive answers as one function, the run of the speaker
under the handler is the run of the speaker with each payload said as its commitment, and what it
keeps is the payloads saved along the path, by name (`Prover.keptAlong`, `Prover.said_committing`).

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable {κ : Type} {own : OracleSpec.{0, 0} κ}

/-- A prover of rules: the data that it keeps with a commitment, the commitment of a payload
over the primitive, and the evidence at a position from the payload and the kept data. -/
structure Prover (prim : OracleSpec.{0, 0} ι) (Com Payload Position Evidence : Label → Type) where
  Kept : Label → Type
  commit : ∀ l, Payload l → OracleComp prim (Com l × Kept l)
  present : ∀ l, Payload l → Kept l → Position l → OracleComp prim (Evidence l)

variable (P : Rules prim Com Payload Position Reply Evidence)
  (A : Prover prim Com Payload Position Evidence) (format : Format Plain Reply Evidence)

/-- A saved payload: its commitment, the payload and the data kept. -/
abbrev Prover.Saved (l : Label) := Com l × Payload l × A.Kept l

/-- A payload committed at a function that answers the primitive, saved with its commitment and
the data kept. -/
def Prover.save (answers : QueryImpl prim Id) (l : Label) (handle : Provider.Unsalted Payload l) :
    A.Saved l :=
  let made := (simulateQ answers (A.commit l handle.2)).run
  (made.1, handle.2, made.2)

/-- The commitment of a payload at a function that answers the primitive. -/
def Prover.root (answers : QueryImpl prim Id) (l : Label) (handle : Provider.Unsalted Payload l) :
    Com l := (A.save answers l handle).1

/-- The honest occurrence at a label, a payload and a position: the commitment, the position,
the reply that the payload reads there and the evidence presented. -/
def honestAssertion (answers : QueryImpl prim Id) (l : Label) (payload : Payload l)
    (pos : Position l) :
    Assertion Com Position Reply Evidence :=
  let held := A.save answers l ((), payload)
  ⟨l, held.1, pos, P.read l payload pos, (simulateQ answers (A.present l payload held.2.2 pos)).run⟩

/-- A local law of the provider, at arbitrary primitive answers. It quantifies over
lists so that a provider can check a whole batch. -/
def Opens : Prop :=
  ∀ (answers : QueryImpl prim Id) items,
    (∀ a ∈ items, ∃ l payload pos, honestAssertion P A answers l payload pos = a) →
      (simulateQ answers (P.check items)).run = .pass

/-- The commitment handler of the speaking program, specialized to this
prover. A payload and its retained data remain together. -/
def Prover.committing :
    QueryImpl (wireSpec (Heard Plain Label (Provider.Unsalted Payload)) Coin + own)
      (StateT (Handles Label A.Saved) (Speaking (own + prim) (Heard Plain Label Com) Coin)) :=
  ⟨fun
    | .inl (.say (.plain value)) => StateT.mk fun kept =>
      Speaking.say (.plain value) >>= fun _ => pure ((), kept)
    | .inl (.say (.oracle l handle)) => StateT.mk fun kept =>
      Speaking.asking (liftComp (A.commit l handle.2) (own + prim)) >>= fun made =>
        Speaking.say (.oracle l made.1) >>= fun _ =>
          pure ((), kept ++ [⟨l, made.1, handle.2, made.2⟩])
    | .inl (.coin t) => StateT.mk fun kept =>
      Speaking.await t >>= fun value => pure (value, kept)
    | .inr asked => StateT.mk fun kept =>
      liftM ((wireSpec (Heard Plain Label Com) Coin + (own + prim)).query (.inr (.inl asked))) >>=
        fun value => pure (value, kept)⟩

/-- A query is answered by the reading just sent, even for equal roots at
different names. The next query can depend on that reading. -/
def answer : QueryImpl (Queries Label A.Saved Position Reply)
    (Speaking (own + prim) (Heard Plain Label Com) Coin) :=
  ⟨fun q => do
    let response := P.read q.1 q.2.1.2.1 q.2.2
    let proof ← Speaking.asking (liftComp (A.present q.1 q.2.1.2.1 q.2.1.2.2 q.2.2) (own + prim))
    Speaking.say (.plain (format.write q.1 (response, proof)))
    pure response⟩

variable [DecidableEq Label]
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)

/-- The prover's program: the speaker under the handler that commits (`Prover.committing`),
then the decision answered at the kept handles (`answer`). -/
def speaking (speaker : Speaking own (Heard Plain Label (Provider.Unsalted Payload)) Coin View)
    (claim : Claim) : Speaking (own + prim) (Heard Plain Label Com) Coin Unit := do
  let kept ← (simulateQ A.committing speaker).run []
  let _ ← simulateQ (answer P A format) ((names.over A.Saved).decision claim kept).run
  pure ()


/-- Retention by name, even for roots with multiple occurrences. -/
def Prover.keptAlong (answers : QueryImpl prim Id)
    (path : Path (Heard Plain Label (Provider.Unsalted Payload)) CoinType Coin) :
    Handles Label A.Saved :=
  Handles.mapHandle (A.save answers) (Heard.handles (Path.messages path))

omit [DecidableEq Label] in
/-- The run under the commitment handler, with the retained data indexed by handle. -/
theorem Prover.said_committing {α : Type} (answers : QueryImpl prim Id)
    (fixed : QueryImpl own Option)
    (draw : Path (Heard Plain Label Com) CoinType Coin → (type : CoinType) → Option (Coin type))
    (speaker : Speaking own (Heard Plain Label (Provider.Unsalted Payload)) Coin α)
    (start : Path (Heard Plain Label (Provider.Unsalted Payload)) CoinType Coin) :
    Speaking.said (fixed + answering answers) draw
        ((simulateQ A.committing speaker).run (A.keptAlong answers start))
        (Path.mapHeard (Heard.mapHandle (A.root answers)) start) =
      (fun out => ((out.1, A.keptAlong answers out.2),
          Path.mapHeard (Heard.mapHandle (A.root answers)) out.2)) <$>
        Speaking.said fixed
          (fun path => draw (Path.mapHeard (Heard.mapHandle (A.root answers)) path))
          speaker start := by
  induction speaker using OracleComp.inductionOn generalizing start with
  | pure value => simp [Speaking.said]
  | query_bind asked next ih =>
    rw [run_query_bind]
    rcases asked with ((value | ⟨label, handle⟩) | type) | asked
    · change Speaking.said _ draw
        ((Speaking.say (.plain value) >>= fun _ => pure ((), _)) >>= _) _ = _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [Speaking.say, Speaking.said_say, Speaking.said_say]
      have step := ih () (start ++ [.heard (.plain value)])
      rw [Path.mapHeard_append] at step
      have same : A.keptAlong answers (start ++ [.heard (.plain value)]) =
          A.keptAlong answers start := by
        simp [keptAlong, Path.messages, Heard.handles, Heard.handles_append]
      rw [same] at step
      exact step
    · change Speaking.said _ draw
        ((Speaking.asking (liftComp (A.commit label handle.2) (own + prim)) >>= fun made =>
          Speaking.say (.oracle label made.1) >>= fun _ =>
            pure ((), A.keptAlong answers start ++ [(⟨label, made.1, handle.2, made.2⟩ :
              (label : Label) × Com label × Payload label × A.Kept label)])) >>= _) _ = _
      rw [bind_assoc, Speaking.said_asking, QueryImpl.simulateQ_add_liftComp_right,
        simulateQ_answering]
      simp only [Option.bind_eq_bind, Option.bind_some, bind_assoc, pure_bind]
      rw [Speaking.say, Speaking.said_say, Speaking.said_say]
      have step := ih () (start ++ [.heard (.oracle label handle)])
      rw [Path.mapHeard_append] at step
      have same : A.keptAlong answers (start ++ [.heard (.oracle label handle)]) =
          A.keptAlong answers start ++
            [⟨label, A.save answers label handle⟩] := by
        simp [keptAlong, Path.messages, Heard.handles, Heard.handles_append, Handles.mapHandle]
      rw [same] at step
      exact step
    · change Speaking.said _ draw
        ((Speaking.await type >>= fun value => pure (value, _)) >>= _) _ = _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [Speaking.await, Speaking.said_coin, Speaking.said_coin, map_bind]
      congr 1
      funext value
      have step := ih value (start ++ [.coin type value])
      rw [Path.mapHeard_append] at step
      have same : A.keptAlong answers (start ++ [.coin type value]) =
          A.keptAlong answers start := by
        simp [keptAlong, Path.messages]
      rw [same] at step
      exact step
    · change Speaking.said _ draw ((liftM ((wireSpec (Heard Plain Label Com) Coin +
        (own + prim)).query (.inr (.inl asked))) >>= fun value => pure (value, _)) >>= _) _ = _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [Speaking.said_own, Speaking.said_own, map_bind]
      congr 1
      funext value
      exact ih value start

end

end Demonstrandum.Opening
