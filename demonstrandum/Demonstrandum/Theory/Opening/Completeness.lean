module

public import Demonstrandum.Theory.Opening.Prover
public import Demonstrandum.Theory.Opening.Reading
public import Demonstrandum.Theory.Interaction.Along
public import Demonstrandum.Theory.StateRestoration.Replay
import Demonstrandum.Theory.Compose.Seq

/-!
# The completeness of the compiled decision, with no query budget

**The statement** (`speaking_ends`). Where the prover opens (`Opens`, of `Prover`), at a
function that answers the primitive and against any chooser of coins: where the run of a speaker
at unsalted payloads, its coins chosen through the commitments, ends the interaction at payloads
at a transcript whose view is the one that it returns and that the ideal decision accepts at an
output, the run of the prover's program (`speaking`, of `Prover`) ends the compiled interaction
at a transcript that its decision, the primitive answered by the function, accepts at the same
output. Nothing bounds the commitments, the queries, the length of the interaction or its coins.

**Its two parts** (`speaking_parts`). The program of the prover is the speaker under the handler
that commits and then the decision answered by the prover. The statement holds of each part as a
run of its own: the first ends at what it kept and a path, the second, from that path, gives the
output, and the compiled hearing ends along the whole path at a transcript that the compiled
decision accepts. A deployed program that does more between the two parts is compared with the
parts.

**The proof.** Up to the end of the hearing at names, the run under the handler that commits is
the speaker's run with each payload said as its commitment (`Prover.said_committing`, of
`Prover`), and the interaction at commitments ends there at the commitments of the transcript's
payloads (`Hearing.Along.advance_done`, of `Demonstrandum.Theory.Interaction.Along`). After it,
the decision answered by the prover says a path along which the decision driven at the
commitments ends at the same output, each recorded occurrence honest (`said_answer`), so the
check passes. A redirected query is the query at the handle through the map (`redirect_step`).

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable {κ : Type} {own : OracleSpec.{0, 0} κ}

variable (P : Rules prim Com Payload Position Reply Evidence)
  (A : Prover prim Com Payload Position Evidence) (format : Format Plain Reply Evidence)

/-- A redirected query is the query at the handle through the map, followed by the rest
redirected. -/
theorem redirect_step {H K : Label → Type} (f : ∀ l, H l → K l) (l : Label) (h : H l)
    (p : Position l) (next : Reply l → OracleComp (Queries Label H Position Reply) Output) :
    simulateQ (redirect f)
      ((liftM ((Queries Label H Position Reply).query ⟨l, h, p⟩)) >>= next) =
      ((liftM ((Queries Label K Position Reply).query ⟨l, f l h, p⟩)) >>=
        fun r => simulateQ (redirect f) (next r)) := by
  rw [simulateQ_query_bind]
  rfl

variable [DecidableEq CoinType]

/-- Where a decision at payloads accepts at an output, the prover's answers say a path along
which the decision driven at the commitments ends at that output, every recorded occurrence
honest (`honestAssertion`). -/
theorem said_answer (answers : QueryImpl prim Id) (fixed : QueryImpl own Option)
    (draw : Path (Heard Plain Label Com) CoinType Coin → (t : CoinType) → Option (Coin t))
    (program :
      OracleComp (Queries Label (Provider.Unsalted Payload) Position Reply) (Option Output))
    (output : Output)
    (accepted : (simulateQ (reads P.read) program).run = some output)
    (start : Path (Heard Plain Label Com) CoinType Coin) :
    ∃ path items,
      Speaking.said (fixed + answering answers) draw (simulateQ (answer P A format)
        (simulateQ (redirect (A.save answers)) program)) start = some (some output, start ++ path) ∧
      (driveDecision format (simulateQ (redirect (A.root answers)) program)).advance path =
        some (.done (output, items)) ∧
      ∀ a ∈ items, ∃ l payload pos, honestAssertion P A answers l payload pos = a := by
  induction program using OracleComp.inductionOn generalizing start with
  | pure value =>
    change value = some output at accepted
    subst value
    exact ⟨[], [], by rw [List.append_nil]; rfl, rfl, by simp⟩
  | query_bind q next ih =>
    obtain ⟨l, ⟨⟨⟩, payload⟩, pos⟩ := q
    let r := P.read l payload pos
    let held := A.save answers l ((), payload)
    let e := (simulateQ answers (A.present l payload held.2.2 pos)).run
    let message : Heard Plain Label Com := .plain (format.write l (r, e))
    obtain ⟨path, items, run, reached, honest⟩ :=
      ih r accepted (start ++ [.heard message])
    refine ⟨.heard message :: path, honestAssertion P A answers l payload pos :: items, ?_, ?_, ?_⟩
    · rw [redirect_step, simulateQ_query_bind]
      change Speaking.said _ draw ((Speaking.asking
        (liftComp (A.present l payload held.2.2 pos) (own + prim)) >>= fun proof =>
          Speaking.say (.plain (format.write l (r, proof))) >>= fun _ => pure r) >>= _) _ = _
      erw [bind_assoc, Speaking.said_asking, QueryImpl.simulateQ_add_liftComp_right,
        simulateQ_answering]
      simp only [Option.bind_eq_bind, Option.bind_some]
      erw [bind_assoc, Speaking.say, Speaking.said_say, pure_bind]
      rw [List.append_assoc, List.singleton_append] at run
      exact run
    · rw [redirect_step, driveDecision_step, Hearing.advance]
      simp only [message, format.roundtrip, Hearing.advance_map, reached, Option.map_some,
        Hearing.map]
      rfl
    · intro a member
      rcases List.mem_cons.mp member with rfl | inside
      · exact ⟨l, payload, pos, rfl⟩
      · exact honest a inside

variable [DecidableEq Label]
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)

/-- **The two parts of the prover's speaking.** Under the premises of `speaking_ends`, the run
under the handler that commits ends at what it kept and a path; from that path the decision
answered by the prover says a path and gives the output; and along the whole path the compiled
hearing ends at a transcript that the compiled decision accepts at the output. Each part is a
run of its own, so a program that is the two parts in sequence, with anything of its own
between them, ends as the prover's program does. -/
theorem speaking_parts (opens : Opens P A)
    (answers : QueryImpl prim Id)
    (speaker : Speaking own (Heard Plain Label (Provider.Unsalted Payload)) Coin View)
    (fixed : QueryImpl own Option) (claim : Claim) (output : Output)
    (choose : Path (Heard Plain Label Com) CoinType Coin → (t : CoinType) → Coin t)
    (ended : Ends ((names.over (Provider.Unsalted Payload)).hearing claim)
      (fun transcript view => view = transcript.1 ∧
        (names.ideal (fun _ => Unit) P.read).accepts claim transcript output)
      (Speaking.said fixed (fun path t => some (choose
        (Path.mapHeard (Heard.mapHandle (A.root answers)) path) t)) speaker [])) :
    ∃ kept before path transcript,
      Speaking.said (fixed + answering answers) (fun path t => some (choose path t))
        ((simulateQ A.committing speaker).run []) [] = some (kept, before) ∧
      Speaking.said (fixed + answering answers) (fun path t => some (choose path t))
        (simulateQ (answer P A format) ((names.over A.Saved).decision claim kept).run) before =
          some (some output, path) ∧
      ((P.compile format names).hearing claim).advance path = some (.done transcript) ∧
      ((P.compile format names).answered answers).accepts claim transcript output := by
  let change := A.root answers
  obtain ⟨view, path, tr, run, reached, rfl, accepted⟩ := ended
  have handles : tr.2 = Heard.handles (Path.messages path) := by
    simpa using Hearing.positioned_handles path (names.hearing claim) [] tr reached
  let prefixPath := Path.mapHeard (Heard.mapHandle change) path
  let initial := (tr.1, Handles.mapHandle change tr.2)
  let draw := fun p t => some (choose p t)
  have prefixRun : Speaking.said (fixed + answering answers) draw
      ((simulateQ A.committing speaker).run []) [] =
        some ((tr.1, Handles.mapHandle (A.save answers) tr.2), prefixPath) := by
    have h := A.said_committing answers fixed draw speaker []
    rw [run] at h
    rw [handles]
    exact h
  have prefixHearing : ((names.over Com).hearing claim).advance prefixPath =
      some (.done initial) :=
    Hearing.Along.advance_done path (Hearing.along_positioned change (names.hearing claim) [])
      tr reached
  obtain ⟨suffix, items, sent, read, issued⟩ := said_answer P A format answers fixed draw
    ((names.over (Provider.Unsalted Payload)).decision claim tr).run output accepted prefixPath
  refine ⟨(tr.1, Handles.mapHandle (A.save answers) tr.2), prefixPath, prefixPath ++ suffix,
    (initial, output, items), prefixRun, ?_, ?_, ?_⟩
  · rw [decision_map]
    exact sent
  · change (((names.over Com).hearing claim).bind (openingHearing format names claim)).advance
      (prefixPath ++ suffix) = _
    rw [Hearing.advance_append, Hearing.advance_bind_of_advance _ _ prefixHearing]
    simp only [Option.bind_some, Hearing.bind, openingHearing, initial, decision_map,
      Hearing.advance_map]
    rw [read]
    rfl
  · change (simulateQ answers
      ((P.compile format names).decision claim (initial, output, items)).run).run = some output
    simp only [Rules.compile, OptionT.run_mk, simulateQ_bind, simulateQ_pure]
    have passing : simulateQ answers (P.check items) = (pure .pass : Id _) :=
      opens answers items issued
    rw [passing, pure_bind]
    rfl

/-- Pointwise completeness against any chooser of coins, with the very same output.
No bound on commitments, queries, interaction length or coin use is required. -/
theorem speaking_ends (opens : Opens P A)
    (answers : QueryImpl prim Id)
    (speaker : Speaking own (Heard Plain Label (Provider.Unsalted Payload)) Coin View)
    (fixed : QueryImpl own Option) (claim : Claim) (output : Output)
    (choose : Path (Heard Plain Label Com) CoinType Coin → (t : CoinType) → Coin t)
    (ended : Ends ((names.over (Provider.Unsalted Payload)).hearing claim)
      (fun transcript view => view = transcript.1 ∧
        (names.ideal (fun _ => Unit) P.read).accepts claim transcript output)
      (Speaking.said fixed (fun path t => some (choose
        (Path.mapHeard (Heard.mapHandle (A.root answers)) path) t)) speaker [])) :
    Ends ((P.compile format names).hearing claim)
      (fun transcript (_ : Unit) =>
        ((P.compile format names).answered answers).accepts claim transcript output)
      (Speaking.said (fixed + answering answers) (fun path t => some (choose path t))
        (speaking P A format names speaker claim) []) := by
  obtain ⟨kept, before, path, transcript, first, second, reached, accepted⟩ :=
    speaking_parts P A format names opens answers speaker fixed claim output choose ended
  refine ⟨(), path, transcript, ?_, reached, accepted⟩
  rw [speaking, Speaking.said_bind, first]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Speaking.said_bind, second]
  rfl

end

end Demonstrandum.Opening
